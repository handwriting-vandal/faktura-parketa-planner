const planner = document.querySelector('#planner-form');

if (planner) {
  const svgNS = 'http://www.w3.org/2000/svg';
  const $ = (id) => document.getElementById(id);
  const svg = $('floor-drawing');
  const patternNames = { english: 'Английская ёлка', french: 'Французская ёлка', deck: 'Смещение 1/4', half: 'Смещение 1/2', third: 'Смещение 1/3', random: 'Хаотичная разбежка', module: 'Квадратные модули' };
  let nextRoomId = 2;
  let cursorPoint = null;
  let patternDrag = null;
  let cornerDrag = null;
  let geometryEdit = null;
  let dimensionInputHistory = false;
  let controlInputHistory = false;
  let zoomScale = 1;
  let zoomCenter = null;
  let zoomTargetScale = 1;
  let zoomTargetCenter = null;
  let zoomAnimationFrame = null;
  let angleSnapEnabled = true;
  let touchDraft = null;
  let measureMode = false;
  let measurement = null;
  let measurementUnit = 'mm';
  let panMode = false;
  let canvasPan = null;
  let spacePanActive = false;
  let pointerOverCanvas = false;
  const activeTouches = new Map();
  let pinchGesture = null;
  let safariGesture = null;
  let lastValidationError = '';
  let partitionMode = false;
  let partitionDraft = null;
  let autosaveTimer = null;
  let interactiveRenderFrame = null;
  let printLayout = null;
  let printViewportBackup = null;
  let layoutStartMode = false;
  let layoutOptimizationOptions = [];
  let autosaveSuspended = false;
  let autosaveAvailable = true;
  let lastSavedSnapshot = '';
  let lastSavedAt = null;
  let mobileWizardTarget = 'plan';
  let lastPlanAudit = { errors: [], warnings: [] };
  const history = [];
  const redoHistory = [];
  const floorBoardCache = new Map();
  const exteriorWallStroke = 90;
  const defaultInteriorWallThickness = 120;
  const autosaveKey = 'faktura-parketa-planner';
  const autosaveSchema = 1;
  const projectFileSchema = 1;
  const plannerVersion = '5.82';
  const sharedProjectMaxTokenLength = 120000;
  const sharedProjectMaxJsonLength = 5 * 1024 * 1024;

  const newRoom = (id, name) => ({ id, name, points: [], walls: [], closed: false, pattern: 'english', boardLength: 600, boardWidth: 90, moduleSize: 600, packArea: 1.8, chevronAngle: 45, chevronAngleMode: '45', angle: 0, offsetX: 0, offsetY: 0, startX: null, startY: null });
  const state = { currentStep: 1, activeRoomId: 1, selectedWall: 0, continuousLayout: true, cutControlEnabled: false, minCutLength: 150, notes: 'Размеры проверить по месту перед началом работ.', rooms: [newRoom(1, 'Комната 1')], wallEntities: {}, nextWallEntityId: 1, wallNodes: {}, nextWallNodeId: 1 };
  const physicalWallFields = ['thickness', 'doorEnabled', 'doorWidth', 'doorOffset', 'doorHinge', 'doorSwing', 'doorJointMode', 'doorJointOffset', 'niches'];

  function defaultWallEntity(seed = {}) {
    return { thickness: defaultInteriorWallThickness, doorEnabled: false, doorWidth: 900, doorOffset: 0, doorHinge: 'start', doorSwing: 'inside', doorJointMode: 'center', doorJointOffset: 0, niches: [], ...seed, roomRefs: [], geometry: null };
  }

  function createWallEntity(seed = {}) {
    const id = `wall-${state.nextWallEntityId++}`; state.wallEntities[id] = defaultWallEntity(seed); return id;
  }

  function bindWallEntity(wall, requestedId = wall.wallId) {
    const ownValues = {};
    physicalWallFields.forEach((field) => { if (Object.prototype.hasOwnProperty.call(wall, field)) ownValues[field] = wall[field]; });
    const wallId = requestedId && state.wallEntities[requestedId] ? requestedId : createWallEntity(ownValues);
    const entity = state.wallEntities[wallId];
    physicalWallFields.forEach((field) => {
      if (entity[field] === undefined && ownValues[field] !== undefined) entity[field] = ownValues[field];
      try { delete wall[field]; } catch (error) { /* old snapshots may expose ordinary fields */ }
      Object.defineProperty(wall, field, { configurable: true, enumerable: true, get: () => state.wallEntities[wall.wallId]?.[field], set: (value) => { const target = state.wallEntities[wall.wallId]; if (target) target[field] = value; } });
    });
    wall.wallId = wallId; return entity;
  }

  function wallEntityScore(entity) {
    return (entity?.doorEnabled ? 100 : 0) + (entity?.niches?.length || 0) * 10 + (entity?.thickness !== defaultInteriorWallThickness ? 2 : 0);
  }

  function mergeWallEntities(firstId, secondId) {
    if (!firstId || !secondId || firstId === secondId) return firstId || secondId;
    const first = state.wallEntities[firstId], second = state.wallEntities[secondId];
    if (!first || !second) return first ? firstId : secondId;
    const primaryId = wallEntityScore(second) > wallEntityScore(first) ? secondId : firstId, secondaryId = primaryId === firstId ? secondId : firstId;
    const primary = state.wallEntities[primaryId], secondary = state.wallEntities[secondaryId];
    if (!primary.doorEnabled && secondary.doorEnabled) physicalWallFields.forEach((field) => { primary[field] = JSON.parse(JSON.stringify(secondary[field])); });
    else if ((secondary.niches || []).length) primary.niches = [...(primary.niches || []), ...secondary.niches.filter((niche) => !(primary.niches || []).some((item) => item.roomId === niche.roomId && item.offset === niche.offset && item.length === niche.length))];
    state.rooms.forEach((room) => room.walls.forEach((wall) => { if (wall.wallId === secondaryId) bindWallEntity(wall, primaryId); }));
    delete state.wallEntities[secondaryId]; return primaryId;
  }

  function createWallNode(point) {
    const id = `node-${state.nextWallNodeId++}`;
    state.wallNodes[id] = { x: Number(point.x) || 0, y: Number(point.y) || 0, roomRefs: [] };
    return id;
  }

  function nearestWallNode(point, tolerance = 3) {
    let best = null;
    Object.entries(state.wallNodes || {}).forEach(([id, node]) => {
      const gap = distance(point, node);
      if (gap <= tolerance && (!best || gap < best.gap)) best = { id, gap };
    });
    return best?.id || null;
  }

  function bindRoomNodes(room) {
    if (!Array.isArray(room.nodeIds) || room.nodeIds.length !== room.points.length) room.nodeIds = [];
    room.points.forEach((point, index) => {
      let nodeId = room.nodeIds[index];
      if (!nodeId || !state.wallNodes[nodeId]) nodeId = nearestWallNode(point) || createWallNode(point);
      room.nodeIds[index] = nodeId;
    });
  }

  function mergeWallNodes(primaryId, secondaryId) {
    if (!primaryId || !secondaryId || primaryId === secondaryId || !state.wallNodes[primaryId] || !state.wallNodes[secondaryId]) return primaryId || secondaryId;
    state.rooms.forEach((room) => {
      if (!Array.isArray(room.nodeIds)) return;
      room.nodeIds = room.nodeIds.map((id) => id === secondaryId ? primaryId : id);
    });
    delete state.wallNodes[secondaryId];
    return primaryId;
  }

  function unifySegmentNodes(room, segment, otherRoom, otherSegment) {
    bindRoomNodes(room); bindRoomNodes(otherRoom);
    const pairs = [
      { a: segment.index, b: otherSegment.index },
      { a: segment.index, b: (otherSegment.index + 1) % otherRoom.points.length },
      { a: (segment.index + 1) % room.points.length, b: otherSegment.index },
      { a: (segment.index + 1) % room.points.length, b: (otherSegment.index + 1) % otherRoom.points.length },
    ].map((pair) => ({ ...pair, gap: distance(room.points[pair.a], otherRoom.points[pair.b]) })).filter((pair) => pair.gap <= 80).sort((a, b) => a.gap - b.gap);
    const usedA = new Set(), usedB = new Set();
    pairs.forEach((pair) => {
      if (usedA.has(pair.a) || usedB.has(pair.b)) return;
      const primaryId = room.id < otherRoom.id ? room.nodeIds[pair.a] : otherRoom.nodeIds[pair.b];
      const secondaryId = room.id < otherRoom.id ? otherRoom.nodeIds[pair.b] : room.nodeIds[pair.a];
      mergeWallNodes(primaryId, secondaryId); usedA.add(pair.a); usedB.add(pair.b);
    });
  }

  function relaxRoomGeometry(room, fixedNodeIds) {
    if (!room.closed || room.points.length < 3) return;
    const original = room.points.map((point) => ({ ...point })), working = room.points.map((point) => ({ ...point }));
    const vectors = room.walls.map((wall, index) => {
      const segment = roomSegments(room)[index], fallbackAngle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x), angle = Number.isFinite(wall.sketchAngle) ? wall.sketchAngle : fallbackAngle;
      const target = Math.max(1, Number(wall.length) || distance(segment.a, segment.b));
      return { x: Math.cos(angle) * target, y: Math.sin(angle) * target };
    });
    for (let iteration = 0; iteration < 80; iteration += 1) {
      const next = working.map((point) => ({ ...point }));
      working.forEach((point, index) => {
        if (fixedNodeIds.has(room.nodeIds[index])) return;
        const previousIndex = (index - 1 + working.length) % working.length, nextIndex = (index + 1) % working.length;
        const fromPrevious = { x: working[previousIndex].x + vectors[previousIndex].x, y: working[previousIndex].y + vectors[previousIndex].y };
        const fromNext = { x: working[nextIndex].x - vectors[index].x, y: working[nextIndex].y - vectors[index].y };
        next[index] = { x: (fromPrevious.x + fromNext.x + original[index].x * .12) / 2.12, y: (fromPrevious.y + fromNext.y + original[index].y * .12) / 2.12 };
      });
      working.splice(0, working.length, ...next);
    }
    working.forEach((point, index) => {
      if (fixedNodeIds.has(room.nodeIds[index])) return;
      const node = state.wallNodes[room.nodeIds[index]];
      if (node) { node.x = point.x; node.y = point.y; }
    });
  }

  function relaxConnectedRoomGraph(sourceRoom) {
    const processedRooms = new Set([sourceRoom.id]), queue = [sourceRoom.id];
    while (queue.length) {
      const sourceId = queue.shift();
      state.rooms.filter((room) => room.closed && !processedRooms.has(room.id)).forEach((room) => {
        const fixedNodeIds = new Set((room.nodeIds || []).filter((nodeId) => (state.wallNodes[nodeId]?.roomRefs || []).some((reference) => processedRooms.has(reference.roomId))));
        if (!fixedNodeIds.size) return;
        relaxRoomGeometry(room, fixedNodeIds); processedRooms.add(room.id); queue.push(room.id);
      });
    }
  }

  function reconcileWallNodes(sourceRoom = null) {
    state.wallNodes ||= {}; state.nextWallNodeId ||= 1;
    state.rooms.forEach(bindRoomNodes);
    if (sourceRoom) sourceRoom.points.forEach((point, index) => {
      const node = state.wallNodes[sourceRoom.nodeIds[index]];
      if (node) { node.x = point.x; node.y = point.y; }
    });
    if (sourceRoom) relaxConnectedRoomGraph(sourceRoom);
    state.rooms.filter((room) => room.closed).forEach((room) => roomSegments(room).forEach((segment) => {
      const shared = sharedWallInfo(room, segment);
      if (shared && room.id < shared.otherRoom.id) unifySegmentNodes(room, segment, shared.otherRoom, shared.otherSegment);
    }));
    Object.values(state.wallNodes).forEach((node) => { node.roomRefs = []; });
    state.rooms.forEach((room) => room.nodeIds.forEach((nodeId, index) => {
      const node = state.wallNodes[nodeId];
      if (!node) return;
      node.roomRefs.push({ roomId: room.id, pointIndex: index });
      room.points[index] = { x: node.x, y: node.y };
    }));
    const used = new Set(state.rooms.flatMap((room) => room.nodeIds || []));
    Object.keys(state.wallNodes).forEach((id) => { if (!used.has(id)) delete state.wallNodes[id]; });
    state.rooms.filter((room) => room.closed).forEach((room) => room.walls.forEach((wall, index) => {
      const segment = roomSegments(room)[index]; if (!segment) return;
      wall.actualLength = distance(segment.a, segment.b);
      wall.angle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x);
      if (!wall.measurementLocked) wall.length = wall.actualLength;
    }));
  }

  function reconcileUnifiedWallModel() {
    state.wallEntities ||= {}; state.nextWallEntityId ||= 1; state.wallNodes ||= {}; state.nextWallNodeId ||= 1;
    state.rooms.forEach(bindRoomNodes);
    state.rooms.forEach((room) => room.walls.forEach((wall) => bindWallEntity(wall)));
    state.rooms.filter((room) => room.closed).forEach((room) => roomSegments(room).forEach((segment) => {
      const shared = sharedWallInfo(room, segment); if (!shared) return;
      const wall = room.walls[segment.index], otherWall = shared.otherRoom.walls[shared.otherSegment.index];
      if (wall && otherWall) mergeWallEntities(wall.wallId, otherWall.wallId);
    }));
    Object.values(state.wallEntities).forEach((entity) => { entity.roomRefs = []; entity.geometry = null; });
    state.rooms.filter((room) => room.closed).forEach((room) => roomSegments(room).forEach((segment) => {
      const wall = room.walls[segment.index], entity = wall && state.wallEntities[wall.wallId]; if (!entity) return;
      const entityLength = Math.max(1, distance(segment.a, segment.b));
      entity.roomRefs.push({ roomId: room.id, segmentIndex: segment.index, direction: { x: (segment.b.x - segment.a.x) / entityLength, y: (segment.b.y - segment.a.y) / entityLength } });
      if (!entity.geometry || room.id < entity.geometry.roomId) entity.geometry = { roomId: room.id, start: { ...segment.a }, end: { ...segment.b } };
    }));
    const usedIds = new Set(state.rooms.flatMap((room) => room.walls.map((wall) => wall.wallId)));
    Object.keys(state.wallEntities).forEach((id) => { if (!usedIds.has(id)) delete state.wallEntities[id]; });
    reconcileWallNodes();
  }

  function autosaveStatus(message, mode = '') {
    const status = $('autosave-status');
    if (!status) return;
    status.textContent = message; status.classList.toggle('is-saving', mode === 'saving'); status.classList.toggle('is-error', mode === 'error');
  }

  function projectSnapshot() {
    return JSON.stringify({ state, nextRoomId, viewport: { zoomScale, zoomCenter, angleSnapEnabled, measurementUnit } });
  }

  function projectPayload() {
    saveProjectNow();
    return { app: 'Фактура Паркета', kind: 'floor-planner-project', schema: projectFileSchema, version: plannerVersion, exportedAt: new Date().toISOString(), ...JSON.parse(projectSnapshot()) };
  }

  function bytesToBase64Url(bytes) {
    let binary = '';
    for (let index = 0; index < bytes.length; index += 0x8000) binary += String.fromCharCode(...bytes.subarray(index, index + 0x8000));
    return window.btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
  }

  function base64UrlToBytes(value) {
    const base64 = String(value || '').replace(/-/g, '+').replace(/_/g, '/'), padded = base64 + '='.repeat((4 - (base64.length % 4)) % 4);
    let binary;
    try { binary = window.atob(padded); } catch (error) { throw new Error('Ссылка на проект повреждена.'); }
    const bytes = new Uint8Array(binary.length);
    for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
    return bytes;
  }

  async function createSharedProjectToken(payload = projectPayload()) {
    const bytes = new TextEncoder().encode(JSON.stringify(payload));
    if (typeof window.CompressionStream === 'function') {
      const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('gzip'));
      const compressed = new Uint8Array(await new Response(stream).arrayBuffer());
      return `g.${bytesToBase64Url(compressed)}`;
    }
    return `j.${bytesToBase64Url(bytes)}`;
  }

  async function decodeSharedProjectToken(token) {
    if (!token || token.length > sharedProjectMaxTokenLength) throw new Error('Ссылка на проект слишком большая или повреждена.');
    const separator = token.indexOf('.'), mode = token.slice(0, separator), bytes = base64UrlToBytes(token.slice(separator + 1));
    let decoded;
    if (mode === 'g') {
      if (typeof window.DecompressionStream !== 'function') throw new Error('Этот браузер не может открыть сжатую ссылку. Используйте файл проекта.');
      const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
      decoded = await new Response(stream).text();
    } else if (mode === 'j') decoded = new TextDecoder().decode(bytes);
    else throw new Error('Формат ссылки на проект не поддерживается.');
    if (decoded.length > sharedProjectMaxJsonLength) throw new Error('Проект в ссылке слишком большой.');
    try { return JSON.parse(decoded); } catch (error) { throw new Error('Ссылка на проект повреждена.'); }
  }

  async function copyProjectLinkText(value) {
    if (navigator.clipboard?.writeText && window.isSecureContext) { await navigator.clipboard.writeText(value); return; }
    const input = document.createElement('textarea'); input.value = value; input.readOnly = true; input.style.cssText = 'position:fixed;left:-9999px;top:0'; document.body.append(input); input.select();
    const copied = document.execCommand('copy'); input.remove(); if (!copied) throw new Error('Не удалось скопировать ссылку.');
  }

  async function createProjectShareLink({ copy = true } = {}) {
    const token = await createSharedProjectToken(), url = new URL(window.location.href);
    url.search = ''; url.hash = `project=${token}`;
    if (url.hash.length > sharedProjectMaxTokenLength + 9) throw new Error('Проект слишком большой для ссылки. Скачайте файл проекта.');
    if (copy) await copyProjectLinkText(url.href);
    return url.href;
  }

  async function loadSharedProjectFromLocation() {
    const token = new URLSearchParams(window.location.hash.slice(1)).get('project');
    if (!token) return false;
    const payload = await decodeSharedProjectToken(token); applyImportedProject(payload); autosaveStatus('Проект открыт по ссылке и сохранён'); return true;
  }

  function saveProjectNow() {
    if (autosaveSuspended || !autosaveAvailable) return false;
    if (autosaveTimer) { clearTimeout(autosaveTimer); autosaveTimer = null; }
    try {
      const snapshot = projectSnapshot();
      if (snapshot === lastSavedSnapshot) {
        if (lastSavedAt) autosaveStatus(`Сохранено в ${lastSavedAt.toLocaleTimeString('ru-RU', { hour: '2-digit', minute: '2-digit' })}`);
        return true;
      }
      const project = JSON.parse(snapshot), savedAt = new Date();
      window.localStorage.setItem(autosaveKey, JSON.stringify({ schema: autosaveSchema, savedAt: savedAt.toISOString(), ...project }));
      lastSavedSnapshot = snapshot; lastSavedAt = savedAt;
      autosaveStatus(`Сохранено в ${savedAt.toLocaleTimeString('ru-RU', { hour: '2-digit', minute: '2-digit' })}`);
      return true;
    } catch (error) {
      autosaveAvailable = false; autosaveStatus('Автосохранение недоступно', 'error'); return false;
    }
  }

  function scheduleAutosave() {
    if (autosaveSuspended || !autosaveAvailable) return;
    if (projectSnapshot() === lastSavedSnapshot) return;
    if (autosaveTimer) clearTimeout(autosaveTimer);
    autosaveStatus('Сохранение…', 'saving');
    autosaveTimer = window.setTimeout(saveProjectNow, 450);
  }

  function restoreAutosavedProject() {
    try {
      const raw = window.localStorage.getItem(autosaveKey);
      if (!raw) { autosaveStatus('Автосохранение включено'); return false; }
      const project = JSON.parse(raw);
      if (project.schema !== autosaveSchema || !project.state || !Array.isArray(project.state.rooms) || !project.state.rooms.length) throw new Error('Несовместимое сохранение');
      Object.assign(state, project.state);
      nextRoomId = Math.max(Number(project.nextRoomId) || 1, ...state.rooms.map((room) => Number(room.id) + 1));
      if (project.viewport) {
        zoomScale = clamp(Number(project.viewport.zoomScale) || 1, .15, 8); zoomTargetScale = zoomScale;
        zoomCenter = project.viewport.zoomCenter && Number.isFinite(project.viewport.zoomCenter.x) && Number.isFinite(project.viewport.zoomCenter.y) ? { ...project.viewport.zoomCenter } : null; zoomTargetCenter = zoomCenter ? { ...zoomCenter } : null;
        angleSnapEnabled = project.viewport.angleSnapEnabled !== false; measurementUnit = project.viewport.measurementUnit === 'cm' ? 'cm' : 'mm';
      }
      reconcileUnifiedWallModel();
      const errors = validatePlanGeometry();
      if (errors.length) throw new Error(errors[0]);
      lastSavedSnapshot = projectSnapshot(); lastSavedAt = project.savedAt ? new Date(project.savedAt) : null;
      autosaveStatus(lastSavedAt && !Number.isNaN(lastSavedAt.getTime()) ? `Восстановлено · ${lastSavedAt.toLocaleTimeString('ru-RU', { hour: '2-digit', minute: '2-digit' })}` : 'Проект восстановлен');
      return true;
    } catch (error) {
      try { window.localStorage.removeItem(autosaveKey); } catch (storageError) { autosaveAvailable = false; }
      autosaveStatus('Сохранение повреждено и очищено', 'error'); return false;
    }
  }

  function safeProjectName() {
    const first = state.rooms.find((room) => room.closed)?.name || 'проект-паркета';
    return first.toLocaleLowerCase('ru-RU').replace(/[^a-zа-яё0-9]+/gi, '-').replace(/^-+|-+$/g, '').slice(0, 48) || 'проект-паркета';
  }

  function exportProjectFile() {
    const payload = projectPayload();
    const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }), url = URL.createObjectURL(blob), link = document.createElement('a');
    link.href = url; link.download = `${safeProjectName()}.faktura.json`; document.body.append(link); link.click(); link.remove(); window.setTimeout(() => URL.revokeObjectURL(url), 1000);
    autosaveStatus('Файл проекта скачан');
  }

  function normalizedImportedRooms(projectState) {
    if (!Array.isArray(projectState?.rooms) || !projectState.rooms.length || projectState.rooms.length > 200) throw new Error('В файле нет корректных помещений.');
    return projectState.rooms.map((rawRoom, index) => {
      if (!Array.isArray(rawRoom.points) || rawRoom.points.length > 500) throw new Error(`Помещение ${index + 1}: повреждён контур.`);
      const room = { ...newRoom(Number(rawRoom.id) || index + 1, String(rawRoom.name || `Комната ${index + 1}`).replace(/[<>]/g, '').slice(0, 40)), ...rawRoom };
      room.name = String(room.name || `Комната ${index + 1}`).replace(/[<>]/g, '').slice(0, 40);
      room.points = rawRoom.points.map((point) => ({ x: Number(point.x), y: Number(point.y) }));
      if (room.points.some((point) => !Number.isFinite(point.x) || !Number.isFinite(point.y))) throw new Error(`Помещение ${index + 1}: некорректные координаты.`);
      room.walls = Array.isArray(rawRoom.walls) ? rawRoom.walls : [];
      room.packArea = clamp(Number(rawRoom.packArea) || 1.8, .1, 20); room.startX = rawRoom.startX != null && Number.isFinite(Number(rawRoom.startX)) ? Number(rawRoom.startX) : null; room.startY = rawRoom.startY != null && Number.isFinite(Number(rawRoom.startY)) ? Number(rawRoom.startY) : null;
      return room;
    });
  }

  function applyImportedProject(payload) {
    if (payload?.kind !== 'floor-planner-project' || Number(payload.schema) !== projectFileSchema || !payload.state) throw new Error('Это не файл проекта «Фактура Паркета» или его версия не поддерживается.');
    const backup = historySnapshot(), backupViewport = { zoomScale, zoomCenter, zoomTargetScale, zoomTargetCenter, angleSnapEnabled, measurementUnit }, previousHistoryLength = history.length, previousRedo = redoHistory.map((snapshot) => JSON.parse(JSON.stringify(snapshot)));
    try {
      const imported = payload.state, rooms = normalizedImportedRooms(imported);
      rememberState();
      state.currentStep = clamp(Number(imported.currentStep) || 1, 1, 4); state.activeRoomId = Number(imported.activeRoomId) || rooms[0].id; state.selectedWall = Math.max(0, Number(imported.selectedWall) || 0);
      state.continuousLayout = imported.continuousLayout !== false; state.cutControlEnabled = Boolean(imported.cutControlEnabled); state.minCutLength = clamp(Number(imported.minCutLength) || 150, 30, 500); state.notes = String(imported.notes || 'Размеры проверить по месту перед началом работ.').slice(0, 2000);
      state.rooms = rooms; state.wallEntities = imported.wallEntities && typeof imported.wallEntities === 'object' ? imported.wallEntities : {}; state.nextWallEntityId = Math.max(1, Number(imported.nextWallEntityId) || 1); state.wallNodes = imported.wallNodes && typeof imported.wallNodes === 'object' ? imported.wallNodes : {}; state.nextWallNodeId = Math.max(1, Number(imported.nextWallNodeId) || 1);
      if (!state.rooms.some((room) => room.id === state.activeRoomId)) state.activeRoomId = state.rooms[0].id;
      nextRoomId = Math.max(Number(payload.nextRoomId) || 1, ...state.rooms.map((room) => Number(room.id) + 1));
      zoomScale = clamp(Number(payload.viewport?.zoomScale) || 1, 1, 8); zoomTargetScale = zoomScale; zoomCenter = payload.viewport?.zoomCenter && Number.isFinite(payload.viewport.zoomCenter.x) && Number.isFinite(payload.viewport.zoomCenter.y) ? { ...payload.viewport.zoomCenter } : null; zoomTargetCenter = zoomCenter ? { ...zoomCenter } : null; angleSnapEnabled = payload.viewport?.angleSnapEnabled !== false; measurementUnit = payload.viewport?.measurementUnit === 'cm' ? 'cm' : 'mm';
      reconcileUnifiedWallModel();
      const errors = validatePlanGeometry(); if (errors.length) throw new Error(errors[0]);
      lastSavedSnapshot = ''; lastSavedAt = null; lastValidationError = ''; geometryEdit = null; cornerDrag = null; measurement = null; partitionMode = false; partitionDraft = null; layoutStartMode = false; layoutOptimizationOptions = [];
      $('room-name').value = activeRoom().name; $('plan-notes').value = state.notes; syncAngleSnapControl(); syncPatternControls(); goToStep(state.currentStep); saveProjectNow(); autosaveStatus('Проект открыт и сохранён');
    } catch (error) {
      Object.assign(state, backup.state); nextRoomId = backup.nextRoomId; ({ zoomScale, zoomCenter, zoomTargetScale, zoomTargetCenter, angleSnapEnabled, measurementUnit } = backupViewport); reconcileUnifiedWallModel(); history.length = previousHistoryLength; redoHistory.splice(0, redoHistory.length, ...previousRedo); updateHistoryAvailability(); throw error;
    }
  }

  async function importProjectFile(file) {
    if (!file) return;
    if (file.size > 5 * 1024 * 1024) throw new Error('Файл слишком большой. Максимальный размер — 5 МБ.');
    let payload;
    try { payload = JSON.parse(await file.text()); } catch (error) { throw new Error('Не удалось прочитать JSON-файл проекта.'); }
    applyImportedProject(payload);
  }

  function updateHistoryAvailability() {
    const undoDisabled = history.length === 0, redoDisabled = redoHistory.length === 0;
    $('undo-action').disabled = undoDisabled; $('redo-action').disabled = redoDisabled;
    if ($('canvas-undo-action')) $('canvas-undo-action').disabled = undoDisabled;
    if ($('canvas-redo-action')) $('canvas-redo-action').disabled = redoDisabled;
    if ($('mobile-wizard-prev')) $('mobile-wizard-prev').disabled = undoDisabled;
    if ($('mobile-wizard-next')) $('mobile-wizard-next').disabled = redoDisabled;
  }

  function requestInteractiveRender() {
    if (interactiveRenderFrame != null) return;
    interactiveRenderFrame = requestAnimationFrame(() => { interactiveRenderFrame = null; render(); });
  }

  function historySnapshot() { return { state: JSON.parse(JSON.stringify(state)), nextRoomId }; }

  function rememberState() {
    const snapshot = historySnapshot(), previous = history.at(-1);
    if (!previous || JSON.stringify(previous) !== JSON.stringify(snapshot)) history.push(snapshot);
    if (history.length > 100) history.shift();
    redoHistory.length = 0; updateHistoryAvailability();
  }

  function rememberControlInput() { if (!controlInputHistory) { rememberState(); controlInputHistory = true; } }
  function finishControlInput() { controlInputHistory = false; }

  function restoreHistorySnapshot(snapshot, message) {
    Object.assign(state, snapshot.state); nextRoomId = snapshot.nextRoomId; reconcileUnifiedWallModel();
    geometryEdit = null; cornerDrag = null; cursorPoint = null; patternDrag = null; dimensionInputHistory = false; controlInputHistory = false; partitionMode = false; partitionDraft = null;
    if ($('geometry-editor').open) $('geometry-editor').close();
    $('room-name').value = activeRoom().name; $('plan-notes').value = state.notes;
    goToStep(clamp(Number(state.currentStep) || 1, 1, 4)); updateHistoryAvailability();
    $('drawing-hint').textContent = message;
  }

  function undoAction() {
    const previous = history.pop(); if (!previous) return;
    redoHistory.push(historySnapshot()); if (redoHistory.length > 100) redoHistory.shift();
    restoreHistorySnapshot(previous, 'Последнее действие отменено');
  }

  function redoAction() {
    const next = redoHistory.pop(); if (!next) return;
    history.push(historySnapshot()); if (history.length > 100) history.shift();
    restoreHistorySnapshot(next, 'Отменённое действие повторено');
  }

  const num = (input, fallback = 0) => { const value = Number.parseFloat(input.value); return Number.isFinite(value) ? value : fallback; };
  const clamp = (value, min, max) => Math.max(min, Math.min(max, value));
  const oppositeSide = (value) => value === 'inside' ? 'outside' : value === 'outside' ? 'inside' : value;
  const oppositeHinge = (value) => value === 'end' ? 'start' : 'end';
  const doorPresetOffset = (mode) => mode === 'inside' ? 25 : mode === 'outside' ? -25 : 0;
  const storedDoorMode = (wall) => wall?.doorJointMode || (Math.abs(Number(wall?.doorJointOffset) || 0) < .1 ? 'center' : 'custom');
  const displayDoorValue = (reference, value, type = 'side') => reference.interior && !reference.ownsSharedWall ? (type === 'hinge' ? oppositeHinge(value) : oppositeSide(value)) : value;
  const snap = (value, step = 100) => Math.round(value / step) * step;
  const format = (value, digits = 2) => value.toLocaleString('ru-RU', { minimumFractionDigits: digits, maximumFractionDigits: digits });
  const setAttrs = (node, attrs) => Object.entries(attrs).forEach(([key, value]) => node.setAttribute(key, String(value)));
  const svgNode = (name, attrs = {}) => { const node = document.createElementNS(svgNS, name); setAttrs(node, attrs); return node; };
  const activeRoom = () => state.rooms.find((room) => room.id === state.activeRoomId) || state.rooms[0];
  const distance = (a, b) => Math.hypot(b.x - a.x, b.y - a.y);
  const polygonPath = (points) => points.length > 2 ? `M${points.map((point) => `${point.x} ${point.y}`).join(' L')} Z` : '';
  const layoutProperties = ['pattern', 'boardLength', 'boardWidth', 'moduleSize', 'packArea', 'chevronAngle', 'chevronAngleMode', 'angle', 'offsetX', 'offsetY', 'startX', 'startY'];
  function copyLayout(source, target) { layoutProperties.forEach((property) => { target[property] = source[property]; }); }
  function connectedLayoutGroups() {
    const rooms = state.rooms.filter((room) => room.closed), groups = [], visited = new Set();
    rooms.forEach((start) => {
      if (visited.has(start.id)) return;
      const group = [], queue = [start]; visited.add(start.id);
      while (queue.length) {
        const room = queue.shift(); group.push(room);
        roomSegments(room).forEach((segment) => { const shared = sharedWallInfo(room, segment), neighbor = shared?.otherRoom; if (neighbor?.closed && !visited.has(neighbor.id)) { visited.add(neighbor.id); queue.push(neighbor); } });
      }
      groups.push(group);
    });
    return groups;
  }
  function connectedLayoutGroup(room) { if (!room?.closed) return room ? [room] : []; return connectedLayoutGroups().find((group) => group.some((item) => item.id === room.id)) || [room]; }
  function layoutRooms() { return state.continuousLayout ? connectedLayoutGroup(activeRoom()) : [activeRoom()]; }
  function updateLayout(mutator) { layoutRooms().forEach(mutator); }
  function syncContinuousLayout(source = activeRoom()) { connectedLayoutGroup(source).forEach((room) => copyLayout(source, room)); }

  function polygonArea(points) {
    if (points.length < 3) return 0;
    let sum = 0;
    points.forEach((point, index) => { const next = points[(index + 1) % points.length]; sum += point.x * next.y - next.x * point.y; });
    return Math.abs(sum) / 2;
  }

  function pointInPolygon(point, points) {
    let inside = false;
    for (let index = 0, previous = points.length - 1; index < points.length; previous = index, index += 1) {
      const a = points[index], b = points[previous];
      const crosses = (a.y > point.y) !== (b.y > point.y) && point.x < (b.x - a.x) * (point.y - a.y) / (b.y - a.y) + a.x;
      if (crosses) inside = !inside;
    }
    return inside;
  }

  function roomAtPoint(point) {
    const rooms = state.rooms.filter((room) => room.closed && pointInPolygon(point, room.points));
    return rooms.find((room) => room.id === state.activeRoomId) || rooms.at(-1) || null;
  }

  function measurementRoomAtPoint(point) {
    const room = roomAtPoint(point);
    if (room) return room;
    const wall = closestWall(point);
    return wall && wall.gap <= hitTolerance(20) ? wall.room : null;
  }

  function snapMeasurementStart(point, room) {
    let best = null;
    roomSegments(room).forEach((segment) => {
      const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, lengthSquared = vx * vx + vy * vy || 1;
      const t = clamp(((point.x - segment.a.x) * vx + (point.y - segment.a.y) * vy) / lengthSquared, 0, 1);
      const projection = { x: segment.a.x + vx * t, y: segment.a.y + vy * t }, gap = distance(point, projection);
      const wallLength = Math.max(1, Math.sqrt(lengthSquared)), leftNormal = { x: -vy / wallLength, y: vx / wallLength };
      const inwardSign = signedArea(room.points) >= 0 ? 1 : -1, inward = { x: leftNormal.x * inwardSign, y: leftNormal.y * inwardSign };
      const reference = wallReference(room, segment.index), thickness = reference.interior ? (reference.wall?.thickness || defaultInteriorWallThickness) : exteriorWallStroke;
      const edgePoint = { x: projection.x + inward.x * thickness / 2, y: projection.y + inward.y * thickness / 2 };
      if (!best || gap < best.gap) best = { point: edgePoint, segment, gap, thickness };
    });
    return best || { point, segment: null, gap: 0 };
  }

  function formatMeasurement(length) {
    return measurementUnit === 'cm' ? `${format(length / 10, 1)} см` : `${Math.round(length)} мм`;
  }

  function constrainMeasurementEnd(start, point, wallSegment) {
    if (!wallSegment) return point;
    const wallLength = Math.max(1, distance(wallSegment.a, wallSegment.b));
    const normal = { x: -(wallSegment.b.y - wallSegment.a.y) / wallLength, y: (wallSegment.b.x - wallSegment.a.x) / wallLength };
    const alongNormal = (point.x - start.x) * normal.x + (point.y - start.y) * normal.y;
    return { x: start.x + normal.x * alongNormal, y: start.y + normal.y * alongNormal };
  }

  function signedArea(points) {
    let sum = 0;
    points.forEach((point, index) => { const next = points[(index + 1) % points.length]; sum += point.x * next.y - next.x * point.y; });
    return sum / 2;
  }

  function roomSegments(room) {
    if (!room.closed || room.points.length < 3) return [];
    return room.points.map((a, index) => ({ a, b: room.points[(index + 1) % room.points.length], index, room }));
  }

  function segmentsIntersect(first, second) {
    const epsilon = .001;
    const orientation = (a, b, c) => (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
    const onSegment = (a, b, point) => point.x >= Math.min(a.x, b.x) - epsilon && point.x <= Math.max(a.x, b.x) + epsilon && point.y >= Math.min(a.y, b.y) - epsilon && point.y <= Math.max(a.y, b.y) + epsilon;
    const firstA = orientation(first.a, first.b, second.a), firstB = orientation(first.a, first.b, second.b), secondA = orientation(second.a, second.b, first.a), secondB = orientation(second.a, second.b, first.b);
    if (((firstA > epsilon && firstB < -epsilon) || (firstA < -epsilon && firstB > epsilon)) && ((secondA > epsilon && secondB < -epsilon) || (secondA < -epsilon && secondB > epsilon))) return true;
    return Math.abs(firstA) <= epsilon && onSegment(first.a, first.b, second.a) || Math.abs(firstB) <= epsilon && onSegment(first.a, first.b, second.b) || Math.abs(secondA) <= epsilon && onSegment(second.a, second.b, first.a) || Math.abs(secondB) <= epsilon && onSegment(second.a, second.b, first.b);
  }

  function validateRoomGeometry(room) {
    if (!room.closed) return [];
    const errors = [], segments = roomSegments(room), roomLabel = `«${room.name}»`;
    if (room.points.length < 3 || polygonArea(room.points) < 1) errors.push(`${roomLabel}: помещение не имеет корректной площади.`);
    segments.forEach((segment) => {
      const actual = distance(segment.a, segment.b), wall = room.walls[segment.index];
      if (actual < 1) errors.push(`${roomLabel}: стена ${segment.index + 1} имеет нулевую длину.`);
      if (wall?.measurementLocked && Math.abs(actual - Number(wall.length)) > Math.max(5, Number(wall.length) * .002)) errors.push(`${roomLabel}: размер стены ${segment.index + 1} конфликтует с общей геометрией. Измените соседний размер или угол.`);
    });
    for (let firstIndex = 0; firstIndex < segments.length; firstIndex += 1) {
      for (let secondIndex = firstIndex + 1; secondIndex < segments.length; secondIndex += 1) {
        const adjacent = secondIndex === firstIndex + 1 || firstIndex === 0 && secondIndex === segments.length - 1;
        if (!adjacent && segmentsIntersect(segments[firstIndex], segments[secondIndex])) errors.push(`${roomLabel}: стены ${firstIndex + 1} и ${secondIndex + 1} пересекаются.`);
      }
    }
    segments.forEach((segment) => {
      const reference = wallReference(room, segment.index), wall = reference.wall, wallLength = Math.max(0, reference.end - reference.start);
      if (!wall) return;
      if (wall.doorEnabled) {
        const doorWidth = Number(wall.doorWidth), doorOffset = Number(wall.doorOffset);
        if (!Number.isFinite(doorWidth) || doorWidth <= 0 || doorWidth >= wallLength) errors.push(`${roomLabel}: проём на стене ${segment.index + 1} должен быть короче стены.`);
        if (!Number.isFinite(doorOffset) || doorOffset < 0 || doorOffset + doorWidth > wallLength + .5) errors.push(`${roomLabel}: проём на стене ${segment.index + 1} выходит за границы стены.`);
      }
      if (Array.isArray(wall.niches)) wall.niches.filter((niche) => niche.roomId === room.id).forEach((niche) => {
        if (!Number.isFinite(Number(niche.offset)) || niche.offset < 0 || niche.offset > distance(segment.a, segment.b)) errors.push(`${roomLabel}: дополнительная стена выходит за границы стены ${segment.index + 1}.`);
        if (!Number.isFinite(Number(niche.length)) || niche.length <= 0) errors.push(`${roomLabel}: у дополнительной стены должна быть положительная длина.`);
      });
    });
    return [...new Set(errors)];
  }

  function validateUnifiedWallModel() {
    const errors = [];
    Object.entries(state.wallEntities || {}).forEach(([wallId, entity]) => {
      if (!entity?.roomRefs || entity.roomRefs.length < 2) return;
      const segments = entity.roomRefs.map((reference) => {
        const room = state.rooms.find((item) => item.id === reference.roomId);
        return room ? roomSegments(room)[reference.segmentIndex] : null;
      }).filter(Boolean);
      if (segments.length < 2) return;
      const base = segments[0], baseLength = Math.max(1, distance(base.a, base.b)), ux = (base.b.x - base.a.x) / baseLength, uy = (base.b.y - base.a.y) / baseLength;
      segments.slice(1).forEach((segment) => {
        const length = Math.max(1, distance(segment.a, segment.b)), vx = (segment.b.x - segment.a.x) / length, vy = (segment.b.y - segment.a.y) / length;
        const gapA = Math.abs((segment.a.x - base.a.x) * uy - (segment.a.y - base.a.y) * ux), gapB = Math.abs((segment.b.x - base.a.x) * uy - (segment.b.y - base.a.y) * ux);
        if (Math.abs(ux * vy - uy * vx) > .025 || Math.max(gapA, gapB) > 80) errors.push(`Общая стена ${wallId} разошлась между помещениями.`);
      });
    });
    return [...new Set(errors)];
  }

  function validatePlanGeometry() { return [...state.rooms.flatMap(validateRoomGeometry), ...validateUnifiedWallModel()]; }

  function auditLocation(message) {
    const room = state.rooms.find((item) => message.includes(`«${item.name}»`)), wallMatch = message.match(/стен(?:а|е|ы)?\s+(\d+)/i);
    return { roomId: room?.id ?? null, wallIndex: wallMatch ? Math.max(0, Number(wallMatch[1]) - 1) : null };
  }

  function strictlyInsideRoom(point, room) {
    if (!pointInPolygon(point, room.points)) return false;
    return roomSegments(room).every((segment) => {
      const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, lengthSquared = vx * vx + vy * vy || 1, t = clamp(((point.x - segment.a.x) * vx + (point.y - segment.a.y) * vy) / lengthSquared, 0, 1);
      return distance(point, { x: segment.a.x + vx * t, y: segment.a.y + vy * t }) > 2;
    });
  }

  function roomsOverlap(first, second) {
    const orientation = (a, b, c) => (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x), epsilon = .001;
    const crosses = (a, b) => { const firstA = orientation(a.a, a.b, b.a), firstB = orientation(a.a, a.b, b.b), secondA = orientation(b.a, b.b, a.a), secondB = orientation(b.a, b.b, a.b); return firstA * firstB < -epsilon && secondA * secondB < -epsilon; };
    if (roomSegments(first).some((firstSegment) => roomSegments(second).some((secondSegment) => crosses(firstSegment, secondSegment)))) return true;
    return first.points.some((point) => strictlyInsideRoom(point, second)) || second.points.some((point) => strictlyInsideRoom(point, first));
  }

  function buildPlanAudit() {
    const errors = [], warnings = [], add = (target, message, roomId = null, wallIndex = null) => target.push({ message, roomId, wallIndex });
    state.rooms.forEach((room) => {
      if (!room.closed) { add(errors, `«${room.name}»: контур не замкнут.`, room.id); return; }
      const unlocked = room.walls.filter((wall) => !wall.measurementLocked).length;
      if (unlocked) add(warnings, `«${room.name}»: ${unlocked} ${unlocked === 1 ? 'стена осталась' : 'стены остались'} в эскизном размере.`, room.id);
      roomSegments(room).forEach((segment) => {
        const wallLength = distance(segment.a, segment.b), reference = wallReference(room, segment.index), wall = reference.wall;
        if (wallLength < 300) add(warnings, `«${room.name}»: стена ${segment.index + 1} короче 300 мм — проверьте замер.`, room.id, segment.index);
        if (wall?.doorEnabled) {
          const width = Number(wall.doorWidth) || 0, offset = Number(wall.doorOffset) || 0, endRemainder = Math.max(0, reference.end - reference.start - offset - width);
          if (offset < 50 || endRemainder < 50) add(warnings, `«${room.name}»: проём на стене ${segment.index + 1} почти вплотную подходит к углу.`, room.id, segment.index);
        }
      });
      room.points.forEach((point, index) => {
        const previous = room.points[(index - 1 + room.points.length) % room.points.length], next = room.points[(index + 1) % room.points.length], firstLength = Math.max(1, distance(point, previous)), secondLength = Math.max(1, distance(point, next));
        const cosine = clamp(((previous.x - point.x) * (next.x - point.x) + (previous.y - point.y) * (next.y - point.y)) / (firstLength * secondLength), -1, 1), angle = Math.acos(cosine) * 180 / Math.PI;
        if (angle < 25) add(warnings, `«${room.name}»: угол ${index + 1} слишком острый (${Math.round(angle)}°).`, room.id, index);
      });
    });
    validatePlanGeometry().forEach((message) => { const location = auditLocation(message); add(errors, message, location.roomId, location.wallIndex); });
    const closed = state.rooms.filter((room) => room.closed);
    for (let firstIndex = 0; firstIndex < closed.length; firstIndex += 1) for (let secondIndex = firstIndex + 1; secondIndex < closed.length; secondIndex += 1) if (roomsOverlap(closed[firstIndex], closed[secondIndex])) add(errors, `Помещения «${closed[firstIndex].name}» и «${closed[secondIndex].name}» перекрываются.`, closed[firstIndex].id);
    const unique = (items) => [...new Map(items.map((item) => [`${item.message}|${item.roomId}|${item.wallIndex}`, item])).values()];
    return { errors: unique(errors), warnings: unique(warnings) };
  }

  function renderPlanAudit(report = buildPlanAudit()) {
    lastPlanAudit = report; const panel = $('plan-audit'), list = $('plan-audit-list'), total = report.errors.length + report.warnings.length; list.replaceChildren();
    panel.classList.toggle('has-errors', report.errors.length > 0); panel.classList.toggle('is-ok', total === 0);
    $('plan-audit-summary').textContent = report.errors.length ? `${report.errors.length} ${report.errors.length === 1 ? 'ошибка' : 'ошибок'} блокируют раскладку · предупреждений: ${report.warnings.length}` : report.warnings.length ? `План готов · предупреждений: ${report.warnings.length}` : 'План проверен — можно выбирать раскладку.';
    const items = [...report.errors.map((item) => ({ ...item, severity: 'error' })), ...report.warnings.map((item) => ({ ...item, severity: 'warning' }))];
    items.slice(0, 40).forEach((item, index) => { const button = document.createElement('button'); button.type = 'button'; button.className = `plan-audit-item is-${item.severity}`; button.dataset.auditIndex = index; button.innerHTML = `<i>${item.severity === 'error' ? '!' : '?'}</i><span></span>`; button.querySelector('span').textContent = item.message; list.append(button); });
    if (!items.length) { const empty = document.createElement('p'); empty.className = 'plan-audit-empty'; empty.textContent = 'Геометрия, стены, двери и замеры прошли проверку.'; list.append(empty); }
    return report;
  }

  function focusAuditIssue(issue) {
    if (!issue) return;
    const room = state.rooms.find((item) => item.id === issue.roomId); if (room) state.activeRoomId = room.id;
    if (Number.isInteger(issue.wallIndex)) state.selectedWall = clamp(issue.wallIndex, 0, Math.max(0, activeRoom().walls.length - 1));
    renderDimensionControls(); render(); scrollMobileWizard('plan');
  }

  function runPlanAudit({ focusFirst = false } = {}) {
    const report = renderPlanAudit(buildPlanAudit()); if (focusFirst && report.errors.length) focusAuditIssue(report.errors[0]); return report;
  }

  function showValidationError(message) {
    lastValidationError = message;
    $('dimension-status').textContent = message; $('dimension-status').classList.add('is-error'); $('drawing-hint').textContent = message;
  }

  function attemptPlanMutation(mutator) {
    const snapshot = { rooms: JSON.parse(JSON.stringify(state.rooms)), wallEntities: JSON.parse(JSON.stringify(state.wallEntities)), nextWallEntityId: state.nextWallEntityId, wallNodes: JSON.parse(JSON.stringify(state.wallNodes || {})), nextWallNodeId: state.nextWallNodeId };
    try { mutator(); reconcileUnifiedWallModel(); } catch (error) { state.rooms = snapshot.rooms; state.wallEntities = snapshot.wallEntities; state.nextWallEntityId = snapshot.nextWallEntityId; state.wallNodes = snapshot.wallNodes; state.nextWallNodeId = snapshot.nextWallNodeId; reconcileUnifiedWallModel(); showValidationError(error?.message || 'Не удалось перестроить контур.'); return false; }
    const errors = validatePlanGeometry();
    if (errors.length) { state.rooms = snapshot.rooms; state.wallEntities = snapshot.wallEntities; state.nextWallEntityId = snapshot.nextWallEntityId; state.wallNodes = snapshot.wallNodes; state.nextWallNodeId = snapshot.nextWallNodeId; reconcileUnifiedWallModel(); showValidationError(errors[0]); return false; }
    lastValidationError = ''; $('dimension-status').classList.remove('is-error'); return true;
  }

  function sharedWallInfo(room, segment) {
    const length = distance(segment.a, segment.b);
    if (length < 1) return null;
    const ux = (segment.b.x - segment.a.x) / length, uy = (segment.b.y - segment.a.y) / length;
    let best = null;
    state.rooms.filter((otherRoom) => otherRoom.closed && otherRoom.id !== room.id).forEach((otherRoom) => roomSegments(otherRoom).forEach((otherSegment) => {
      const otherLength = distance(otherSegment.a, otherSegment.b);
      if (otherLength < 1) return;
      const oux = (otherSegment.b.x - otherSegment.a.x) / otherLength, ouy = (otherSegment.b.y - otherSegment.a.y) / otherLength;
      if (Math.abs(ux * ouy - uy * oux) > .025) return;
      const lineGapA = Math.abs((otherSegment.a.x - segment.a.x) * uy - (otherSegment.a.y - segment.a.y) * ux);
      const lineGapB = Math.abs((otherSegment.b.x - segment.a.x) * uy - (otherSegment.b.y - segment.a.y) * ux);
      if (Math.max(lineGapA, lineGapB) > 80) return;
      const projectionA = (otherSegment.a.x - segment.a.x) * ux + (otherSegment.a.y - segment.a.y) * uy;
      const projectionB = (otherSegment.b.x - segment.a.x) * ux + (otherSegment.b.y - segment.a.y) * uy;
      const start = Math.max(0, Math.min(projectionA, projectionB)), end = Math.min(length, Math.max(projectionA, projectionB));
      if (end - start < 200) return;
      const sharedStart = { x: segment.a.x + ux * start, y: segment.a.y + uy * start }, sharedEnd = { x: segment.a.x + ux * end, y: segment.a.y + uy * end };
      const otherProjectionA = (sharedStart.x - otherSegment.a.x) * oux + (sharedStart.y - otherSegment.a.y) * ouy;
      const otherProjectionB = (sharedEnd.x - otherSegment.a.x) * oux + (sharedEnd.y - otherSegment.a.y) * ouy;
      const candidate = { otherRoom, otherSegment, start, end, otherStart: Math.min(otherProjectionA, otherProjectionB), otherEnd: Math.max(otherProjectionA, otherProjectionB), overlap: end - start };
      if (!best || candidate.overlap > best.overlap) best = candidate;
    }));
    return best;
  }

  function wallReference(room, index) {
    const segment = roomSegments(room)[index], shared = segment ? sharedWallInfo(room, segment) : null;
    if (!segment || !shared) return { interior: false, room, segment, wall: room.walls[index], start: 0, end: segment ? distance(segment.a, segment.b) : 0 };
    const ownsSharedWall = room.id < shared.otherRoom.id;
    const ownerRoom = ownsSharedWall ? room : shared.otherRoom;
    const ownerSegment = ownsSharedWall ? segment : shared.otherSegment;
    const ownerStart = ownsSharedWall ? shared.start : shared.otherStart;
    const ownerEnd = ownsSharedWall ? shared.end : shared.otherEnd;
    return { interior: true, room: ownerRoom, segment: ownerSegment, wall: ownerRoom.walls[ownerSegment.index], start: ownerStart, end: ownerEnd, shared, ownsSharedWall };
  }

  function initializeWalls(room) {
    room.walls = roomSegments(room).map((segment) => {
      const angle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x);
      return { length: Math.max(1, Math.round(distance(segment.a, segment.b) / 10) * 10), actualLength: distance(segment.a, segment.b), thickness: defaultInteriorWallThickness, doorEnabled: false, doorWidth: 900, doorOffset: 0, doorHinge: 'start', doorSwing: 'inside', doorJointMode: 'center', doorJointOffset: 0, niches: [], angle, sketchAngle: angle, measurementLocked: false };
    });
    room.walls.forEach((wall) => bindWallEntity(wall));
    state.selectedWall = 0;
  }

  function finishRoom(room = activeRoom()) {
    if (room.points.length < 3) return false;
    room.closed = true;
    initializeWalls(room);
    bindRoomNodes(room); reconcileWallNodes(room);
    const errors = validateRoomGeometry(room);
    if (errors.length) { room.closed = false; room.walls = []; showValidationError(errors[0]); return false; }
    lastValidationError = '';
    cursorPoint = null;
    return true;
  }

  function syncWallsFromPoints(room) {
    const previousWalls = room.walls;
    room.walls = roomSegments(room).map((segment) => ({
      wallId: previousWalls[segment.index]?.wallId,
      length: previousWalls[segment.index]?.measurementLocked ? previousWalls[segment.index].length : distance(segment.a, segment.b),
      actualLength: distance(segment.a, segment.b),
      thickness: previousWalls[segment.index]?.thickness || defaultInteriorWallThickness,
      doorEnabled: previousWalls[segment.index]?.doorEnabled || false,
      doorWidth: previousWalls[segment.index]?.doorWidth || 900,
      doorOffset: previousWalls[segment.index]?.doorOffset || 0,
      doorHinge: previousWalls[segment.index]?.doorHinge || 'start',
      doorSwing: previousWalls[segment.index]?.doorSwing || 'inside',
      doorJointMode: previousWalls[segment.index]?.doorJointMode || 'center',
      doorJointOffset: Number(previousWalls[segment.index]?.doorJointOffset) || 0,
      niches: previousWalls[segment.index]?.niches || [],
      angle: Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x),
      sketchAngle: previousWalls[segment.index]?.sketchAngle ?? Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x),
      measurementLocked: previousWalls[segment.index]?.measurementLocked || false,
    }));
    room.walls.forEach((wall) => bindWallEntity(wall));
  }

  function captureAttachedRooms(room) {
    const links = [];
    roomSegments(room).forEach((segment) => {
      const shared = sharedWallInfo(room, segment);
      if (!shared || links.some((link) => link.otherRoomId === shared.otherRoom.id)) return;
      const length = Math.max(1, distance(segment.a, segment.b)), ux = (segment.b.x - segment.a.x) / length, uy = (segment.b.y - segment.a.y) / length;
      links.push({ activeSegmentIndex: segment.index, otherRoomId: shared.otherRoom.id, sourceA: { x: segment.a.x + ux * shared.start, y: segment.a.y + uy * shared.start }, sourceB: { x: segment.a.x + ux * shared.end, y: segment.a.y + uy * shared.end }, startRatio: shared.start / length, endRatio: shared.end / length });
    });
    return links;
  }

  function transformAttachedRoom(room, sourceA, sourceB, targetA, targetB) {
    const sourceLength = Math.max(1, distance(sourceA, sourceB)), targetLength = Math.max(1, distance(targetA, targetB)), scale = targetLength / sourceLength;
    const rotation = Math.atan2(targetB.y - targetA.y, targetB.x - targetA.x) - Math.atan2(sourceB.y - sourceA.y, sourceB.x - sourceA.x), cosine = Math.cos(rotation), sine = Math.sin(rotation);
    room.points = room.points.map((point) => {
      const x = point.x - sourceA.x, y = point.y - sourceA.y;
      return { x: targetA.x + (x * cosine - y * sine) * scale, y: targetA.y + (x * sine + y * cosine) * scale };
    });
    room.walls.forEach((wall, index) => {
      const segment = roomSegments(room)[index], actualLength = distance(segment.a, segment.b), previousSketchAngle = wall.sketchAngle ?? wall.angle;
      wall.angle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x); wall.sketchAngle = previousSketchAngle + rotation; wall.actualLength = actualLength;
      if (!wall.measurementLocked) wall.length = actualLength;
    });
  }

  function solveClosedAngles(room, targets, baseDirections) {
    const total = targets.reduce((sum, length) => sum + length, 0), longest = Math.max(...targets);
    if (longest >= total - longest - .5) return null;
    const angles = baseDirections.map((direction) => direction.angle), inverseWeights = room.walls.map((wall, index) => wall.angleLocked || index === 0 ? 1e-8 : 1);
    for (let iteration = 0; iteration < 40; iteration += 1) {
      let residualX = 0, residualY = 0, matrixXX = 0, matrixXY = 0, matrixYY = 0;
      angles.forEach((angle, index) => {
        residualX += targets[index] * Math.cos(angle); residualY += targets[index] * Math.sin(angle);
        const jacobianX = -targets[index] * Math.sin(angle), jacobianY = targets[index] * Math.cos(angle), inverseWeight = inverseWeights[index];
        matrixXX += inverseWeight * jacobianX * jacobianX; matrixXY += inverseWeight * jacobianX * jacobianY; matrixYY += inverseWeight * jacobianY * jacobianY;
      });
      if (Math.hypot(residualX, residualY) < .05) break;
      const determinant = matrixXX * matrixYY - matrixXY * matrixXY;
      if (Math.abs(determinant) < 1e-8) return null;
      const lambdaX = (matrixYY * residualX - matrixXY * residualY) / determinant, lambdaY = (matrixXX * residualY - matrixXY * residualX) / determinant;
      angles.forEach((angle, index) => {
        const jacobianX = -targets[index] * Math.sin(angle), jacobianY = targets[index] * Math.cos(angle);
        const delta = clamp(-inverseWeights[index] * (jacobianX * lambdaX + jacobianY * lambdaY), -.18, .18);
        angles[index] = angle + delta;
      });
    }
    const closure = angles.reduce((sum, angle, index) => ({ x: sum.x + targets[index] * Math.cos(angle), y: sum.y + targets[index] * Math.sin(angle) }), { x: 0, y: 0 });
    const maximumTurn = Math.max(...angles.map((angle, index) => Math.abs(Math.atan2(Math.sin(angle - baseDirections[index].angle), Math.cos(angle - baseDirections[index].angle)))));
    return Math.hypot(closure.x, closure.y) < .5 && maximumTurn <= 3 * Math.PI / 180 ? angles : null;
  }

  function rebuildRoomFromMeasurements(room) {
    const count = room.walls.length;
    if (count < 3) throw new Error('В помещении должно быть не менее трёх стен.');
    const anchor = { ...room.points[0] };
    const directions = room.walls.map((wall, index) => {
      const segment = roomSegments(room)[index], angle = wall.sketchAngle ?? wall.angle ?? Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x);
      return { x: Math.cos(angle), y: Math.sin(angle), angle };
    });
    const targets = room.walls.map((wall, index) => Math.max(1, Number(wall.length) || distance(room.points[index], room.points[(index + 1) % count])));
    const solvedAngles = solveClosedAngles(room, targets, directions), solvedDirections = solvedAngles ? solvedAngles.map((angle) => ({ x: Math.cos(angle), y: Math.sin(angle), angle })) : directions;
    let solvedLengths = targets;
    if (!solvedAngles) {
      const inverseWeights = room.walls.map((wall) => wall.measurementLocked ? 1e-7 : 1);
      let residualX = 0, residualY = 0, matrixXX = 0, matrixXY = 0, matrixYY = 0;
      directions.forEach((direction, index) => {
        const inverseWeight = inverseWeights[index]; residualX += targets[index] * direction.x; residualY += targets[index] * direction.y;
        matrixXX += inverseWeight * direction.x * direction.x; matrixXY += inverseWeight * direction.x * direction.y; matrixYY += inverseWeight * direction.y * direction.y;
      });
      const determinant = matrixXX * matrixYY - matrixXY * matrixXY;
      if (Math.abs(determinant) < 1e-10) throw new Error('Нельзя замкнуть контур с указанными направлениями стен.');
      const lambdaX = (matrixYY * residualX - matrixXY * residualY) / determinant, lambdaY = (matrixXX * residualY - matrixXY * residualX) / determinant;
      solvedLengths = targets.map((target, index) => target - inverseWeights[index] * (directions[index].x * lambdaX + directions[index].y * lambdaY));
    }
    if (solvedLengths.some((length) => !Number.isFinite(length) || length < 1)) throw new Error('Эти размеры не позволяют сохранить замкнутый контур. Проверьте соседние стены.');
    const points = [anchor];
    for (let index = 0; index < count - 1; index += 1) points.push({ x: points[index].x + solvedDirections[index].x * solvedLengths[index], y: points[index].y + solvedDirections[index].y * solvedLengths[index] });
    room.points = points;
    room.walls.forEach((wall, index) => { wall.angle = solvedDirections[index].angle; wall.actualLength = solvedLengths[index]; if (!wall.measurementLocked) wall.length = solvedLengths[index]; });
    reconcileWallNodes(room);
  }

  function resizeWall(room, index, newLength) {
    const wall = room.walls[index]; wall.length = Math.max(1, newLength); wall.measurementLocked = true; rebuildRoomFromMeasurements(room);
  }

  function rotateWall(room, index, angle) {
    const wall = room.walls[index]; wall.sketchAngle = angle; wall.angle = angle; wall.angleLocked = true; rebuildRoomFromMeasurements(room);
  }

  function renderRoomTabs(containerId) {
    const tabs = $(containerId); tabs.replaceChildren();
    state.rooms.forEach((room, index) => {
      const button = document.createElement('button'); button.type = 'button'; button.className = 'room-tab'; button.dataset.roomId = room.id;
      button.setAttribute('aria-pressed', String(room.id === state.activeRoomId)); button.textContent = `${index + 1}. ${room.name}`; tabs.append(button);
    });
  }

  function syncAllRoomTabs() { ['sketch-room-tabs', 'measure-room-tabs', 'pattern-room-tabs'].forEach(renderRoomTabs); }

  function renderDimensionControls() {
    const room = activeRoom(), list = $('dimension-wall-list'); list.replaceChildren();
    if (!room.closed) { $('dimension-status').textContent = lastValidationError || 'Сначала замкните контур этого помещения.'; $('dimension-status').classList.toggle('is-error', Boolean(lastValidationError)); renderPlanAudit(buildPlanAudit()); return; }
    room.walls.forEach((wall, index) => {
      const row = document.createElement('div'); row.className = `dimension-wall${index === state.selectedWall ? ' is-selected' : ''}`;
      const angleDegrees = ((wall.angle * 180 / Math.PI) % 360 + 360) % 360;
      const reference = wallReference(room, index), sharedLength = Math.max(1, reference.end - reference.start), sharedWall = reference.wall;
      const maxDoorWidth = Math.max(1, sharedLength - 1), doorWidth = clamp(sharedWall?.doorWidth || Math.min(900, maxDoorWidth), 1, maxDoorWidth), maxDoorOffset = Math.max(0, sharedLength - doorWidth), storedDoorOffset = clamp(sharedWall?.doorOffset ?? maxDoorOffset / 2, 0, maxDoorOffset), doorOffset = reference.interior && !reference.ownsSharedWall ? maxDoorOffset - storedDoorOffset : storedDoorOffset;
      const doorHinge = displayDoorValue(reference, sharedWall?.doorHinge || 'start', 'hinge'), doorSwing = displayDoorValue(reference, sharedWall?.doorSwing || 'inside'), jointMode = displayDoorValue(reference, storedDoorMode(sharedWall)), jointOffsetCm = (reference.interior && !reference.ownsSharedWall ? -1 : 1) * (Number(sharedWall?.doorJointOffset) || 0) / 10;
      if (sharedWall) { sharedWall.doorWidth = doorWidth; sharedWall.doorOffset = storedDoorOffset; sharedWall.doorHinge ||= 'start'; sharedWall.doorSwing ||= 'inside'; sharedWall.doorJointMode ||= 'center'; sharedWall.doorJointOffset = Number(sharedWall.doorJointOffset) || 0; }
      row.innerHTML = `<button type="button" data-select-wall="${index}" aria-label="Выбрать стену ${index + 1}">${index + 1}</button><label>Длина, мм<input data-wall-index="${index}" data-wall-field="length" data-geometry-field="true" type="number" min="1" step="1" value="${Math.round(wall.length)}"></label><label>Угол, °<input data-wall-index="${index}" data-wall-field="angle" data-geometry-field="true" type="number" min="-360" max="360" step="1" value="${Math.round(angleDegrees)}"></label>${reference.interior ? `<span class="wall-kind">Межкомнатная</span>` : `<span class="wall-kind is-exterior">Наружная · толщина условная</span>`}`;
      if (index === state.selectedWall && sharedWall) {
        const settings = document.createElement('div'); settings.className = 'interior-wall-settings';
        settings.innerHTML = `${reference.interior ? `<label>Толщина, мм<input data-wall-index="${index}" data-wall-field="thickness" type="number" min="40" max="600" step="1" value="${Math.round(sharedWall.thickness || defaultInteriorWallThickness)}"></label>` : ''}<label class="door-switch"><input data-wall-index="${index}" data-wall-field="doorEnabled" type="checkbox"${sharedWall.doorEnabled ? ' checked' : ''}><span>Дверной проём</span></label><label data-door-options${sharedWall.doorEnabled ? '' : ' hidden'}>От начала стены, мм<input data-wall-index="${index}" data-wall-field="doorOffset" type="number" inputmode="numeric" min="0" max="${Math.round(maxDoorOffset)}" step="1" value="${Math.round(doorOffset)}"></label><label data-door-options${sharedWall.doorEnabled ? '' : ' hidden'}>Ширина проёма, мм<input data-wall-index="${index}" data-wall-field="doorWidth" type="number" inputmode="numeric" min="1" max="${Math.round(maxDoorWidth)}" step="1" value="${Math.round(doorWidth)}"></label><label data-door-options${sharedWall.doorEnabled ? '' : ' hidden'}>Петли<select data-wall-index="${index}" data-wall-field="doorHinge"><option value="start"${doorHinge === 'start' ? ' selected' : ''}>В начале проёма</option><option value="end"${doorHinge === 'end' ? ' selected' : ''}>В конце проёма</option></select></label><label data-door-options${sharedWall.doorEnabled ? '' : ' hidden'}>Открывание<select data-wall-index="${index}" data-wall-field="doorSwing"><option value="inside"${doorSwing === 'inside' ? ' selected' : ''}>Внутрь помещения</option><option value="outside"${doorSwing === 'outside' ? ' selected' : ''}>Наружу</option></select></label><label data-door-options${sharedWall.doorEnabled ? '' : ' hidden'}>Линия стыка<select data-wall-index="${index}" data-wall-field="doorJointMode"><option value="center"${jointMode === 'center' ? ' selected' : ''}>По центру стены</option><option value="inside"${jointMode === 'inside' ? ' selected' : ''}>2,5 см внутрь</option><option value="outside"${jointMode === 'outside' ? ' selected' : ''}>2,5 см наружу</option><option value="custom"${jointMode === 'custom' ? ' selected' : ''}>Своё значение</option></select></label><label data-door-options data-door-custom${sharedWall.doorEnabled && jointMode === 'custom' ? '' : ' hidden'}>Смещение стыка, см<input data-wall-index="${index}" data-wall-field="doorJointOffset" type="number" inputmode="decimal" min="-100" max="100" step="0.1" value="${Number(jointOffsetCm.toFixed(1))}"><small>Плюс — внутрь, минус — наружу</small></label>`;
        row.append(settings);
      }
      if (index === state.selectedWall && sharedWall) {
        if (!Array.isArray(sharedWall.niches)) sharedWall.niches = [];
        const nicheSettings = document.createElement('div'); nicheSettings.className = 'wall-niche-settings';
        const nicheHeader = document.createElement('div'); nicheHeader.className = 'wall-niche-head';
        nicheHeader.innerHTML = `<strong>Дополнительные стены</strong><button type="button" data-add-niche="${index}">+ Добавить стену</button>`;
        nicheSettings.append(nicheHeader);
        sharedWall.niches.forEach((niche, nicheIndex) => {
          if (niche.roomId !== room.id) return;
          const wallLength = Math.max(1, distance(room.points[index], room.points[(index + 1) % room.points.length]));
          const length = clamp(niche.length || niche.depth || 600, 100, 5000), thickness = clamp(niche.thickness || defaultInteriorWallThickness, 40, 600), offset = clamp(niche.offset || 0, 0, wallLength);
          niche.length = length; niche.thickness = thickness; niche.offset = offset;
          const nicheRow = document.createElement('div'); nicheRow.className = 'wall-niche-row';
          nicheRow.innerHTML = `<label>От начала стены, мм<input data-wall-index="${index}" data-niche-index="${nicheIndex}" data-niche-field="offset" type="number" min="0" max="${Math.round(wallLength)}" step="1" value="${Math.round(offset)}"></label><label>Длина стены, мм<input data-wall-index="${index}" data-niche-index="${nicheIndex}" data-niche-field="length" type="number" min="100" max="5000" step="1" value="${Math.round(length)}"></label><label>Ширина стены, мм<input data-wall-index="${index}" data-niche-index="${nicheIndex}" data-niche-field="thickness" type="number" min="40" max="600" step="1" value="${Math.round(thickness)}"></label><button type="button" data-remove-niche="${nicheIndex}" data-wall-index="${index}" aria-label="Удалить дополнительную стену">Удалить</button>`;
          nicheSettings.append(nicheRow);
        });
        row.append(nicheSettings);
      }
      list.append(row);
    });
    updateDimensionStatus(room); renderPlanAudit(buildPlanAudit());
  }

  function updateDimensionStatus(room) {
    if (lastValidationError) { $('dimension-status').textContent = lastValidationError; $('dimension-status').classList.add('is-error'); return; }
    $('dimension-status').classList.remove('is-error');
    const errors = room.walls.map((wall, index) => Math.abs(distance(room.points[index], room.points[(index + 1) % room.points.length]) - wall.length));
    const angleErrors = room.walls.map((wall, index) => {
      const next = room.points[(index + 1) % room.points.length], point = room.points[index];
      const actual = Math.atan2(next.y - point.y, next.x - point.x);
      return Math.abs(Math.atan2(Math.sin(actual - wall.angle), Math.cos(actual - wall.angle)) * 180 / Math.PI);
    });
    const maxError = Math.max(0, ...errors), maxAngleError = Math.max(0, ...angleErrors);
    $('dimension-status').textContent = maxError < 2 && maxAngleError < 1
      ? 'Контур замкнут. Форма эскиза и направления стен сохранены.'
      : `Форма эскиза сохранена. В замкнутом контуре есть расхождение замеров до ${Math.round(maxError)} мм / ${Math.round(maxAngleError)}°.`;
  }

  function syncPatternControls() {
    const room = activeRoom();
    document.querySelectorAll('[data-layout-mode]').forEach((button) => { const selected = (button.dataset.layoutMode === 'continuous') === state.continuousLayout; button.classList.toggle('is-selected', selected); button.setAttribute('aria-pressed', String(selected)); });
    $('layout-mode-hint').textContent = state.continuousLayout ? 'Связанные помещения объединены, отдельные настраиваются независимо.' : 'Каждое помещение настраивается независимо.';
    $('apply-pattern-all').disabled = state.continuousLayout; $('apply-pattern-all').textContent = state.continuousLayout ? 'Связанные объединены' : 'Применить ко всем';
    document.querySelectorAll('[data-pattern]').forEach((button) => { const selected = button.dataset.pattern === room.pattern; button.classList.toggle('is-selected', selected); button.setAttribute('aria-pressed', String(selected)); });
    const chevronMode = room.chevronAngleMode || ([45, 60].includes(room.chevronAngle) ? String(room.chevronAngle) : 'custom'), isModule = room.pattern === 'module';
    room.chevronAngleMode = chevronMode; room.moduleSize ||= 600; room.packArea = clamp(Number(room.packArea) || 1.8, .1, 20); $('board-length').value = room.boardLength; $('board-width').value = room.boardWidth; $('module-size').value = room.moduleSize; $('pack-area').value = room.packArea.toFixed(2); $('board-length-field').hidden = isModule; $('board-width-field').hidden = isModule; $('module-size-field').hidden = !isModule; $('french-angle').value = room.chevronAngle; $('french-angle-field').hidden = room.pattern !== 'french'; $('french-custom-angle-field').hidden = chevronMode !== 'custom';
    document.querySelectorAll('[data-french-angle]').forEach((button) => { const selected = button.dataset.frenchAngle === chevronMode; button.classList.toggle('is-selected', selected); button.setAttribute('aria-pressed', String(selected)); });
    document.querySelectorAll('[data-pattern-angle]').forEach((button) => { const selected = Number(button.dataset.patternAngle) === room.angle; button.classList.toggle('is-selected', selected); button.setAttribute('aria-pressed', String(selected)); });
    $('pattern-angle').value = room.angle; $('angle-output').textContent = `${room.angle}°`; $('board-size-label').textContent = isModule ? 'Размер квадратного модуля' : 'Размер плашки для выбранной комнаты'; $('board-size-preview').textContent = isModule ? `${room.moduleSize} × ${room.moduleSize} мм` : `${room.boardLength} × ${room.boardWidth} мм`;
    const hasStart = Number.isFinite(room.startX) && Number.isFinite(room.startY), directionDegrees = layoutDirectionDegrees(room, layoutRooms().filter((item) => item.closed)); $('set-layout-start').classList.toggle('is-active', layoutStartMode); $('set-layout-start').setAttribute('aria-pressed', String(layoutStartMode)); $('set-layout-start').textContent = layoutStartMode ? 'Нажмите на план' : 'Указать на плане'; $('clear-layout-start').disabled = !hasStart; $('layout-start-status').textContent = hasStart ? `Начало: ${Math.round(room.startX)} × ${Math.round(room.startY)} мм · направление ${Math.round(directionDegrees)}°` : 'Точка начала не указана'; renderOptimizationOptions();
  }

  function syncMobileWizard() {
    const step = clamp(Number(state.currentStep) || 1, 1, 4), prev = $('mobile-wizard-prev'), next = $('mobile-wizard-next'), focus = $('mobile-wizard-focus');
    if (!prev || !next || !focus) return;
    prev.textContent = '← Отменить'; prev.setAttribute('aria-label', 'Отменить последнее действие'); prev.disabled = history.length === 0;
    next.textContent = 'Повторить →'; next.setAttribute('aria-label', 'Повторить отменённое действие'); next.disabled = redoHistory.length === 0;
    $('mobile-wizard-progress').textContent = `Шаг ${step} из 4`; $('mobile-wizard-focus-label').textContent = mobileWizardTarget === 'plan' ? 'Настройки' : 'К плану';
    focus.setAttribute('aria-label', mobileWizardTarget === 'plan' ? 'Перейти к настройкам текущего шага' : 'Вернуться к плану');
  }

  function scrollMobileWizard(target) {
    if (!window.matchMedia('(max-width: 850px)').matches) return;
    mobileWizardTarget = target;
    const element = target === 'controls' ? document.querySelector(`[data-step-panel="${state.currentStep}"]`) : document.querySelector('.planner-stage');
    element?.scrollIntoView({ behavior: window.matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth', block: 'start' }); syncMobileWizard();
  }

  function goToStep(step) {
    if (step > 1 && !state.rooms.some((room) => room.closed)) { $('drawing-hint').textContent = 'Сначала нарисуйте и замкните хотя бы одну комнату'; return; }
    if (step >= 3) {
      const audit = runPlanAudit();
      if (audit.errors.length) { showValidationError(audit.errors[0].message); focusAuditIssue(audit.errors[0]); scrollMobileWizard('controls'); return; }
    }
    const geometryErrors = step > 1 ? validatePlanGeometry() : [];
    if (geometryErrors.length) { showValidationError(geometryErrors[0]); renderDimensionControls(); render(); return; }
    lastValidationError = ''; $('dimension-status').classList.remove('is-error');
    if (step !== 1) { partitionMode = false; partitionDraft = null; }
    if (step !== 3) layoutStartMode = false;
    state.currentStep = step;
    document.querySelectorAll('[data-step-panel]').forEach((panel) => { panel.hidden = Number(panel.dataset.stepPanel) !== step; });
    document.querySelectorAll('.stepper [data-step], .canvas-stepper [data-step]').forEach((button) => { if (Number(button.dataset.step) === step) button.setAttribute('aria-current', 'step'); else button.removeAttribute('aria-current'); });
    document.querySelector('.planner-stage').dataset.currentStep = step;
    const stageNames = { 1: 'Рисуем', 2: 'Размеры', 3: 'Паркет', 4: 'Готовый лист' };
    const titles = { 1: 'Схематический план', 2: 'План по реальным размерам', 3: 'План раскладки паркета', 4: 'План раскладки напольного покрытия' };
    const hints = { 1: 'Ставьте точки или нажмите на готовую стену / угол', 2: 'Перетащите угол или нажмите на стену для точного значения', 3: state.continuousLayout ? 'Двигайте полотно активной группы помещений' : 'Двигайте рисунок внутри активной комнаты', 4: 'Размеры указаны в миллиметрах' };
    $('stage-name').textContent = stageNames[step]; $('sheet-title').textContent = titles[step]; $('drawing-hint').textContent = hints[step];
    renderDimensionControls(); syncPatternControls(); render(); syncMobileWizard();
  }

  function viewBounds() {
    if (state.currentStep === 1) return { minX: 0, minY: 0, maxX: 10000, maxY: 7000 };
    const points = state.rooms.flatMap((room) => room.points);
    if (!points.length) return { minX: 0, minY: 0, maxX: 10000, maxY: 7000 };
    const xs = points.map((point) => point.x), ys = points.map((point) => point.y);
    let minX = Math.min(...xs), maxX = Math.max(...xs), minY = Math.min(...ys), maxY = Math.max(...ys);
    if (maxX - minX < 4000) maxX = minX + 4000; if (maxY - minY < 3000) maxY = minY + 3000;
    const ordinaryPad = Math.max(maxX - minX, maxY - minY) * .13, pad = state.cutControlEnabled && state.currentStep >= 3 ? Math.max(ordinaryPad, 1800) : ordinaryPad;
    return { minX: minX - pad, minY: minY - pad, maxX: maxX + pad, maxY: maxY + pad };
  }

  function displayedBounds(base = viewBounds(), scale = zoomScale, center = zoomCenter) {
    if (!center) return base;
    const width = (base.maxX - base.minX) / scale, height = (base.maxY - base.minY) / scale;
    return { minX: center.x - width / 2, minY: center.y - height / 2, maxX: center.x + width / 2, maxY: center.y + height / 2 };
  }

  function renderViewport() {
    const bounds = printLayout?.bounds || displayedBounds(), width = bounds.maxX - bounds.minX, height = bounds.maxY - bounds.minY;
    svg.setAttribute('viewBox', `${bounds.minX} ${bounds.minY} ${width} ${height}`); setAttrs($('grid-background'), { x: bounds.minX, y: bounds.minY, width, height });
    $('zoom-level').textContent = printLayout ? `1:${printLayout.scale}` : `${Math.round(zoomScale * 100)}%`;
    $('zoom-out').disabled = zoomTargetScale <= 1; $('zoom-in').disabled = zoomTargetScale >= 8;
  }

  function animateZoom() {
    zoomAnimationFrame = null;
    const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    const ease = reducedMotion ? 1 : .16;
    zoomScale += (zoomTargetScale - zoomScale) * ease;
    if (zoomTargetCenter) {
      if (!zoomCenter) zoomCenter = { ...zoomTargetCenter };
      zoomCenter.x += (zoomTargetCenter.x - zoomCenter.x) * ease;
      zoomCenter.y += (zoomTargetCenter.y - zoomCenter.y) * ease;
    }
    const centerGap = zoomTargetCenter && zoomCenter ? distance(zoomCenter, zoomTargetCenter) : 0;
    if (Math.abs(zoomTargetScale - zoomScale) < .002 && centerGap < .5) {
      zoomScale = zoomTargetScale; zoomCenter = zoomTargetCenter ? { ...zoomTargetCenter } : null;
      renderViewport(); return;
    }
    renderViewport(); zoomAnimationFrame = requestAnimationFrame(animateZoom);
  }

  function setZoomTarget(nextScale, anchor = null) {
    const base = viewBounds(), current = displayedBounds(base, zoomTargetScale, zoomTargetCenter), clamped = clamp(nextScale, 1, 8);
    if (clamped === 1) { zoomTargetScale = 1; zoomTargetCenter = null; if (!zoomAnimationFrame) zoomAnimationFrame = requestAnimationFrame(animateZoom); return; }
    const point = anchor || { x: (current.minX + current.maxX) / 2, y: (current.minY + current.maxY) / 2 };
    const ratioX = (point.x - current.minX) / (current.maxX - current.minX), ratioY = (point.y - current.minY) / (current.maxY - current.minY);
    const width = (base.maxX - base.minX) / clamped, height = (base.maxY - base.minY) / clamped;
    zoomTargetScale = clamped;
    zoomTargetCenter = { x: point.x + (.5 - ratioX) * width, y: point.y + (.5 - ratioY) * height };
    if (!zoomAnimationFrame) zoomAnimationFrame = requestAnimationFrame(animateZoom);
  }

  function planContentBounds() {
    const points = state.rooms.filter((room) => room.closed).flatMap((room) => room.points);
    if (!points.length) return { minX: 0, minY: 0, maxX: 4000, maxY: 3000 };
    const minX = Math.min(...points.map((point) => point.x)), maxX = Math.max(...points.map((point) => point.x)), minY = Math.min(...points.map((point) => point.y)), maxY = Math.max(...points.map((point) => point.y)), span = Math.max(maxX - minX, maxY - minY), ordinaryPad = Math.max(250, span * .055), pad = state.cutControlEnabled ? Math.max(ordinaryPad, 1800) : ordinaryPad;
    return { minX: minX - pad, minY: minY - pad, maxX: maxX + pad, maxY: maxY + pad };
  }

  function automaticPrintLayout() {
    const content = planContentBounds(), appendix = document.querySelector('.planner-stage').classList.contains('has-print-appendix'), availableWidthMm = appendix ? 272 : 218, availableHeightMm = 132, required = Math.max((content.maxX - content.minX) / availableWidthMm, (content.maxY - content.minY) / availableHeightMm), standards = [10, 20, 25, 30, 40, 50, 75, 100, 125, 150, 200, 250, 300, 400, 500];
    const scale = standards.find((value) => value >= required) || Math.ceil(required / 100) * 100, width = availableWidthMm * scale, height = availableHeightMm * scale, centerX = (content.minX + content.maxX) / 2, centerY = (content.minY + content.maxY) / 2;
    return { scale, appendix, bounds: { minX: centerX - width / 2, minY: centerY - height / 2, maxX: centerX + width / 2, maxY: centerY + height / 2 } };
  }

  function preparePrintLayout() {
    if (printViewportBackup) return;
    printViewportBackup = { step: state.currentStep, zoomScale, zoomCenter: zoomCenter ? { ...zoomCenter } : null, zoomTargetScale, zoomTargetCenter: zoomTargetCenter ? { ...zoomTargetCenter } : null };
    if (state.currentStep !== 4) goToStep(4); else render();
    printLayout = automaticPrintLayout(); $('print-scale-label').textContent = `1:${printLayout.scale} · вписан в лист`; document.body.classList.add('is-printing'); renderViewport();
  }

  function restoreScreenLayout() {
    if (!printViewportBackup) return;
    const backup = printViewportBackup; printViewportBackup = null; printLayout = null; document.body.classList.remove('is-printing'); $('print-scale-label').textContent = 'Автоматический';
    zoomScale = backup.zoomScale; zoomCenter = backup.zoomCenter; zoomTargetScale = backup.zoomTargetScale; zoomTargetCenter = backup.zoomTargetCenter;
    if (state.currentStep !== backup.step) goToStep(backup.step); else renderViewport();
  }

  function fitPlan() { zoomScale = 1; zoomCenter = null; zoomTargetScale = 1; zoomTargetCenter = null; if (zoomAnimationFrame) cancelAnimationFrame(zoomAnimationFrame); zoomAnimationFrame = null; render(); }

  function addDeckPattern(pattern, room, mode) {
    const length = room.boardLength;
    const width = room.boardWidth;
    const shifts = mode === 'half'
      ? [0, .5]
      : mode === 'third'
        ? [0, 1 / 3, 2 / 3]
        : mode === 'random'
          ? [0, .38, .8, .18, .64, .3]
          : [0, .25, .5, .75];
    setAttrs(pattern, { width: length, height: width * shifts.length, x: room.offsetX, y: room.offsetY, patternTransform: `rotate(${room.angle})` });
    shifts.forEach((shiftRatio, row) => {
      const shift = shiftRatio * length;
      for (let col = -2; col <= 1; col += 1) pattern.append(svgNode('rect', { x: col * length + shift, y: row * width, width: length, height: width }));
    });
  }

  function addEnglishPattern(pattern, room) {
    const run = room.boardLength / Math.SQRT2, halfWidth = room.boardWidth / Math.SQRT2, tileHeight = halfWidth * 6;
    setAttrs(pattern, { width: run * 2, height: tileHeight, x: room.offsetX, y: room.offsetY, patternTransform: `rotate(${room.angle})` });
    for (let y = -run - tileHeight; y <= run + tileHeight * 2; y += halfWidth * 2) {
      const leftBoard = `${run} ${y + run} ${run * 2} ${y} ${run * 2 + halfWidth} ${y + halfWidth} ${run + halfWidth} ${y + run + halfWidth}`;
      const rightY = y + halfWidth * 3;
      const rightBoard = `${run + halfWidth} ${rightY + run} ${halfWidth} ${rightY} 0 ${rightY + halfWidth} ${run} ${rightY + run + halfWidth}`;
      pattern.append(svgNode('polygon', { points: leftBoard }), svgNode('polygon', { points: rightBoard }));
    }
  }

  function addFrenchPattern(pattern, room) {
    const degrees = clamp(room.chevronAngle || 45, 30, 60), radians = degrees * Math.PI / 180;
    const run = room.boardLength * Math.cos(radians), rise = room.boardLength * Math.sin(radians);
    const course = Math.max(40, room.boardWidth / Math.cos(radians)), tileHeight = course * 8;
    setAttrs(pattern, { width: run * 2, height: tileHeight, x: room.offsetX, y: room.offsetY, patternTransform: `rotate(${room.angle})` });
    for (let y = -rise; y <= tileHeight + rise; y += course) pattern.append(svgNode('path', { d: `M0 ${y + rise}L${run} ${y}L${run * 2} ${y + rise}` }));
    pattern.append(
      svgNode('line', { x1: 0, y1: 0, x2: 0, y2: tileHeight }),
      svgNode('line', { x1: run, y1: 0, x2: run, y2: tileHeight })
    );
  }

  function addModulePattern(pattern, room) {
    const size = clamp(room.moduleSize || 600, 200, 1500), inset = size * .18;
    setAttrs(pattern, { width: size, height: size, x: room.offsetX, y: room.offsetY, patternTransform: `rotate(${room.angle})` });
    pattern.append(
      svgNode('rect', { x: 0, y: 0, width: size, height: size }),
      svgNode('rect', { x: inset, y: inset, width: size - inset * 2, height: size - inset * 2 }),
      svgNode('line', { x1: 0, y1: 0, x2: inset, y2: inset }),
      svgNode('line', { x1: size, y1: 0, x2: size - inset, y2: inset }),
      svgNode('line', { x1: size, y1: size, x2: size - inset, y2: size - inset }),
      svgNode('line', { x1: 0, y1: size, x2: inset, y2: size - inset })
    );
  }

  function patternWorldPoint(point, room) {
    const radians = (Number(room.angle) || 0) * Math.PI / 180, cosine = Math.cos(radians), sine = Math.sin(radians);
    return { x: point.x * cosine - point.y * sine, y: point.x * sine + point.y * cosine };
  }

  function floorLocalBounds(rooms, source) {
    const points = rooms.flatMap((room) => room.points).map((point) => patternLocalPoint(point, source));
    return {
      minX: Math.min(...points.map((point) => point.x)), maxX: Math.max(...points.map((point) => point.x)),
      minY: Math.min(...points.map((point) => point.y)), maxY: Math.max(...points.map((point) => point.y)),
    };
  }

  function floorBoard(source, localPoints, localAxes, kind = 'plank') {
    return {
      kind,
      points: localPoints.map((point) => patternWorldPoint(point, source)),
      axes: localAxes.map((axis) => ({ start: patternWorldPoint(axis.start, source), end: patternWorldPoint(axis.end, source), nominalLength: axis.nominalLength })),
    };
  }

  function generateDeckBoards(source, bounds, mode) {
    const boards = [], length = Math.max(50, Number(source.boardLength) || 600), width = Math.max(20, Number(source.boardWidth) || 90), shifts = deckShiftRatios(mode);
    const firstRow = Math.floor((bounds.minY - source.offsetY) / width) - 1, lastRow = Math.ceil((bounds.maxY - source.offsetY) / width) + 1;
    for (let row = firstRow; row <= lastRow; row += 1) {
      const y = source.offsetY + row * width, shift = shifts[positiveModulo(row, shifts.length)] * length;
      const firstCol = Math.floor((bounds.minX - source.offsetX - shift) / length) - 1, lastCol = Math.ceil((bounds.maxX - source.offsetX - shift) / length) + 1;
      for (let col = firstCol; col <= lastCol; col += 1) {
        const x = source.offsetX + shift + col * length, points = [{ x, y }, { x: x + length, y }, { x: x + length, y: y + width }, { x, y: y + width }];
        boards.push(floorBoard(source, points, [{ start: { x, y: y + width / 2 }, end: { x: x + length, y: y + width / 2 }, nominalLength: length }]));
      }
    }
    return boards;
  }

  function generateEnglishBoards(source, bounds) {
    const boards = [], length = Math.max(50, Number(source.boardLength) || 600), width = Math.max(20, Number(source.boardWidth) || 90), run = length / Math.SQRT2, halfWidth = width / Math.SQRT2, tileWidth = run * 2, stepY = halfWidth * 2;
    const firstCol = Math.floor((bounds.minX - source.offsetX) / tileWidth) - 2, lastCol = Math.ceil((bounds.maxX - source.offsetX) / tileWidth) + 2;
    const firstRow = Math.floor((bounds.minY - source.offsetY - run) / stepY) - 2, lastRow = Math.ceil((bounds.maxY - source.offsetY + run) / stepY) + 2;
    for (let col = firstCol; col <= lastCol; col += 1) for (let row = firstRow; row <= lastRow; row += 1) {
      const ox = source.offsetX + col * tileWidth, y = source.offsetY + row * stepY;
      const left = [{ x: ox + run, y: y + run }, { x: ox + run * 2, y }, { x: ox + run * 2 + halfWidth, y: y + halfWidth }, { x: ox + run + halfWidth, y: y + run + halfWidth }];
      const rightY = y + halfWidth * 3, right = [{ x: ox + run + halfWidth, y: rightY + run }, { x: ox + halfWidth, y: rightY }, { x: ox, y: rightY + halfWidth }, { x: ox + run, y: rightY + run + halfWidth }];
      const axis = (points) => ({ start: { x: (points[0].x + points[3].x) / 2, y: (points[0].y + points[3].y) / 2 }, end: { x: (points[1].x + points[2].x) / 2, y: (points[1].y + points[2].y) / 2 }, nominalLength: length });
      boards.push(floorBoard(source, left, [axis(left)]), floorBoard(source, right, [axis(right)]));
    }
    return boards;
  }

  function generateFrenchBoards(source, bounds) {
    const boards = [], length = Math.max(50, Number(source.boardLength) || 600), width = Math.max(20, Number(source.boardWidth) || 90), degrees = clamp(source.chevronAngle || 45, 30, 60), radians = degrees * Math.PI / 180;
    const run = length * Math.cos(radians), rise = length * Math.sin(radians), course = Math.max(20, width / Math.cos(radians)), tileWidth = run * 2;
    const firstCol = Math.floor((bounds.minX - source.offsetX) / tileWidth) - 2, lastCol = Math.ceil((bounds.maxX - source.offsetX) / tileWidth) + 2;
    const firstRow = Math.floor((bounds.minY - source.offsetY - rise) / course) - 2, lastRow = Math.ceil((bounds.maxY - source.offsetY + rise) / course) + 2;
    for (let col = firstCol; col <= lastCol; col += 1) for (let row = firstRow; row <= lastRow; row += 1) {
      const x = source.offsetX + col * tileWidth, y = source.offsetY + row * course;
      const left = [{ x, y: y + rise }, { x: x + run, y }, { x: x + run, y: y + course }, { x, y: y + rise + course }];
      const right = [{ x: x + run, y }, { x: x + run * 2, y: y + rise }, { x: x + run * 2, y: y + rise + course }, { x: x + run, y: y + course }];
      const axis = (points) => ({ start: { x: (points[0].x + points[3].x) / 2, y: (points[0].y + points[3].y) / 2 }, end: { x: (points[1].x + points[2].x) / 2, y: (points[1].y + points[2].y) / 2 }, nominalLength: length });
      boards.push(floorBoard(source, left, [axis(left)]), floorBoard(source, right, [axis(right)]));
    }
    return boards;
  }

  function generateModuleBoards(source, bounds) {
    const boards = [], size = clamp(source.moduleSize || 600, 200, 1500), firstCol = Math.floor((bounds.minX - source.offsetX) / size) - 1, lastCol = Math.ceil((bounds.maxX - source.offsetX) / size) + 1, firstRow = Math.floor((bounds.minY - source.offsetY) / size) - 1, lastRow = Math.ceil((bounds.maxY - source.offsetY) / size) + 1;
    for (let col = firstCol; col <= lastCol; col += 1) for (let row = firstRow; row <= lastRow; row += 1) {
      const x = source.offsetX + col * size, y = source.offsetY + row * size, points = [{ x, y }, { x: x + size, y }, { x: x + size, y: y + size }, { x, y: y + size }];
      boards.push(floorBoard(source, points, [
        { start: { x, y: y + size / 2 }, end: { x: x + size, y: y + size / 2 }, nominalLength: size },
        { start: { x: x + size / 2, y }, end: { x: x + size / 2, y: y + size }, nominalLength: size },
      ], 'module'));
    }
    return boards;
  }

  function generateFloorBoards(source, rooms) {
    const cacheKey = JSON.stringify({ roomIds: rooms.map((room) => room.id), points: rooms.map((room) => room.points.map((point) => [Math.round(point.x * 10) / 10, Math.round(point.y * 10) / 10])), pattern: source.pattern, boardLength: source.boardLength, boardWidth: source.boardWidth, moduleSize: source.moduleSize, chevronAngle: source.chevronAngle, angle: source.angle, offsetX: Math.round(source.offsetX * 10) / 10, offsetY: Math.round(source.offsetY * 10) / 10 });
    if (floorBoardCache.has(cacheKey)) return floorBoardCache.get(cacheKey);
    const bounds = floorLocalBounds(rooms, source);
    const boards = source.pattern === 'english' ? generateEnglishBoards(source, bounds) : source.pattern === 'french' ? generateFrenchBoards(source, bounds) : source.pattern === 'module' ? generateModuleBoards(source, bounds) : generateDeckBoards(source, bounds, source.pattern);
    const result = boards.slice(0, 16000); floorBoardCache.set(cacheKey, result);
    while (floorBoardCache.size > 6) floorBoardCache.delete(floorBoardCache.keys().next().value);
    return result;
  }

  function positiveModulo(value, divisor) { return ((value % divisor) + divisor) % divisor; }

  function patternLocalPoint(point, room) {
    const radians = -(Number(room.angle) || 0) * Math.PI / 180, cosine = Math.cos(radians), sine = Math.sin(radians);
    return { x: point.x * cosine - point.y * sine, y: point.x * sine + point.y * cosine };
  }

  function distanceToSeam(value, phase, period) {
    const remainder = positiveModulo(value - phase, Math.max(1, period));
    return Math.min(remainder, period - remainder);
  }

  function deckShiftRatios(pattern) {
    if (pattern === 'half') return [0, .5];
    if (pattern === 'third') return [0, 1 / 3, 2 / 3];
    if (pattern === 'random') return [0, .38, .8, .18, .64, .3];
    return [0, .25, .5, .75];
  }

  function cutLengthAtPoint(room, point, wallDirection) {
    const local = patternLocalPoint(point, room), localEnd = patternLocalPoint({ x: point.x + wallDirection.x, y: point.y + wallDirection.y }, room), direction = { x: localEnd.x - local.x, y: localEnd.y - local.y };
    const candidates = [];
    if (room.pattern === 'module') {
      const size = clamp(room.moduleSize || 600, 200, 1500);
      if (Math.abs(direction.x) < .94) candidates.push(distanceToSeam(local.x, room.offsetX, size));
      if (Math.abs(direction.y) < .94) candidates.push(distanceToSeam(local.y, room.offsetY, size));
    } else if (room.pattern === 'english' || room.pattern === 'french') {
      const degrees = room.pattern === 'english' ? 45 : clamp(room.chevronAngle || 45, 30, 60), radians = degrees * Math.PI / 180;
      [radians, Math.PI - radians].forEach((axisAngle) => {
        const axis = { x: Math.cos(axisAngle), y: Math.sin(axisAngle) }, parallel = Math.abs(direction.x * axis.x + direction.y * axis.y);
        if (parallel >= .94) return;
        const projected = local.x * axis.x + local.y * axis.y, phase = room.offsetX * axis.x + room.offsetY * axis.y;
        candidates.push(distanceToSeam(projected, phase, Math.max(1, room.boardLength || 600)));
      });
    } else {
      const length = Math.max(1, room.boardLength || 600), width = Math.max(1, room.boardWidth || 90);
      if (Math.abs(direction.x) < .94) {
        const shifts = deckShiftRatios(room.pattern), row = Math.floor((local.y - room.offsetY) / width), shift = shifts[positiveModulo(row, shifts.length)] * length;
        candidates.push(distanceToSeam(local.x, room.offsetX + shift, length));
      }
    }
    return candidates.filter((value) => Number.isFinite(value) && value > 3).sort((a, b) => a - b)[0] ?? null;
  }

  function lineIntersectionRatio(start, end, a, b) {
    const rx = end.x - start.x, ry = end.y - start.y, sx = b.x - a.x, sy = b.y - a.y, divisor = rx * sy - ry * sx;
    if (Math.abs(divisor) < 1e-8) return null;
    const qx = a.x - start.x, qy = a.y - start.y, t = (qx * sy - qy * sx) / divisor, u = (qx * ry - qy * rx) / divisor;
    return t > 1e-7 && t < 1 - 1e-7 && u >= -1e-7 && u <= 1 + 1e-7 ? t : null;
  }

  function clippedAxisFragments(axis, rooms) {
    const ratios = [0, 1];
    rooms.forEach((room) => roomSegments(room).forEach((segment) => {
      const ratio = lineIntersectionRatio(axis.start, axis.end, segment.a, segment.b);
      if (ratio != null) ratios.push(ratio);
    }));
    ratios.sort((a, b) => a - b);
    const unique = ratios.filter((ratio, index) => index === 0 || Math.abs(ratio - ratios[index - 1]) > 1e-6), fullLength = distance(axis.start, axis.end), fragments = [];
    for (let index = 0; index < unique.length - 1; index += 1) {
      const from = unique[index], to = unique[index + 1], middle = (from + to) / 2;
      const point = { x: axis.start.x + (axis.end.x - axis.start.x) * middle, y: axis.start.y + (axis.end.y - axis.start.y) * middle };
      if (!rooms.some((room) => pointInPolygon(point, room.points))) continue;
      fragments.push({ length: fullLength * (to - from), point, from, to, nominalLength: axis.nominalLength || fullLength });
    }
    return fragments;
  }

  function analyzeCutWarnings() {
    const limit = clamp(Number(state.minCutLength) || 150, 30, 500), warnings = [], groups = state.continuousLayout ? connectedLayoutGroups() : state.rooms.filter((room) => room.closed).map((room) => [room]);
    groups.forEach((rooms) => {
      const source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0]; if (!source) return;
      generateFloorBoards(source, rooms).forEach((board) => {
        let worst = null;
        board.axes.forEach((axis) => clippedAxisFragments(axis, rooms).forEach((fragment) => {
          const isCut = fragment.length < fragment.nominalLength - 1;
          if (isCut && fragment.length >= 1 && fragment.length < limit && (!worst || fragment.length < worst.length)) worst = fragment;
        }));
        if (worst) warnings.push({ room: rooms.find((room) => pointInPolygon(worst.point, room.points)) || source, board, ...worst });
      });
    });
    return warnings;
  }

  function layoutRepeat(source) {
    const length = Math.max(50, Number(source.boardLength) || 600), width = Math.max(20, Number(source.boardWidth) || 90);
    if (source.pattern === 'module') { const size = clamp(source.moduleSize || 600, 200, 1500); return { x: size, y: size }; }
    if (source.pattern === 'english') return { x: length * Math.SQRT2, y: width * Math.SQRT2 };
    if (source.pattern === 'french') { const radians = clamp(source.chevronAngle || 45, 30, 60) * Math.PI / 180; return { x: Math.max(width, length * Math.cos(radians) * 2), y: Math.max(width, width / Math.cos(radians)) }; }
    return { x: length, y: width * deckShiftRatios(source.pattern).length };
  }

  function groupCutStatistics(rooms, source) {
    const limit = clamp(Number(state.minCutLength) || 150, 30, 500); let small = 0, cuts = 0, minimum = Infinity, deficit = 0;
    generateFloorBoards(source, rooms).forEach((board) => board.axes.forEach((axis) => clippedAxisFragments(axis, rooms).forEach((fragment) => {
      if (fragment.length >= fragment.nominalLength - 1 || fragment.length < 1) return;
      cuts += 1; minimum = Math.min(minimum, fragment.length);
      if (fragment.length < limit) { small += 1; deficit += limit - fragment.length; }
    })));
    return { small, cuts, minimum: Number.isFinite(minimum) ? minimum : 0, deficit };
  }

  function visibleStartPoint(rooms, source, offsetX = source.offsetX, offsetY = source.offsetY) {
    const repeat = layoutRepeat(source), localPoints = rooms.flatMap((room) => room.points.map((point) => patternLocalPoint(point, source))), center = localPoints.reduce((sum, point) => ({ x: sum.x + point.x / localPoints.length, y: sum.y + point.y / localPoints.length }), { x: 0, y: 0 });
    const baseX = Math.round((center.x - offsetX) / repeat.x), baseY = Math.round((center.y - offsetY) / repeat.y);
    for (let radius = 0; radius <= 4; radius += 1) for (let dx = -radius; dx <= radius; dx += 1) for (let dy = -radius; dy <= radius; dy += 1) {
      const local = { x: offsetX + (baseX + dx) * repeat.x, y: offsetY + (baseY + dy) * repeat.y }, point = patternWorldPoint(local, source);
      if (rooms.some((room) => pointInPolygon(point, room.points))) return point;
    }
    return patternWorldPoint({ x: offsetX, y: offsetY }, source);
  }

  function renderOptimizationOptions() {
    const target = $('layout-optimization-options'); target.replaceChildren();
    layoutOptimizationOptions.forEach((option, index) => {
      const button = document.createElement('button'); button.type = 'button'; button.dataset.layoutOption = String(index);
      const title = document.createElement('strong'), details = document.createElement('span'), minimum = option.stats.minimum > 0 ? ` · минимум ${Math.round(option.stats.minimum)} мм` : ''; title.textContent = `Вариант ${index + 1}`; details.textContent = option.stats.small ? `${option.stats.small} малых${minimum}` : `Без малых подрезок${minimum}`;
      button.append(title, details); target.append(button);
    });
  }

  function invalidateLayoutOptimization() { layoutOptimizationOptions = []; renderOptimizationOptions(); }

  function optimizeCurrentLayout() {
    const rooms = layoutRooms().filter((room) => room.closed), source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0]; if (!source) return [];
    const repeat = layoutRepeat(source), original = rooms.map((room) => ({ room, offsetX: room.offsetX, offsetY: room.offsetY, startX: room.startX, startY: room.startY })), candidates = [];
    for (let xStep = 0; xStep < 4; xStep += 1) for (let yStep = 0; yStep < 3; yStep += 1) {
      const offsetX = original[0].offsetX + repeat.x * xStep / 4, offsetY = original[0].offsetY + repeat.y * yStep / 3;
      rooms.forEach((room) => { room.offsetX = offsetX; room.offsetY = offsetY; });
      const stats = groupCutStatistics(rooms, source); candidates.push({ offsetX, offsetY, stats, movement: Math.hypot(offsetX - original[0].offsetX, offsetY - original[0].offsetY) });
    }
    original.forEach((item) => { item.room.offsetX = item.offsetX; item.room.offsetY = item.offsetY; item.room.startX = item.startX; item.room.startY = item.startY; });
    candidates.sort((first, second) => first.stats.small - second.stats.small || first.stats.deficit - second.stats.deficit || second.stats.minimum - first.stats.minimum || first.stats.cuts - second.stats.cuts || first.movement - second.movement);
    layoutOptimizationOptions = candidates.slice(0, 3); renderOptimizationOptions(); return layoutOptimizationOptions;
  }

  function applyLayoutOption(index) {
    const option = layoutOptimizationOptions[index], rooms = layoutRooms().filter((room) => room.closed), source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0]; if (!option || !source) return;
    rememberState(); const point = visibleStartPoint(rooms, source, option.offsetX, option.offsetY);
    rooms.forEach((room) => { room.offsetX = option.offsetX; room.offsetY = option.offsetY; room.startX = point.x; room.startY = point.y; });
    layoutStartMode = false; $('drawing-hint').textContent = `Применён вариант ${index + 1}: ${option.stats.small ? `${option.stats.small} маленьких подрезок` : 'без маленьких подрезок'}`; syncPatternControls(); render();
  }

  function setLayoutStart(point, room) {
    state.activeRoomId = room.id; const rooms = layoutRooms().filter((item) => item.closed), local = patternLocalPoint(point, room); rememberState();
    rooms.forEach((item) => { item.offsetX = local.x; item.offsetY = local.y; item.startX = point.x; item.startY = point.y; });
    layoutStartMode = false; invalidateLayoutOptimization(); $('drawing-hint').textContent = `Начало укладки указано · направление ${Math.round(layoutDirectionDegrees(room, rooms))}°`; syncPatternControls(); render();
  }

  function layoutDirectionDegrees(source, rooms = [source]) {
    let degrees = Number(source.angle) || 0;
    if (source.pattern === 'english' || source.pattern === 'french') degrees -= 90;
    const start = { x: Number(source.startX), y: Number(source.startY) };
    if (Number.isFinite(start.x) && Number.isFinite(start.y) && rooms.length) {
      const radians = degrees * Math.PI / 180, probe = 180, forward = { x: start.x + Math.cos(radians) * probe, y: start.y + Math.sin(radians) * probe }, backward = { x: start.x - Math.cos(radians) * probe, y: start.y - Math.sin(radians) * probe };
      const forwardInside = rooms.some((room) => pointInPolygon(forward, room.points)), backwardInside = rooms.some((room) => pointInPolygon(backward, room.points));
      if (!forwardInside && backwardInside) degrees += 180;
    }
    return ((degrees % 360) + 360) % 360;
  }

  function renderLayoutStarts() {
    const layer = $('layout-start-layer'); layer.replaceChildren(); if (state.currentStep < 3) return;
    const groups = state.continuousLayout ? connectedLayoutGroups() : state.rooms.filter((room) => room.closed).map((room) => [room]);
    groups.forEach((rooms) => {
      const source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0]; if (!source || !Number.isFinite(source.startX) || !Number.isFinite(source.startY)) return;
      const directionDegrees = layoutDirectionDegrees(source, rooms), angle = directionDegrees * Math.PI / 180, direction = { x: Math.cos(angle), y: Math.sin(angle) }, normal = { x: -direction.y, y: direction.x }, start = { x: source.startX, y: source.startY }, arrowLength = 520, end = { x: start.x + direction.x * arrowLength, y: start.y + direction.y * arrowLength }, head = 115;
      const group = svgNode('g', { class: 'layout-start-marker', 'aria-label': `Начало укладки, направление ${Math.round(directionDegrees)} градусов` });
      group.append(svgNode('circle', { cx: start.x, cy: start.y, r: 38, class: 'layout-start-point' }), svgNode('line', { x1: start.x, y1: start.y, x2: end.x, y2: end.y, class: 'layout-start-arrow' }), svgNode('line', { x1: end.x, y1: end.y, x2: end.x - direction.x * head + normal.x * head * .55, y2: end.y - direction.y * head + normal.y * head * .55, class: 'layout-start-arrow' }), svgNode('line', { x1: end.x, y1: end.y, x2: end.x - direction.x * head - normal.x * head * .55, y2: end.y - direction.y * head - normal.y * head * .55, class: 'layout-start-arrow' }));
      const label = svgNode('text', { x: start.x + normal.x * 105, y: start.y + normal.y * 105, class: 'layout-start-label', 'text-anchor': 'middle' }); label.textContent = 'НАЧАЛО'; group.append(label); layer.append(group);
    });
  }

  function renderCutControl() {
    const layer = $('cut-control-layer'), summary = $('cut-control-summary'), button = $('cut-control-toggle'), input = $('cut-minimum'); layer.replaceChildren();
    state.cutControlEnabled = Boolean(state.cutControlEnabled); state.minCutLength = clamp(Number(state.minCutLength) || 150, 30, 500);
    button.setAttribute('aria-pressed', String(state.cutControlEnabled)); button.textContent = `Контроль подрезок · ${state.cutControlEnabled ? 'вкл' : 'выкл'}`; input.disabled = !state.cutControlEnabled; input.value = String(Math.round(state.minCutLength));
    summary.classList.remove('has-warning');
    if (!state.cutControlEnabled) { summary.textContent = 'Каждая плашка строится отдельно. Включите контроль, чтобы найти маленькие обрезанные фрагменты.'; return; }
    const warnings = analyzeCutWarnings();
    if (!warnings.length) { summary.textContent = `Подрезок меньше ${Math.round(state.minCutLength)} мм не найдено.`; return; }
    const minimum = Math.min(...warnings.map((warning) => warning.length)), rooms = [...new Set(warnings.map((warning) => warning.room.name))];
    summary.textContent = `${warnings.length} маленьких фрагментов · минимум ${Math.round(minimum)} мм · ${rooms.join(', ')}`; summary.classList.add('has-warning');
    if (state.currentStep < 3) return;
    const placedLabels = [], labelKeys = new Set(), closedRooms = state.rooms.filter((room) => room.closed); let renderedLabels = 0;
    warnings.slice().sort((a, b) => a.length - b.length).forEach((warning) => {
      if (renderedLabels >= 24) return;
      let closest = null;
      roomSegments(warning.room).forEach((segment) => {
        const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, squared = vx * vx + vy * vy || 1, ratio = clamp(((warning.point.x - segment.a.x) * vx + (warning.point.y - segment.a.y) * vy) / squared, 0, 1), projection = { x: segment.a.x + vx * ratio, y: segment.a.y + vy * ratio }, gap = distance(warning.point, projection);
        if (!closest || gap < closest.gap) closest = { segment, projection, gap, length: Math.sqrt(squared) };
      });
      if (!closest) return;
      const labelKey = `${warning.room.id}:${closest.segment.index}:${Math.round(warning.length)}`;
      if (labelKeys.has(labelKey)) return;
      labelKeys.add(labelKey); renderedLabels += 1;
      const direction = { x: (closest.segment.b.x - closest.segment.a.x) / closest.length, y: (closest.segment.b.y - closest.segment.a.y) / closest.length }, outwardSign = signedArea(warning.room.points) >= 0 ? -1 : 1, normal = { x: -direction.y * outwardSign, y: direction.x * outwardSign };
      let offset = 260, labelPoint = { x: closest.projection.x + normal.x * offset, y: closest.projection.y + normal.y * offset };
      for (let attempt = 0; attempt < 8 && closedRooms.some((room) => pointInPolygon(labelPoint, room.points)); attempt += 1) { offset += 220; labelPoint = { x: closest.projection.x + normal.x * offset, y: closest.projection.y + normal.y * offset }; }
      for (let attempt = 0; attempt < 8 && placedLabels.some((point) => distance(point, labelPoint) < 360); attempt += 1) { offset += 170; labelPoint = { x: closest.projection.x + normal.x * offset, y: closest.projection.y + normal.y * offset }; }
      placedLabels.push(labelPoint);
      const knee = { x: closest.projection.x + normal.x * Math.max(115, offset * .48), y: closest.projection.y + normal.y * Math.max(115, offset * .48) }, labelText = `${Math.round(warning.length)} мм`, labelWidth = Math.max(290, labelText.length * 58), labelHeight = 132;
      const group = svgNode('g', { class: 'cut-warning-marker', 'data-label-outside': 'true', 'aria-label': `${warning.room.name}: подрезка ${Math.round(warning.length)} мм` });
      group.append(
        svgNode('polyline', { points: `${warning.point.x},${warning.point.y} ${knee.x},${knee.y} ${labelPoint.x},${labelPoint.y}`, class: 'cut-warning-line' }),
        svgNode('circle', { cx: warning.point.x, cy: warning.point.y, r: 27, class: 'cut-warning-dot' }),
        svgNode('rect', { x: labelPoint.x - labelWidth / 2, y: labelPoint.y - labelHeight / 2, width: labelWidth, height: labelHeight, class: 'cut-warning-label-bg' })
      );
      const label = svgNode('text', { x: labelPoint.x, y: labelPoint.y + 31, class: 'cut-warning-label', 'text-anchor': 'middle' }); label.textContent = labelText; group.append(label); layer.append(group);
    });
  }

  function renderFloorPatterns() {
    const defs = $('dynamic-patterns'), layer = $('floor-layer'); defs.replaceChildren(); layer.replaceChildren();
    if (state.currentStep < 3) return;
    const closedRooms = state.rooms.filter((room) => room.closed);
    const groups = state.continuousLayout ? connectedLayoutGroups() : closedRooms.map((room) => [room]);
    groups.forEach((rooms, groupIndex) => {
      const source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0], clipId = `floor-clip-${groupIndex + 1}`, clip = svgNode('clipPath', { id: clipId, clipPathUnits: 'userSpaceOnUse' });
      rooms.forEach((room) => clip.append(svgNode('path', { d: polygonPath(room.points) })));
      defs.append(clip);
      const boardLayer = svgNode('g', { 'clip-path': `url(#${clipId})`, class: 'individual-floor-boards', 'data-layout-group': groupIndex + 1 });
      generateFloorBoards(source, rooms).forEach((board) => {
        const polygon = svgNode('polygon', { points: board.points.map((point) => `${point.x},${point.y}`).join(' '), fill: 'none', stroke: '#d73131', 'stroke-width': 1.15, 'vector-effect': 'non-scaling-stroke', class: 'floor-board' });
        boardLayer.append(polygon);
      });
      layer.append(boardLayer);
    });
  }

  function renderWalls() {
    const wallsLayer = $('wall-layer'), doorLayer = $('door-layer'); wallsLayer.replaceChildren(); doorLayer.replaceChildren();
    const pointAlong = (segment, along) => { const length = Math.max(1, distance(segment.a, segment.b)); return { x: segment.a.x + (segment.b.x - segment.a.x) * along / length, y: segment.a.y + (segment.b.y - segment.a.y) * along / length }; };
    const unitDirection = (a, b) => { const length = Math.max(1, distance(a, b)); return { x: (b.x - a.x) / length, y: (b.y - a.y) / length }; };
    const normalOf = (direction) => ({ x: -direction.y, y: direction.x });
    const cross = (a, b) => a.x * b.y - a.y * b.x;
    const joinedCorner = (vertex, firstDirection, secondDirection, side, halfWidth, fallbackNormal) => {
      const firstNormal = normalOf(firstDirection), secondNormal = normalOf(secondDirection);
      const firstPoint = { x: vertex.x + firstNormal.x * side * halfWidth, y: vertex.y + firstNormal.y * side * halfWidth };
      const secondPoint = { x: vertex.x + secondNormal.x * side * halfWidth, y: vertex.y + secondNormal.y * side * halfWidth };
      const divisor = cross(firstDirection, secondDirection);
      if (Math.abs(divisor) < .00001) return { x: vertex.x + fallbackNormal.x * side * halfWidth, y: vertex.y + fallbackNormal.y * side * halfWidth };
      const delta = { x: secondPoint.x - firstPoint.x, y: secondPoint.y - firstPoint.y }, amount = cross(delta, secondDirection) / divisor;
      const point = { x: firstPoint.x + firstDirection.x * amount, y: firstPoint.y + firstDirection.y * amount };
      return distance(vertex, point) <= halfWidth * 6 ? point : { x: vertex.x + fallbackNormal.x * side * halfWidth, y: vertex.y + fallbackNormal.y * side * halfWidth };
    };
    const joinedWallPoints = (segment, start, end, width) => {
      const room = segment.room, length = Math.max(1, distance(segment.a, segment.b)), currentDirection = unitDirection(segment.a, segment.b), currentNormal = normalOf(currentDirection), halfWidth = width / 2;
      const startPoint = pointAlong(segment, start), endPoint = pointAlong(segment, end), fullStart = start <= .5, fullEnd = end >= length - .5;
      let startLeft = { x: startPoint.x + currentNormal.x * halfWidth, y: startPoint.y + currentNormal.y * halfWidth }, startRight = { x: startPoint.x - currentNormal.x * halfWidth, y: startPoint.y - currentNormal.y * halfWidth };
      let endLeft = { x: endPoint.x + currentNormal.x * halfWidth, y: endPoint.y + currentNormal.y * halfWidth }, endRight = { x: endPoint.x - currentNormal.x * halfWidth, y: endPoint.y - currentNormal.y * halfWidth };
      if (room && fullStart) {
        const previousPoint = room.points[(segment.index - 1 + room.points.length) % room.points.length], previousDirection = unitDirection(previousPoint, segment.a);
        startLeft = joinedCorner(segment.a, previousDirection, currentDirection, 1, halfWidth, currentNormal); startRight = joinedCorner(segment.a, previousDirection, currentDirection, -1, halfWidth, currentNormal);
      }
      if (room && fullEnd) {
        const followingPoint = room.points[(segment.index + 2) % room.points.length], nextDirection = unitDirection(segment.b, followingPoint);
        endLeft = joinedCorner(segment.b, currentDirection, nextDirection, 1, halfWidth, currentNormal); endRight = joinedCorner(segment.b, currentDirection, nextDirection, -1, halfWidth, currentNormal);
      }
      return [startLeft, endLeft, endRight, startRight];
    };
    const drawRange = (segment, start, end, width, selected = false, linecap = 'square') => {
      if (end - start < 1) return;
      const color = selected ? '#e2352c' : '#56636b';
      const a = pointAlong(segment, start), b = pointAlong(segment, end);
      wallsLayer.append(svgNode('line', { x1: a.x, y1: a.y, x2: b.x, y2: b.y, stroke: color, 'stroke-width': selected ? 2 : 1.25, 'stroke-linecap': linecap, class: selected ? 'selected-wall' : '', 'vector-effect': 'non-scaling-stroke' }));
    };
    const drawWallWithDoor = (segment, start, end, wall, width, selected) => {
      const rangeLength = Math.max(1, end - start);
      if (!wall?.doorEnabled) { drawRange(segment, start, end, width, selected, 'butt'); return; }
      const doorWidth = clamp(wall.doorWidth || Math.min(900, Math.max(1, rangeLength - 1)), 1, Math.max(1, rangeLength - 1)), doorOffset = clamp(wall.doorOffset || 0, 0, Math.max(0, rangeLength - doorWidth));
      const openingStart = start + doorOffset, openingEnd = openingStart + doorWidth;
      drawRange(segment, start, openingStart, width, selected, 'butt'); drawRange(segment, openingEnd, end, width, selected, 'butt');
      const segmentLength = Math.max(1, distance(segment.a, segment.b)), a = pointAlong(segment, openingStart), b = pointAlong(segment, openingEnd), ux = (segment.b.x - segment.a.x) / segmentLength, uy = (segment.b.y - segment.a.y) / segmentLength;
      const nx = -uy, ny = ux, jamb = hitTolerance(7), inwardSign = segment.room && signedArea(segment.room.points) < 0 ? -1 : 1, inward = { x: nx * inwardSign, y: ny * inwardSign };
      doorLayer.append(svgNode('line', { x1: a.x - nx * jamb, y1: a.y - ny * jamb, x2: a.x + nx * jamb, y2: a.y + ny * jamb, stroke: '#1d1d1d', 'stroke-width': 1.5, 'vector-effect': 'non-scaling-stroke' }), svgNode('line', { x1: b.x - nx * jamb, y1: b.y - ny * jamb, x2: b.x + nx * jamb, y2: b.y + ny * jamb, stroke: '#1d1d1d', 'stroke-width': 1.5, 'vector-effect': 'non-scaling-stroke' }));
      const jointOffset = clamp(Number(wall.doorJointOffset) || doorPresetOffset(storedDoorMode(wall)), -1000, 1000), jointA = { x: a.x + inward.x * jointOffset, y: a.y + inward.y * jointOffset }, jointB = { x: b.x + inward.x * jointOffset, y: b.y + inward.y * jointOffset };
      doorLayer.append(svgNode('line', { x1: jointA.x, y1: jointA.y, x2: jointB.x, y2: jointB.y, stroke: '#1d1d1d', 'stroke-width': 1.25, class: 'door-joint-line', 'vector-effect': 'non-scaling-stroke' }));
      const hinge = wall.doorHinge === 'end' ? b : a, closedFree = wall.doorHinge === 'end' ? a : b, swingDirection = wall.doorSwing === 'outside' ? -1 : 1, openFree = { x: hinge.x + inward.x * doorWidth * swingDirection, y: hinge.y + inward.y * doorWidth * swingDirection };
      const closedVector = { x: closedFree.x - hinge.x, y: closedFree.y - hinge.y }, openVector = { x: openFree.x - hinge.x, y: openFree.y - hinge.y }, sweep = cross(closedVector, openVector) >= 0 ? 1 : 0;
      doorLayer.append(svgNode('line', { x1: hinge.x, y1: hinge.y, x2: openFree.x, y2: openFree.y, stroke: '#1d1d1d', 'stroke-width': 1.5, class: 'door-leaf', 'vector-effect': 'non-scaling-stroke' }), svgNode('path', { d: `M${closedFree.x} ${closedFree.y} A${doorWidth} ${doorWidth} 0 0 ${sweep} ${openFree.x} ${openFree.y}`, fill: 'none', stroke: '#767f84', 'stroke-width': 1, class: 'door-swing-arc', 'vector-effect': 'non-scaling-stroke' }));
      const labelX = (a.x + b.x) / 2 + nx * (jamb + 90), labelY = (a.y + b.y) / 2 + ny * (jamb + 90), label = svgNode('text', { x: labelX, y: labelY, class: 'door-size', 'text-anchor': 'middle', transform: `rotate(${Math.atan2(uy, ux) * 180 / Math.PI} ${labelX} ${labelY})` });
      label.textContent = `${Math.round(doorWidth)} мм`; doorLayer.append(label);
    };
    state.rooms.filter((room) => room.closed).forEach((room) => {
      roomSegments(room).forEach((segment) => {
        const length = distance(segment.a, segment.b), shared = sharedWallInfo(room, segment);
        const ownSelected = room.id === state.activeRoomId && segment.index === state.selectedWall && (state.currentStep === 2 || geometryEdit);
        if (!shared) { drawWallWithDoor(segment, 0, length, room.walls[segment.index], exteriorWallStroke, ownSelected); return; }
        drawRange(segment, 0, shared.start, exteriorWallStroke, ownSelected);
        drawRange(segment, shared.end, length, exteriorWallStroke, ownSelected);
        if (room.id > shared.otherRoom.id) return;
        const wall = room.walls[segment.index], sharedLength = shared.end - shared.start;
        const pairSelected = ownSelected || (shared.otherRoom.id === state.activeRoomId && shared.otherSegment.index === state.selectedWall && (state.currentStep === 2 || geometryEdit));
        drawWallWithDoor(segment, shared.start, shared.end, wall, wall?.thickness || defaultInteriorWallThickness, pairSelected);
      });
    });
    state.rooms.filter((room) => room.closed).forEach((room) => {
      const inward = signedArea(room.points) >= 0 ? 1 : -1;
      roomSegments(room).forEach((segment) => {
        const reference = wallReference(room, segment.index), wall = reference.wall;
        if (!Array.isArray(wall?.niches)) return;
        const length = Math.max(1, distance(segment.a, segment.b)), ux = (segment.b.x - segment.a.x) / length, uy = (segment.b.y - segment.a.y) / length;
        const nx = -uy * inward, ny = ux * inward;
        wall.niches.forEach((niche) => {
          if (niche.roomId !== room.id) return;
          const wallLength = clamp(niche.length || niche.depth || 600, 100, 5000), thickness = clamp(niche.thickness || defaultInteriorWallThickness, 40, 600), offset = clamp(niche.offset || 0, 0, length);
          const selected = room.id === state.activeRoomId && segment.index === state.selectedWall && state.currentStep === 2;
          const base = pointAlong(segment, offset);
          wallsLayer.append(svgNode('line', { x1: base.x, y1: base.y, x2: base.x + nx * wallLength, y2: base.y + ny * wallLength, stroke: selected ? '#e2352c' : '#56636b', 'stroke-width': selected ? 2 : 1.25, 'stroke-linecap': 'butt', 'vector-effect': 'non-scaling-stroke', class: `wardrobe-niche-wall${selected ? ' selected-wall' : ''}` }));
        });
      });
    });
  }

  function renderDimensions() {
    const layer = $('dimension-layer'); layer.replaceChildren(); if (state.currentStep < 2) return;
    state.rooms.filter((room) => room.closed).forEach((room) => {
      const outward = signedArea(room.points) >= 0 ? -1 : 1;
      roomSegments(room).forEach((segment) => {
        const length = distance(segment.a, segment.b); if (!length) return;
        const ux = (segment.b.x - segment.a.x) / length, uy = (segment.b.y - segment.a.y) / length, nx = -uy * outward, ny = ux * outward, offset = 210;
        const a = { x: segment.a.x + nx * offset, y: segment.a.y + ny * offset }, b = { x: segment.b.x + nx * offset, y: segment.b.y + ny * offset };
        const lineStyle = { stroke: '#252525', 'stroke-width': 1, 'vector-effect': 'non-scaling-stroke' };
        layer.append(svgNode('line', { x1: segment.a.x, y1: segment.a.y, x2: a.x, y2: a.y, ...lineStyle }), svgNode('line', { x1: segment.b.x, y1: segment.b.y, x2: b.x, y2: b.y, ...lineStyle }), svgNode('line', { x1: a.x, y1: a.y, x2: b.x, y2: b.y, ...lineStyle }));
        let angle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x) * 180 / Math.PI; if (angle > 90 || angle < -90) angle += 180;
        const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2, text = svgNode('text', { x: mx, y: my - 24, 'text-anchor': 'middle', transform: `rotate(${angle} ${mx} ${my})` });
        text.textContent = Math.round(room.walls[segment.index]?.length || length); layer.append(text);
      });
    });
  }

  function renderRoomLabels() {
    const layer = $('room-label-layer'); layer.replaceChildren(); if (state.currentStep < 2) return;
    state.rooms.filter((room) => room.closed).forEach((room, index) => {
      const cx = room.points.reduce((sum, point) => sum + point.x, 0) / room.points.length, cy = room.points.reduce((sum, point) => sum + point.y, 0) / room.points.length;
      const number = svgNode('text', { x: cx, y: cy - 65, class: 'room-number' }); number.textContent = index + 1;
      const name = svgNode('text', { x: cx, y: cy + 35, class: 'room-name' }); name.textContent = room.name;
      const area = svgNode('text', { x: cx, y: cy + 130, class: 'room-area' }); area.textContent = `${format(polygonArea(room.points) / 1e6)} м²`;
      layer.append(number, name, area);
    });
  }

  function draftCornerGuide(points, cursor) {
    if (points.length < 2 || !cursor) return null;
    const vertex = points.at(-1), previous = points.at(-2);
    const firstRay = { x: previous.x - vertex.x, y: previous.y - vertex.y };
    const secondRay = { x: cursor.x - vertex.x, y: cursor.y - vertex.y };
    const firstLength = Math.hypot(firstRay.x, firstRay.y), secondLength = Math.hypot(secondRay.x, secondRay.y);
    if (firstLength < 1 || secondLength < 1) return null;
    const firstUnit = { x: firstRay.x / firstLength, y: firstRay.y / firstLength };
    const secondUnit = { x: secondRay.x / secondLength, y: secondRay.y / secondLength };
    const degrees = Math.acos(clamp(firstUnit.x * secondUnit.x + firstUnit.y * secondUnit.y, -1, 1)) * 180 / Math.PI;
    let guideX = firstUnit.x + secondUnit.x, guideY = firstUnit.y + secondUnit.y;
    const guideLength = Math.hypot(guideX, guideY);
    if (guideLength < .05) { guideX = -secondUnit.y; guideY = secondUnit.x; }
    else { guideX /= guideLength; guideY /= guideLength; }
    const labelOffset = hitTolerance(28);
    return { degrees, x: vertex.x + guideX * labelOffset, y: vertex.y + guideY * labelOffset };
  }

  function renderSketchLayer() {
    const draft = $('draft-layer'), handles = $('handle-layer'), renderedNodeIds = new Set(); draft.replaceChildren(); handles.replaceChildren();
    if (state.currentStep !== 1 && state.currentStep !== 2) return;
    if (state.currentStep === 1 && partitionMode && partitionDraft) {
      const start = partitionDraft.start.point, end = partitionDraft.preview || start;
      draft.append(svgNode('line', { x1: start.x, y1: start.y, x2: end.x, y2: end.y, stroke: '#e2352c', 'stroke-width': 1.5, 'stroke-dasharray': '8 7', 'vector-effect': 'non-scaling-stroke' }));
      handles.append(svgNode('circle', { cx: start.x, cy: start.y, r: hitTolerance(5), fill: '#d9ff43', stroke: '#171717', 'stroke-width': 1.5, 'vector-effect': 'non-scaling-stroke' }));
      if (partitionDraft.previewLocation) handles.append(svgNode('circle', { cx: end.x, cy: end.y, r: hitTolerance(5), fill: '#d9ff43', stroke: '#171717', 'stroke-width': 1.5, 'vector-effect': 'non-scaling-stroke' }));
    }
    state.rooms.forEach((room) => {
      if (!room.points.length) return;
      if (state.currentStep === 1 && !room.closed) {
        const pathPoints = cursorPoint && room.id === state.activeRoomId ? [...room.points, cursorPoint] : room.points;
        draft.append(svgNode('path', { d: `M${pathPoints.map((point) => `${point.x} ${point.y}`).join(' L')}`, fill: 'none', stroke: '#e2352c', 'stroke-width': 1.5, 'stroke-dasharray': '8 7', 'vector-effect': 'non-scaling-stroke' }));
        if (cursorPoint && room.id === state.activeRoomId && room.points.length) {
          const cornerGuide = draftCornerGuide(room.points, cursorPoint);
          if (cornerGuide) {
            const guide = svgNode('text', { x: cornerGuide.x, y: cornerGuide.y, class: 'guide-angle', style: `font-size:${hitTolerance(18)}px;stroke-width:${hitTolerance(3)}px` });
            guide.textContent = `∠ ${Math.round(cornerGuide.degrees)}°`; handles.append(guide);
          }
        }
      }
      room.points.forEach((point, index) => {
        const nodeId = room.nodeIds?.[index]; if (state.currentStep === 2 && nodeId && renderedNodeIds.has(nodeId)) return; if (nodeId) renderedNodeIds.add(nodeId);
        const classes = [index === 0 ? 'first-point' : '', state.currentStep === 2 ? 'editable-corner' : '', cornerDrag?.nodeId === nodeId ? 'is-dragging' : '', geometryEdit?.type === 'corner' && geometryEdit.roomId === room.id && geometryEdit.index === index ? 'selected-corner' : ''].filter(Boolean).join(' ');
        const radius = state.currentStep === 2 ? hitTolerance(5.5) : index === 0 && !room.closed ? 78 : 48, circle = svgNode('circle', { cx: point.x, cy: point.y, r: radius, class: classes, 'data-node-id': nodeId || '' });
        const label = svgNode('text', { x: point.x + 75, y: point.y - 70 }); label.textContent = index + 1; handles.append(circle, label);
      });
    });
  }

  function pointOnRoomBoundary(point, room, tolerance = 1) {
    return roomSegments(room).some((segment) => {
      const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, square = vx * vx + vy * vy || 1, ratio = clamp(((point.x - segment.a.x) * vx + (point.y - segment.a.y) * vy) / square, 0, 1);
      return distance(point, { x: segment.a.x + vx * ratio, y: segment.a.y + vy * ratio }) <= tolerance;
    });
  }

  function pointInFloor(point, rooms) { return rooms.some((room) => pointInPolygon(point, room.points) || pointOnRoomBoundary(point, room)); }

  function boardIntersectsFloor(board, rooms) {
    if (board.points.some((point) => pointInFloor(point, rooms))) return true;
    if (rooms.some((room) => room.points.some((point) => pointInPolygon(point, board.points)))) return true;
    const boardEdges = board.points.map((a, index) => ({ a, b: board.points[(index + 1) % board.points.length] }));
    return rooms.some((room) => roomSegments(room).some((segment) => boardEdges.some((edge) => segmentsIntersect(edge, segment))));
  }

  function calculateMaterialGroups() {
    if (state.currentStep < 4) return [];
    const groups = state.continuousLayout ? connectedLayoutGroups() : state.rooms.filter((room) => room.closed).map((room) => [room]);
    return groups.map((rooms) => {
      const source = rooms.find((room) => room.id === state.activeRoomId) || rooms[0], generated = generateFloorBoards(source, rooms), used = generated.filter((board) => boardIntersectsFloor(board, rooms));
      let fullBoards = 0, cutBoards = 0, cutFragments = 0, smallFragments = 0;
      used.forEach((board) => {
        const full = board.points.every((point) => pointInFloor(point, rooms));
        if (full) fullBoards += 1; else cutBoards += 1;
        const axes = board.axes.map((axis) => clippedAxisFragments(axis, rooms)), primary = axes.find((fragments) => fragments.length) || [];
        if (!full) {
          cutFragments += Math.max(1, primary.length);
          smallFragments += primary.filter((fragment) => fragment.length < clamp(Number(state.minCutLength) || 150, 30, 500)).length;
        }
      });
      const netArea = rooms.reduce((sum, room) => sum + polygonArea(room.points) / 1e6, 0), elementArea = source.pattern === 'module' ? Math.pow(clamp(source.moduleSize || 600, 200, 1500) / 1000, 2) : Math.max(50, Number(source.boardLength) || 600) * Math.max(20, Number(source.boardWidth) || 90) / 1e6;
      const elementAreaTotal = used.length * elementArea, packArea = clamp(Number(source.packArea) || 1.8, .1, 20), packs = Math.max(1, Math.ceil(elementAreaTotal / packArea)), orderedArea = packs * packArea, wasteArea = Math.max(0, orderedArea - netArea), wastePercent = netArea > 0 ? wasteArea / netArea * 100 : 0;
      return { rooms, source, name: rooms.length > 1 ? rooms.map((room) => room.name).join(' + ') : source.name, netArea, usedBoards: used.length, fullBoards, cutBoards, cutFragments, smallFragments, packArea, packs, orderedArea, wasteArea, wastePercent };
    });
  }

  function renderMaterialSchedule(materialGroups) {
    const schedule = $('material-schedule'), final = $('final-material'); schedule.replaceChildren(); final.replaceChildren();
    if (!materialGroups.length) return;
    const totals = materialGroups.reduce((sum, group) => ({ netArea: sum.netArea + group.netArea, orderedArea: sum.orderedArea + group.orderedArea, packs: sum.packs + group.packs, boards: sum.boards + group.usedBoards, cutBoards: sum.cutBoards + group.cutBoards }), { netArea: 0, orderedArea: 0, packs: 0, boards: 0, cutBoards: 0 });
    materialGroups.forEach((group) => {
      const row = document.createElement('div'); row.className = 'material-schedule-row';
      const title = document.createElement('strong'); title.textContent = group.name;
      const details = document.createElement('span'); details.textContent = `${patternNames[group.source.pattern]} · ${group.usedBoards} эл. (${group.cutBoards} подрез.) · ${group.packs} уп. × ${format(group.packArea)} м²`;
      const reserve = document.createElement('span'); reserve.textContent = `Заказать ${format(group.orderedArea)} м² · запас/отход ${format(group.wasteArea)} м² (${format(group.wastePercent, 1)}%)`;
      row.append(title, details, reserve); schedule.append(row);
    });
    const total = document.createElement('div'); total.className = 'material-schedule-total'; total.textContent = `Итого: ${totals.packs} уп. / ${format(totals.orderedArea)} м²`; schedule.append(total);
    [
      ['Чистая площадь', `${format(totals.netArea)} м²`],
      ['Заказать', `${format(totals.orderedArea)} м² · ${totals.packs} уп.`],
      ['Элементы', `${totals.boards} шт. · подрезка ${totals.cutBoards} шт.`],
      ['Общий запас и отход', `${format(Math.max(0, totals.orderedArea - totals.netArea))} м² · ${format(totals.netArea ? Math.max(0, totals.orderedArea - totals.netArea) / totals.netArea * 100 : 0, 1)}%`],
    ].forEach(([label, value]) => { const row = document.createElement('div'); row.className = 'final-material-row'; const span = document.createElement('span'), strong = document.createElement('strong'); span.textContent = label; strong.textContent = value; row.append(span, strong); final.append(row); });
  }

  function renderPrintAppendix(materialGroups) {
    const closedRooms = state.rooms.filter((room) => room.closed), roomsTarget = $('print-appendix-rooms'), materialsTarget = $('print-appendix-materials'), stage = document.querySelector('.planner-stage'); roomsTarget.replaceChildren(); materialsTarget.replaceChildren();
    const needsAppendix = state.currentStep === 4 && (closedRooms.length > 6 || materialGroups.length > 3 || closedRooms.length + materialGroups.length > 8); stage.classList.toggle('has-print-appendix', needsAppendix); $('print-appendix').setAttribute('aria-hidden', String(!needsAppendix));
    const roomTable = document.createElement('table'), roomHead = document.createElement('thead'), roomBody = document.createElement('tbody'), roomFoot = document.createElement('tfoot');
    roomHead.innerHTML = '<tr><th>№</th><th>Помещение</th><th>Площадь</th><th>Периметр</th></tr>';
    let totalArea = 0;
    closedRooms.forEach((room, index) => {
      const area = polygonArea(room.points) / 1e6, perimeter = roomSegments(room).reduce((sum, segment) => sum + distance(segment.a, segment.b), 0) / 1000; totalArea += area;
      const row = document.createElement('tr'); [index + 1, room.name, `${format(area)} м²`, `${format(perimeter)} м`].forEach((value) => { const cell = document.createElement('td'); cell.textContent = value; row.append(cell); }); roomBody.append(row);
    });
    roomFoot.innerHTML = `<tr><td colspan="2">Итого</td><td>${format(totalArea)} м²</td><td></td></tr>`; roomTable.append(roomHead, roomBody, roomFoot); roomsTarget.append(roomTable);
    materialGroups.forEach((group) => {
      const card = document.createElement('article'), title = document.createElement('h4'), details = document.createElement('p'); title.textContent = group.name; details.textContent = `${patternNames[group.source.pattern]}. Чистая площадь ${format(group.netArea)} м². Элементов ${group.usedBoards}, из них с подрезкой ${group.cutBoards}. Заказать ${group.packs} уп. × ${format(group.packArea)} м² = ${format(group.orderedArea)} м². Запас и отход ${format(group.wasteArea)} м² (${format(group.wastePercent, 1)}%).`; card.append(title, details); materialsTarget.append(card);
    });
    $('print-appendix-date').textContent = $('sheet-date').textContent;
  }

  function renderSchedule() {
    const body = $('room-schedule'), legend = $('pattern-legend'); body.replaceChildren(); legend.replaceChildren(); let total = 0;
    const elementSize = (room) => room.pattern === 'module' ? `модуль ${room.moduleSize || 600} × ${room.moduleSize || 600} мм` : `плашка ${room.boardLength} × ${room.boardWidth} мм`;
    state.rooms.filter((room) => room.closed).forEach((room, index) => {
      const area = polygonArea(room.points) / 1e6; total += area;
      const row = document.createElement('tr'); row.innerHTML = `<td>${index + 1}</td><td>${room.name}</td><td>${format(area)}</td>`; body.append(row);
      if (!state.continuousLayout) { const legendRow = document.createElement('div'); legendRow.className = 'pattern-legend-row'; legendRow.innerHTML = `<i></i><span>${room.name}: ${patternNames[room.pattern]} · ${elementSize(room)}${room.pattern === 'french' ? ` · угол ${room.chevronAngle}°` : ''}</span>`; legend.append(legendRow); }
    });
    if (state.continuousLayout) connectedLayoutGroups().forEach((group) => { const source = group[0], groupName = group.length > 1 ? group.map((room) => room.name).join(' + ') : source.name; const legendRow = document.createElement('div'); legendRow.className = 'pattern-legend-row'; legendRow.innerHTML = `<i></i><span>${groupName}: ${group.length > 1 ? 'единое полотно' : 'отдельное помещение'} · ${patternNames[source.pattern]} · ${elementSize(source)}${source.pattern === 'french' ? ` · угол ${source.chevronAngle}°` : ''}</span>`; legend.append(legendRow); });
    $('room-count').textContent = state.rooms.filter((room) => room.closed).length; $('total-area').textContent = `${format(total)} м²`; $('schedule-total').textContent = format(total);
    $('final-room-count').textContent = `${state.rooms.filter((room) => room.closed).length} помещений`; $('final-area').textContent = `${format(total)} м²`;
    const materialGroups = calculateMaterialGroups(); renderMaterialSchedule(materialGroups); renderPrintAppendix(materialGroups);
  }

  function renderMeasurement() {
    const layer = $('measure-layer'); layer.replaceChildren();
    $('measure-tool').classList.toggle('is-active', measureMode); $('measure-tool').setAttribute('aria-pressed', String(measureMode)); $('clear-measure').disabled = !measurement;
    document.querySelectorAll('[data-measure-unit]').forEach((button) => { const selected = button.dataset.measureUnit === measurementUnit; button.classList.toggle('is-selected', selected); button.setAttribute('aria-pressed', String(selected)); });
    if (state.currentStep !== 3 || !measurement) { $('measure-output').textContent = measurementUnit === 'cm' ? '— см' : '— мм'; return; }
    const { start, end } = measurement, length = distance(start, end);
    $('measure-output').textContent = formatMeasurement(length);
    const dx = end.x - start.x, dy = end.y - start.y, unitLength = Math.max(length, 1), normal = { x: -dy / unitLength, y: dx / unitLength };
    const tick = hitTolerance(8), labelOffset = hitTolerance(18);
    layer.append(
      svgNode('line', { x1: start.x, y1: start.y, x2: end.x, y2: end.y, class: 'measure-line' }),
      svgNode('line', { x1: start.x - normal.x * tick, y1: start.y - normal.y * tick, x2: start.x + normal.x * tick, y2: start.y + normal.y * tick, class: 'measure-tick' }),
      svgNode('line', { x1: end.x - normal.x * tick, y1: end.y - normal.y * tick, x2: end.x + normal.x * tick, y2: end.y + normal.y * tick, class: 'measure-tick' }),
      svgNode('circle', { cx: start.x, cy: start.y, r: hitTolerance(4), class: 'measure-point' }),
      svgNode('circle', { cx: end.x, cy: end.y, r: hitTolerance(4), class: 'measure-point' }),
    );
    const screenLength = length / Math.max(hitTolerance(1), .001), compact = screenLength < 90;
    const direction = { x: dx / unitLength, y: dy / unitLength };
    const labelPosition = compact
      ? { x: start.x - direction.x * hitTolerance(24), y: start.y - direction.y * hitTolerance(24) }
      : { x: (start.x + end.x) / 2 + normal.x * labelOffset, y: (start.y + end.y) / 2 + normal.y * labelOffset };
    const label = svgNode('text', { x: labelPosition.x, y: labelPosition.y, class: `measure-label${compact ? ' is-compact' : ''}`, style: `font-size:${hitTolerance(compact ? 11 : 16)}px;stroke-width:${hitTolerance(compact ? 2 : 3)}px` });
    label.textContent = formatMeasurement(length); layer.append(label);
  }

  function render() {
    reconcileUnifiedWallModel();
    syncAllRoomTabs();
    syncPartitionControl();
    $('pan-tool').classList.toggle('is-active', panMode); $('pan-tool').setAttribute('aria-pressed', String(panMode)); $('pan-tool').textContent = panMode ? 'Рука · вкл' : 'Рука'; svg.classList.toggle('is-pan-mode', panMode); svg.classList.toggle('is-layout-start-mode', layoutStartMode);
    const room = activeRoom(); if ($('room-name').value !== room.name) $('room-name').value = room.name;
    $('undo-point').disabled = room.points.length === 0;
    renderViewport();
    const fills = $('room-fill-layer'); fills.replaceChildren(); state.rooms.filter((item) => item.closed).forEach((item) => fills.append(svgNode('path', { d: polygonPath(item.points), fill: '#fff', stroke: 'none' })));
    renderFloorPatterns(); renderLayoutStarts(); renderWalls(); renderCutControl(); renderDimensions(); renderRoomLabels(); renderSketchLayer(); renderMeasurement(); renderSchedule();
    $('canvas-empty').hidden = state.rooms.some((item) => item.points.length);
    $('sheet-notes-text').textContent = state.notes;
    $('drawing-desc').textContent = `План из ${state.rooms.filter((item) => item.closed).length} помещений.`;
    scheduleAutosave();
  }

  function svgCoordinates(event) { const point = svg.createSVGPoint(); point.x = event.clientX; point.y = event.clientY; const matrix = svg.getScreenCTM(); return matrix ? point.matrixTransform(matrix.inverse()) : { x: 0, y: 0 }; }

  function removeLastPoint() {
    const room = activeRoom();
    if (!room.points.length) return;
    rememberState();
    if (room.closed) { room.closed = false; room.walls = []; }
    room.points.pop(); cursorPoint = null;
    $('drawing-hint').textContent = room.points.length ? 'Последняя точка удалена. Продолжайте рисовать контур' : 'Все точки удалены. Поставьте первый угол комнаты';
    renderDimensionControls(); render();
  }

  function closestWall(point) {
    let best = null;
    state.rooms.filter((room) => room.closed).forEach((room) => roomSegments(room).forEach((segment) => {
      const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, lengthSquared = vx * vx + vy * vy || 1;
      const t = clamp(((point.x - segment.a.x) * vx + (point.y - segment.a.y) * vy) / lengthSquared, 0, 1);
      const projection = { x: segment.a.x + vx * t, y: segment.a.y + vy * t }, gap = distance(point, projection);
      if (!best || gap < best.gap) best = { room, segment, t, gap };
    }));
    return best;
  }

  function roomBoundaryLocation(room, point) {
    let best = null;
    roomSegments(room).forEach((segment) => {
      const vx = segment.b.x - segment.a.x, vy = segment.b.y - segment.a.y, lengthSquared = vx * vx + vy * vy || 1;
      const t = clamp(((point.x - segment.a.x) * vx + (point.y - segment.a.y) * vy) / lengthSquared, 0, 1);
      const projection = { x: segment.a.x + vx * t, y: segment.a.y + vy * t }, gap = distance(point, projection);
      if (!best || gap < best.gap) best = { room, segmentIndex: segment.index, t, point: projection, gap };
    });
    return best;
  }

  function samePoint(first, second, tolerance = 1) { return distance(first, second) <= tolerance; }

  function partitionBoundaryNodes(room, start, end) {
    const epsilon = .0001, nodes = [];
    room.points.forEach((point, index) => {
      nodes.push({ x: point.x, y: point.y });
      [start, end]
        .filter((location) => location.segmentIndex === index && location.t > epsilon && location.t < 1 - epsilon)
        .sort((first, second) => first.t - second.t)
        .forEach((location) => { if (!samePoint(nodes.at(-1), location.point)) nodes.push({ ...location.point }); });
    });
    const closestNodeIndex = (location) => nodes.reduce((best, point, index) => distance(point, location.point) < best.gap ? { index, gap: distance(point, location.point) } : best, { index: -1, gap: Infinity }).index;
    return { nodes, startIndex: closestNodeIndex(start), endIndex: closestNodeIndex(end) };
  }

  function cyclicNodePath(nodes, startIndex, endIndex) {
    const points = [], limit = nodes.length + 1;
    for (let offset = 0; offset < limit; offset += 1) {
      const index = (startIndex + offset) % nodes.length;
      points.push({ ...nodes[index] });
      if (index === endIndex) break;
    }
    return points.filter((point, index) => !index || !samePoint(point, points[index - 1]));
  }

  function dividerInsideRoom(room, start, end) {
    for (let step = 1; step < 20; step += 1) {
      const ratio = step / 20, point = { x: start.x + (end.x - start.x) * ratio, y: start.y + (end.y - start.y) * ratio };
      if (!pointInPolygon(point, room.points)) return false;
    }
    return true;
  }

  function inheritedPartitionWall(sourceRoom, targetSegment, targetRoomId) {
    const targetLength = distance(targetSegment.a, targetSegment.b), targetMidpoint = { x: (targetSegment.a.x + targetSegment.b.x) / 2, y: (targetSegment.a.y + targetSegment.b.y) / 2 };
    let match = null;
    roomSegments(sourceRoom).forEach((sourceSegment) => {
      const sx = sourceSegment.b.x - sourceSegment.a.x, sy = sourceSegment.b.y - sourceSegment.a.y, sourceLength = Math.max(1, distance(sourceSegment.a, sourceSegment.b));
      const tx = targetSegment.b.x - targetSegment.a.x, ty = targetSegment.b.y - targetSegment.a.y;
      if (Math.abs(sx * ty - sy * tx) / Math.max(1, sourceLength * targetLength) > .001) return;
      const projection = ((targetMidpoint.x - sourceSegment.a.x) * sx + (targetMidpoint.y - sourceSegment.a.y) * sy) / (sourceLength * sourceLength);
      const projected = { x: sourceSegment.a.x + sx * projection, y: sourceSegment.a.y + sy * projection };
      if (projection < -.001 || projection > 1.001 || distance(projected, targetMidpoint) > 1) return;
      match = { sourceSegment, sourceLength, ux: sx / sourceLength, uy: sy / sourceLength };
    });
    if (!match) return null;
    const sourceWall = sourceRoom.walls[match.sourceSegment.index]; if (!sourceWall) return null;
    const clone = JSON.parse(JSON.stringify(sourceWall)), projectionA = (targetSegment.a.x - match.sourceSegment.a.x) * match.ux + (targetSegment.a.y - match.sourceSegment.a.y) * match.uy, projectionB = (targetSegment.b.x - match.sourceSegment.a.x) * match.ux + (targetSegment.b.y - match.sourceSegment.a.y) * match.uy;
    const rangeStart = Math.min(projectionA, projectionB), rangeEnd = Math.max(projectionA, projectionB), sameDirection = projectionB >= projectionA;
    clone.length = targetLength; clone.angle = Math.atan2(targetSegment.b.y - targetSegment.a.y, targetSegment.b.x - targetSegment.a.x);
    if (clone.doorEnabled) {
      const doorStart = Number(clone.doorOffset) || 0, doorEnd = doorStart + (Number(clone.doorWidth) || 900);
      if (doorStart >= rangeStart - .5 && doorEnd <= rangeEnd + .5) clone.doorOffset = sameDirection ? doorStart - rangeStart : rangeEnd - doorEnd;
      else { clone.doorEnabled = false; clone.doorOffset = 0; }
    }
    clone.niches = (clone.niches || []).filter((niche) => niche.roomId === sourceRoom.id && niche.offset >= rangeStart && niche.offset <= rangeEnd).map((niche) => ({ ...niche, roomId: targetRoomId, offset: sameDirection ? niche.offset - rangeStart : rangeEnd - niche.offset }));
    return clone;
  }

  function dividerWallIndex(room, start, end) {
    return roomSegments(room).findIndex((segment) => samePoint(segment.a, start) && samePoint(segment.b, end) || samePoint(segment.a, end) && samePoint(segment.b, start));
  }

  function buildPartitionRoom(sourceRoom, id, name, points, start, end) {
    const room = newRoom(id, name); room.points = points; room.closed = true; copyLayout(sourceRoom, room); initializeWalls(room);
    roomSegments(room).forEach((segment) => {
      const inherited = inheritedPartitionWall(sourceRoom, segment, id);
      if (inherited) room.walls[segment.index] = inherited;
    });
    const dividerIndex = dividerWallIndex(room, start, end), dividerLength = dividerIndex >= 0 ? distance(room.points[dividerIndex], room.points[(dividerIndex + 1) % room.points.length]) : 0;
    if (dividerIndex >= 0) {
      const width = Math.min(900, dividerLength - 200), wall = room.walls[dividerIndex];
      wall.length = dividerLength; wall.thickness = defaultInteriorWallThickness; wall.doorEnabled = true; wall.doorWidth = width; wall.doorOffset = (dividerLength - width) / 2; wall.doorHinge = 'start'; wall.doorSwing = 'inside'; wall.doorJointMode = 'center'; wall.doorJointOffset = 0; wall.niches = [];
    }
    room.walls.forEach((wall) => bindWallEntity(wall));
    return room;
  }

  function splitRoomWithDivider(room, start, end) {
    if (!room?.closed || start.segmentIndex === end.segmentIndex || samePoint(start.point, end.point, 20)) { showValidationError('Выберите две разные стороны помещения.'); return false; }
    const dividerLength = distance(start.point, end.point);
    if (dividerLength < 600) { showValidationError('Для стены с дверью нужна длина не менее 600 мм.'); return false; }
    if (!dividerInsideRoom(room, start.point, end.point)) { showValidationError('Новая стена не должна выходить за контур помещения.'); return false; }
    const { nodes, startIndex, endIndex } = partitionBoundaryNodes(room, start, end), firstPath = cyclicNodePath(nodes, startIndex, endIndex), secondPath = cyclicNodePath(nodes, endIndex, startIndex);
    if (firstPath.length < 3 || secondPath.length < 3 || polygonArea(firstPath) < 10000 || polygonArea(secondPath) < 10000) { showValidationError('Стена не создаёт два корректных помещения.'); return false; }
    rememberState();
    const snapshot = { rooms: JSON.parse(JSON.stringify(state.rooms)), wallEntities: JSON.parse(JSON.stringify(state.wallEntities)), nextWallEntityId: state.nextWallEntityId, wallNodes: JSON.parse(JSON.stringify(state.wallNodes || {})), nextWallNodeId: state.nextWallNodeId }, previousNextRoomId = nextRoomId, originalIndex = state.rooms.findIndex((item) => item.id === room.id), newId = nextRoomId++, firstIsLarger = polygonArea(firstPath) >= polygonArea(secondPath);
    const originalPath = firstIsLarger ? firstPath : secondPath, newPath = firstIsLarger ? secondPath : firstPath;
    const originalRoom = buildPartitionRoom(room, room.id, room.name, originalPath, start.point, end.point), newRoomPart = buildPartitionRoom(room, newId, `Комната ${state.rooms.length + 1}`, newPath, start.point, end.point);
    state.rooms.splice(originalIndex, 1, originalRoom, newRoomPart);
    reconcileUnifiedWallModel();
    const errors = validatePlanGeometry();
    if (errors.length) { state.rooms = snapshot.rooms; state.wallEntities = snapshot.wallEntities; state.nextWallEntityId = snapshot.nextWallEntityId; state.wallNodes = snapshot.wallNodes; state.nextWallNodeId = snapshot.nextWallNodeId; nextRoomId = previousNextRoomId; reconcileUnifiedWallModel(); history.pop(); updateHistoryAvailability(); showValidationError(errors[0]); return false; }
    partitionMode = false; partitionDraft = null; lastValidationError = ''; state.activeRoomId = originalRoom.id;
    const dividerIndex = dividerWallIndex(originalRoom, start.point, end.point); state.selectedWall = Math.max(0, dividerIndex);
    syncPartitionControl(); renderDimensionControls(); render();
    if (dividerIndex >= 0) openGeometryEditor('wall', originalRoom, dividerIndex);
    return true;
  }

  function syncPartitionControl() {
    const button = $('split-room'), hasClosedRoom = state.rooms.some((room) => room.closed);
    button.disabled = !hasClosedRoom; button.classList.toggle('is-active', partitionMode); button.setAttribute('aria-pressed', String(partitionMode)); button.textContent = partitionMode ? 'Разделить · вкл' : 'Разделить';
  }

  function setPartitionMode(enabled) {
    if (enabled && !state.rooms.some((room) => room.closed)) { showValidationError('Сначала замкните контур помещения.'); return; }
    partitionMode = enabled; partitionDraft = null; cursorPoint = null;
    if (enabled) { panMode = false; canvasPan = null; $('drawing-hint').textContent = 'Нажмите на стену, где начнётся перегородка'; }
    else $('drawing-hint').textContent = 'Режим разделения выключен';
    syncPartitionControl(); render();
  }

  function handlePartitionPoint(point) {
    if (!partitionDraft) {
      const wall = closestWall(point);
      if (!wall || wall.gap > hitTolerance(32)) { $('drawing-hint').textContent = 'Начало перегородки должно быть на стене'; return; }
      const location = roomBoundaryLocation(wall.room, point); state.activeRoomId = wall.room.id; partitionDraft = { roomId: wall.room.id, start: location, preview: location.point, previewLocation: null };
      $('drawing-hint').textContent = 'Теперь нажмите на другую стену — между точками появится перегородка'; render(); return;
    }
    const room = state.rooms.find((item) => item.id === partitionDraft.roomId), location = roomBoundaryLocation(room, point);
    if (!location || location.gap > hitTolerance(32)) { $('drawing-hint').textContent = 'Конец перегородки тоже должен быть на стене этого же помещения'; return; }
    splitRoomWithDivider(room, partitionDraft.start, location);
  }

  function closestCorner(point) {
    let best = null;
    state.rooms.filter((room) => room.closed).forEach((room) => room.points.forEach((corner, index) => {
      const gap = distance(point, corner);
      if (!best || gap < best.gap) best = { room, index, gap };
    }));
    return best;
  }

  function updateWallsAroundNode(nodeId) {
    const affected = new Map();
    (state.wallNodes[nodeId]?.roomRefs || []).forEach((reference) => {
      const room = state.rooms.find((item) => item.id === reference.roomId); if (!room?.closed) return;
      if (!affected.has(room.id)) affected.set(room.id, { room, indices: new Set() });
      affected.get(room.id).indices.add(reference.pointIndex); affected.get(room.id).indices.add((reference.pointIndex - 1 + room.points.length) % room.points.length);
    });
    affected.forEach(({ room, indices }) => indices.forEach((index) => {
      const segment = roomSegments(room)[index], wall = room.walls[index]; if (!segment || !wall) return;
      const actual = Math.max(1, distance(segment.a, segment.b)), angle = Math.atan2(segment.b.y - segment.a.y, segment.b.x - segment.a.x);
      wall.actualLength = actual; wall.length = actual; wall.angle = angle; wall.sketchAngle = angle; wall.measurementLocked = true;
    }));
    reconcileUnifiedWallModel();
    affected.forEach(({ room }) => roomSegments(room).forEach((segment) => {
      const reference = wallReference(room, segment.index), wall = reference.wall; if (!wall) return;
      const available = Math.max(1, reference.end - reference.start);
      if (wall.doorEnabled) { wall.doorWidth = clamp(Number(wall.doorWidth) || 900, 1, Math.max(1, available - 1)); wall.doorOffset = clamp(Number(wall.doorOffset) || 0, 0, Math.max(0, available - wall.doorWidth)); }
      if (Array.isArray(wall.niches)) wall.niches.filter((niche) => niche.roomId === room.id).forEach((niche) => { niche.offset = clamp(Number(niche.offset) || 0, 0, distance(segment.a, segment.b)); });
    }));
    return [...affected.values()].map((item) => item.room);
  }

  function moveWallNode(nodeId, point) {
    const node = state.wallNodes[nodeId]; if (!node) return [];
    node.x = snap(point.x, 10); node.y = snap(point.y, 10);
    (node.roomRefs || []).forEach((reference) => { const room = state.rooms.find((item) => item.id === reference.roomId); if (room?.points[reference.pointIndex]) room.points[reference.pointIndex] = { x: node.x, y: node.y }; });
    return updateWallsAroundNode(nodeId);
  }

  function restoreCornerDragSnapshot(drag) {
    Object.assign(state, drag.snapshot.state); nextRoomId = drag.snapshot.nextRoomId; reconcileUnifiedWallModel();
    if (history.length > drag.historyLength) history.splice(drag.historyLength); updateHistoryAvailability();
  }

  function beginCornerDrag(event, corner, point) {
    const nodeId = corner.room.nodeIds?.[corner.index]; if (!nodeId || !state.wallNodes[nodeId]) return false;
    state.activeRoomId = corner.room.id; state.selectedWall = corner.index; geometryEdit = null;
    cornerDrag = { pointerId: event.pointerId, nodeId, roomId: corner.room.id, pointIndex: corner.index, origin: { ...point }, snapshot: historySnapshot(), historyLength: history.length, moved: false };
    svg.setPointerCapture(event.pointerId); $('drawing-hint').textContent = 'Перетащите угол. Длины соседних стен пересчитаются автоматически'; render(); event.preventDefault(); return true;
  }

  function updateCornerDrag(point) {
    if (!cornerDrag) return;
    if (!cornerDrag.moved && distance(point, cornerDrag.origin) < hitTolerance(4)) return;
    if (!cornerDrag.moved) { rememberState(); cornerDrag.moved = true; }
    moveWallNode(cornerDrag.nodeId, point); lastValidationError = ''; requestInteractiveRender();
  }

  function finishCornerDrag(event, cancelled = false) {
    const drag = cornerDrag; if (!drag || drag.pointerId !== event.pointerId) return false;
    if (svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId); cornerDrag = null;
    const room = state.rooms.find((item) => item.id === drag.roomId);
    if (!drag.moved && !cancelled) { if (room) openGeometryEditor('corner', room, drag.pointIndex); return true; }
    if (cancelled) { restoreCornerDragSnapshot(drag); $('drawing-hint').textContent = 'Перемещение угла отменено'; renderDimensionControls(); render(); return true; }
    const errors = validatePlanGeometry();
    if (errors.length) { restoreCornerDragSnapshot(drag); showValidationError(errors[0]); renderDimensionControls(); render(); return true; }
    lastValidationError = ''; $('dimension-status').classList.remove('is-error'); renderDimensionControls(); $('drawing-hint').textContent = 'Угол перемещён. Реальные длины соседних стен обновлены'; render(); return true;
  }

  function hitTolerance(pixels) {
    const rect = svg.getBoundingClientRect(), viewBox = svg.viewBox.baseVal;
    return rect.width ? pixels * viewBox.width / rect.width : 400;
  }

  function cornerHitTolerance(room, index) {
    const point = room.points[index];
    const previous = room.points[(index - 1 + room.points.length) % room.points.length];
    const next = room.points[(index + 1) % room.points.length];
    const shortestAdjacentWall = Math.min(distance(previous, point), distance(point, next));
    const worldPerPixel = Math.max(hitTolerance(1), .001);
    const shortestWallPixels = shortestAdjacentWall / worldPerPixel;
    return hitTolerance(clamp(shortestWallPixels * .22, 12, 30));
  }

  function cornerAngle(room, index) {
    const previousWall = room.walls[(index - 1 + room.walls.length) % room.walls.length], nextWall = room.walls[index];
    const previousRay = previousWall.angle + Math.PI, full = Math.PI * 2;
    const turn = signedArea(room.points) >= 0 ? previousRay - nextWall.angle : nextWall.angle - previousRay;
    return ((turn % full) + full) % full * 180 / Math.PI;
  }

  function setCornerAngle(room, index, degrees) {
    const previousWall = room.walls[(index - 1 + room.walls.length) % room.walls.length];
    const previousRay = previousWall.angle + Math.PI;
    const nextAngle = previousRay + (signedArea(room.points) >= 0 ? -1 : 1) * clamp(degrees, 1, 359) * Math.PI / 180;
    rotateWall(room, index, nextAngle);
  }

  function appendGeometryExtraWall(values = {}) {
    if (!geometryEdit || geometryEdit.type !== 'wall') return;
    const room = state.rooms.find((item) => item.id === geometryEdit.roomId);
    if (!room) return;
    const reference = wallReference(room, geometryEdit.index), wallLength = Math.max(1, reference.end - reference.start);
    const row = document.createElement('div'); row.className = 'geometry-extra-wall-row';
    const length = clamp(values.length || values.depth || 600, 100, 5000), thickness = clamp(values.thickness || defaultInteriorWallThickness, 40, 600), offset = clamp(values.offset || 0, 0, wallLength);
    row.innerHTML = `<label>От начала стены, мм<input data-geometry-extra-field="offset" type="number" min="0" max="${Math.round(wallLength)}" step="1" inputmode="numeric" value="${Math.round(offset)}"></label><label>Длина стены, мм<input data-geometry-extra-field="length" type="number" min="100" max="5000" step="1" inputmode="numeric" value="${Math.round(length)}"></label><label>Ширина, мм<input data-geometry-extra-field="thickness" type="number" min="40" max="600" step="1" inputmode="numeric" value="${Math.round(thickness)}"></label><button type="button" data-remove-geometry-extra-wall>Удалить</button>`;
    $('geometry-extra-wall-list').append(row);
  }

  function openGeometryEditor(type, room, index) {
    geometryEdit = { type, roomId: room.id, index };
    state.activeRoomId = room.id; state.selectedWall = index;
    const isWall = type === 'wall', input = $('geometry-editor-value');
    $('geometry-editor-kicker').textContent = `${room.name} · ${isWall ? `стена ${index + 1}` : `угол ${index + 1}`}`;
    $('geometry-editor-title').textContent = isWall ? 'Введите длину стены' : 'Введите градусы угла';
    $('geometry-editor-label').textContent = isWall ? 'Длина, мм' : 'Угол, °';
    input.min = '1';
    if (isWall) input.removeAttribute('max'); else input.max = '359';
    input.value = String(Math.round(isWall ? room.walls[index].length : cornerAngle(room, index)));
    $('geometry-door-settings').hidden = !isWall; $('geometry-extra-walls').hidden = !isWall; $('geometry-extra-wall-list').replaceChildren();
    if (isWall) {
      const reference = wallReference(room, index), sharedWall = reference.wall;
      const wallLength = Math.max(1, reference.end - reference.start), maxDoorWidth = Math.max(1, wallLength - 1);
      const doorWidth = clamp(sharedWall?.doorWidth || Math.min(900, maxDoorWidth), 1, maxDoorWidth), maxDoorOffset = Math.max(0, wallLength - doorWidth);
      const storedOffset = clamp(sharedWall?.doorOffset || 0, 0, maxDoorOffset), displayOffset = reference.interior && !reference.ownsSharedWall ? maxDoorOffset - storedOffset : storedOffset;
      $('geometry-door-enabled').checked = Boolean(sharedWall?.doorEnabled);
      $('geometry-door-options').hidden = !sharedWall?.doorEnabled;
      $('geometry-door-width').max = String(Math.round(maxDoorWidth)); $('geometry-door-width').value = String(Math.round(doorWidth));
      $('geometry-door-offset').max = String(Math.round(maxDoorOffset)); $('geometry-door-offset').value = String(Math.round(displayOffset));
      const doorHinge = displayDoorValue(reference, sharedWall?.doorHinge || 'start', 'hinge'), doorSwing = displayDoorValue(reference, sharedWall?.doorSwing || 'inside'), jointMode = displayDoorValue(reference, storedDoorMode(sharedWall)), jointOffsetCm = (reference.interior && !reference.ownsSharedWall ? -1 : 1) * (Number(sharedWall?.doorJointOffset) || doorPresetOffset(storedDoorMode(sharedWall))) / 10;
      $('geometry-door-hinge').value = doorHinge; $('geometry-door-swing').value = doorSwing; $('geometry-door-joint-mode').value = jointMode; $('geometry-door-joint-offset').value = String(Number(jointOffsetCm.toFixed(1))); $('geometry-door-joint-custom').hidden = jointMode !== 'custom';
      if (!Array.isArray(sharedWall.niches)) sharedWall.niches = [];
      sharedWall.niches.filter((niche) => niche.roomId === room.id).forEach(appendGeometryExtraWall);
    }
    renderDimensionControls(); render();
    if (!$('geometry-editor').open) $('geometry-editor').showModal();
    requestAnimationFrame(() => { input.focus(); input.select(); });
  }

  function closeGeometryEditor() {
    if ($('geometry-editor').open) $('geometry-editor').close();
    geometryEdit = null; render();
  }

  function applyGeometryEditor() {
    if (!geometryEdit) return;
    const room = state.rooms.find((item) => item.id === geometryEdit.roomId), value = Number.parseFloat($('geometry-editor-value').value);
    if (!room || !Number.isFinite(value)) return;
    rememberState();
    const applied = attemptPlanMutation(() => { if (geometryEdit.type === 'wall') {
      resizeWall(room, geometryEdit.index, value);
      const reference = wallReference(room, geometryEdit.index), sharedWall = reference.wall;
      const wallLength = Math.max(1, reference.end - reference.start), maxDoorWidth = Math.max(1, wallLength - 1);
      const doorWidth = clamp(Number.parseFloat($('geometry-door-width').value) || Math.min(900, maxDoorWidth), 1, maxDoorWidth), maxDoorOffset = Math.max(0, wallLength - doorWidth);
      const displayOffset = clamp(Number.parseFloat($('geometry-door-offset').value) || 0, 0, maxDoorOffset);
      sharedWall.doorEnabled = $('geometry-door-enabled').checked; sharedWall.doorWidth = doorWidth;
      sharedWall.doorOffset = reference.interior && !reference.ownsSharedWall ? maxDoorOffset - displayOffset : displayOffset;
      const reverseReference = reference.interior && !reference.ownsSharedWall, displayJointMode = $('geometry-door-joint-mode').value;
      sharedWall.doorHinge = reverseReference ? oppositeHinge($('geometry-door-hinge').value) : $('geometry-door-hinge').value;
      sharedWall.doorSwing = reverseReference ? oppositeSide($('geometry-door-swing').value) : $('geometry-door-swing').value;
      sharedWall.doorJointMode = reverseReference ? oppositeSide(displayJointMode) : displayJointMode;
      const displayJointOffset = displayJointMode === 'custom' ? clamp(Number.parseFloat($('geometry-door-joint-offset').value) || 0, -100, 100) * 10 : doorPresetOffset(displayJointMode);
      sharedWall.doorJointOffset = reverseReference ? -displayJointOffset : displayJointOffset;
      if (!Array.isArray(sharedWall.niches)) sharedWall.niches = [];
      const otherRoomWalls = sharedWall.niches.filter((niche) => niche.roomId !== room.id);
      const editedWalls = [...$('geometry-extra-wall-list').querySelectorAll('.geometry-extra-wall-row')].map((row) => ({
        roomId: room.id,
        length: clamp(Number.parseFloat(row.querySelector('[data-geometry-extra-field="length"]').value) || 600, 100, 5000),
        thickness: clamp(Number.parseFloat(row.querySelector('[data-geometry-extra-field="thickness"]').value) || defaultInteriorWallThickness, 40, 600),
        offset: clamp(Number.parseFloat(row.querySelector('[data-geometry-extra-field="offset"]').value) || 0, 0, wallLength),
      }));
      sharedWall.niches = [...otherRoomWalls, ...editedWalls];
    } else setCornerAngle(room, geometryEdit.index, value); });
    if (!applied) { renderDimensionControls(); render(); return; }
    renderDimensionControls(); closeGeometryEditor();
  }

  function guidedSketchPoint(point, room = activeRoom()) {
    const gridPoint = { x: snap(point.x), y: snap(point.y) };
    if (room.closed || !room.points.length) return gridPoint;
    if (!angleSnapEnabled) return gridPoint;
    const last = room.points.at(-1), dx = gridPoint.x - last.x, dy = gridPoint.y - last.y, length = Math.hypot(dx, dy);
    if (length < 1) return gridPoint;
    const step = Math.PI / 4, angle = Math.round(Math.atan2(dy, dx) / step) * step;
    return { x: last.x + Math.cos(angle) * length, y: last.y + Math.sin(angle) * length };
  }

  function syncAngleSnapControl() {
    $('snap-angle').classList.toggle('is-active', angleSnapEnabled);
    $('snap-angle').setAttribute('aria-pressed', String(angleSnapEnabled));
    $('snap-angle').textContent = `Привязка 45° · ${angleSnapEnabled ? 'вкл' : 'выкл'}`;
  }

  function addSketchPoint(point) {
    const room = activeRoom(); if (room.closed) return;
    if (room.points.length >= 3 && distance(point, room.points[0]) <= hitTolerance(22)) {
      rememberState(); if (finishRoom(room)) $('drawing-hint').textContent = 'Контур замкнут'; renderDimensionControls(); render(); return;
    }
    const snapped = guidedSketchPoint(point, room);
    if (!room.points.length || distance(snapped, room.points.at(-1)) > 80) {
      rememberState(); room.points.push(snapped);
      if (room.points.length >= 2) $('drawing-hint').textContent = 'Ведите следующую стену — рядом с формируемым углом показано его значение';
    }
    render();
  }

  function handlePlanPoint(point) {
    if (state.currentStep === 1 || state.currentStep === 2) {
      if (state.currentStep === 1 && partitionMode) { handlePartitionPoint(point); return; }
      const corner = closestCorner(point), wall = closestWall(point);
      const wallTolerance = hitTolerance(28);
      const wallCenter = wall && wall.gap <= wallTolerance && wall.t >= .22 && wall.t <= .78;
      if (wallCenter) { openGeometryEditor('wall', wall.room, wall.segment.index); return; }
      if (corner && corner.gap <= cornerHitTolerance(corner.room, corner.index)) { openGeometryEditor('corner', corner.room, corner.index); return; }
      if (wall && wall.gap <= wallTolerance) { openGeometryEditor('wall', wall.room, wall.segment.index); return; }
      if (state.currentStep === 1) addSketchPoint(point);
    }
  }

  function startCanvasPan(event) {
    const viewBox = svg.viewBox.baseVal, rect = svg.getBoundingClientRect();
    if (zoomAnimationFrame) cancelAnimationFrame(zoomAnimationFrame); zoomAnimationFrame = null; zoomTargetScale = zoomScale;
    canvasPan = { pointerId: event.pointerId, clientX: event.clientX, clientY: event.clientY, center: { x: viewBox.x + viewBox.width / 2, y: viewBox.y + viewBox.height / 2 }, width: viewBox.width, height: viewBox.height, screenWidth: Math.max(1, rect.width), screenHeight: Math.max(1, rect.height) };
    patternDrag = null; touchDraft = null; measurement = measureMode ? measurement : null;
    svg.setPointerCapture(event.pointerId); $('drawing-hint').textContent = 'Рука включена — двигайте весь чертёж'; event.preventDefault(); event.stopPropagation();
  }

  function touchPair() {
    const points = [...activeTouches.values()].slice(0, 2);
    if (points.length < 2) return null;
    return { clientX: (points[0].clientX + points[1].clientX) / 2, clientY: (points[0].clientY + points[1].clientY) / 2, distance: Math.hypot(points[1].clientX - points[0].clientX, points[1].clientY - points[0].clientY) };
  }

  function beginPinchGesture() {
    const pair = touchPair(); if (!pair) return;
    if (cornerDrag) finishCornerDrag({ pointerId: cornerDrag.pointerId }, true);
    if (zoomAnimationFrame) cancelAnimationFrame(zoomAnimationFrame); zoomAnimationFrame = null;
    const viewBox = svg.viewBox.baseVal, rect = svg.getBoundingClientRect();
    const ratioX = clamp((pair.clientX - rect.left) / Math.max(1, rect.width), 0, 1), ratioY = clamp((pair.clientY - rect.top) / Math.max(1, rect.height), 0, 1);
    pinchGesture = { distance: Math.max(1, pair.distance), scale: zoomScale, width: viewBox.width, height: viewBox.height, anchor: { x: viewBox.x + ratioX * viewBox.width, y: viewBox.y + ratioY * viewBox.height } };
    patternDrag = null; canvasPan = null; touchDraft = null; if (measurement?.pointerId != null) measurement = null;
    $('drawing-hint').textContent = 'Два пальца: двигайте или меняйте масштаб';
  }

  function updatePinchGesture() {
    const pair = touchPair(); if (!pair || !pinchGesture) return;
    const rect = svg.getBoundingClientRect(), nextScale = clamp(pinchGesture.scale * pair.distance / pinchGesture.distance, 1, 8);
    const scaleRatio = pinchGesture.scale / nextScale, width = pinchGesture.width * scaleRatio, height = pinchGesture.height * scaleRatio;
    const ratioX = clamp((pair.clientX - rect.left) / Math.max(1, rect.width), 0, 1), ratioY = clamp((pair.clientY - rect.top) / Math.max(1, rect.height), 0, 1);
    zoomScale = nextScale; zoomTargetScale = nextScale;
    zoomCenter = { x: pinchGesture.anchor.x - ratioX * width + width / 2, y: pinchGesture.anchor.y - ratioY * height + height / 2 };
    zoomTargetCenter = { ...zoomCenter }; renderViewport();
  }

  svg.addEventListener('pointerenter', () => { pointerOverCanvas = true; });
  svg.addEventListener('pointerleave', () => { pointerOverCanvas = false; });
  svg.addEventListener('pointerdown', (event) => {
    if (event.pointerType === 'touch') {
      activeTouches.set(event.pointerId, { clientX: event.clientX, clientY: event.clientY });
      svg.setPointerCapture(event.pointerId);
      if (activeTouches.size >= 2) { beginPinchGesture(); event.preventDefault(); event.stopPropagation(); return; }
    }
    const point = svgCoordinates(event);
    if (panMode || spacePanActive || event.button === 1) { startCanvasPan(event); return; }
    if (state.currentStep === 1 && partitionMode) { handlePartitionPoint(point); event.preventDefault(); return; }
    if (state.currentStep === 1 || state.currentStep === 2) {
      if (state.currentStep === 2) { const corner = closestCorner(point); if (corner && corner.gap <= cornerHitTolerance(corner.room, corner.index) && beginCornerDrag(event, corner, point)) return; }
      if (event.pointerType === 'touch') {
        touchDraft = { pointerId: event.pointerId, point };
        cursorPoint = state.currentStep === 1 ? guidedSketchPoint(point) : point;
        svg.setPointerCapture(event.pointerId); render(); return;
      }
      handlePlanPoint(point); return;
    }
    if (state.currentStep === 3) {
      const room = measureMode ? measurementRoomAtPoint(point) : roomAtPoint(point);
      if (!room) return;
      if (layoutStartMode) { setLayoutStart(point, room); event.preventDefault(); return; }
      if (state.activeRoomId !== room.id) invalidateLayoutOptimization(); state.activeRoomId = room.id; state.selectedWall = 0; syncPatternControls();
      if (measureMode) {
        const snapped = snapMeasurementStart(point, room), start = snapped.point; measurement = { pointerId: event.pointerId, roomId: room.id, wallIndex: snapped.segment?.index ?? null, wallSegment: snapped.segment, start, end: start };
        svg.setPointerCapture(event.pointerId); $('drawing-hint').textContent = 'Ведите линейку строго поперёк стены'; render(); return;
      }
      render();
      patternDrag = { pointerId: event.pointerId, roomId: room.id, point, historyRemembered: false, offsets: layoutRooms().map((item) => ({ roomId: item.id, x: item.offsetX, y: item.offsetY, startX: item.startX, startY: item.startY })) };
      svg.setPointerCapture(event.pointerId);
    }
  }, true);
  svg.addEventListener('pointermove', (event) => {
    if (event.pointerType === 'touch' && activeTouches.has(event.pointerId)) {
      activeTouches.set(event.pointerId, { clientX: event.clientX, clientY: event.clientY });
      if (pinchGesture && activeTouches.size >= 2) { updatePinchGesture(); event.preventDefault(); return; }
    }
    const point = svgCoordinates(event);
    if (canvasPan?.pointerId === event.pointerId) {
      zoomCenter = { x: canvasPan.center.x - (event.clientX - canvasPan.clientX) * canvasPan.width / canvasPan.screenWidth, y: canvasPan.center.y - (event.clientY - canvasPan.clientY) * canvasPan.height / canvasPan.screenHeight };
      zoomTargetCenter = { ...zoomCenter }; renderViewport(); event.preventDefault(); return;
    }
    if (cornerDrag?.pointerId === event.pointerId) { updateCornerDrag(point); event.preventDefault(); return; }
    if (touchDraft && touchDraft.pointerId === event.pointerId) { touchDraft.point = point; cursorPoint = state.currentStep === 1 ? guidedSketchPoint(point) : point; if (state.currentStep === 1) $('drawing-hint').textContent = 'Ведите палец к следующей точке'; requestInteractiveRender(); return; }
    if (measurement?.pointerId === event.pointerId) { measurement.end = constrainMeasurementEnd(measurement.start, point, measurement.wallSegment); requestInteractiveRender(); return; }
    if (state.currentStep === 1 && partitionMode && partitionDraft) {
      const room = state.rooms.find((item) => item.id === partitionDraft.roomId), location = roomBoundaryLocation(room, point), snapped = location && location.gap <= hitTolerance(32);
      partitionDraft.previewLocation = snapped ? location : null; partitionDraft.preview = snapped ? location.point : point;
      $('drawing-hint').textContent = snapped ? 'Нажмите на стену, чтобы создать два помещения' : 'Подведите линию к другой стене';
      requestInteractiveRender(); return;
    }
    cursorPoint = state.currentStep === 1 ? guidedSketchPoint(point) : { x: snap(point.x), y: snap(point.y) };
    if (state.currentStep === 1) $('drawing-hint').textContent = 'Ставьте точки. Для завершения нажмите на первую точку';
    if (patternDrag && patternDrag.pointerId === event.pointerId) { const dx = point.x - patternDrag.point.x, dy = point.y - patternDrag.point.y; if (!patternDrag.historyRemembered && Math.hypot(dx, dy) > 1) { rememberState(); patternDrag.historyRemembered = true; invalidateLayoutOptimization(); } patternDrag.offsets.forEach((offset) => { const room = state.rooms.find((item) => item.id === offset.roomId); if (room) { room.offsetX = offset.x + dx; room.offsetY = offset.y + dy; if (Number.isFinite(offset.startX) && Number.isFinite(offset.startY)) { room.startX = offset.startX + dx; room.startY = offset.startY + dy; } } }); requestInteractiveRender(); return; }
    if (state.currentStep === 1 && activeRoom().points.length && !activeRoom().closed) requestInteractiveRender();
  }, true);
  const stopPointer = (event, cancelled = false) => {
    if (finishCornerDrag(event, cancelled)) return;
    if (canvasPan?.pointerId === event.pointerId) {
      if (svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId);
      canvasPan = null; $('drawing-hint').textContent = cancelled ? 'Перемещение отменено' : 'План перемещён. Кнопка «Весь план» вернёт исходный вид'; return;
    }
    if (touchDraft && touchDraft.pointerId === event.pointerId) {
      const point = touchDraft.point; touchDraft = null;
      if (svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId);
      if (!cancelled) handlePlanPoint(point); return;
    }
    if (measurement?.pointerId === event.pointerId) {
      if (svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId);
      measurement.pointerId = null; $('drawing-hint').textContent = cancelled ? 'Измерение отменено' : `Расстояние от стены: ${formatMeasurement(distance(measurement.start, measurement.end))}`; render(); return;
    }
    if (patternDrag?.pointerId === event.pointerId && svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId);
    if (patternDrag?.pointerId === event.pointerId) patternDrag = null;
  };
  const finishPointer = (event, cancelled = false) => {
    if (event.pointerType === 'touch') {
      activeTouches.delete(event.pointerId);
      if (pinchGesture) {
        if (svg.hasPointerCapture(event.pointerId)) svg.releasePointerCapture(event.pointerId);
        if (activeTouches.size < 2) { pinchGesture = null; $('drawing-hint').textContent = 'Жест завершён'; }
        return;
      }
    }
    stopPointer(event, cancelled);
  };
  svg.addEventListener('pointerup', (event) => finishPointer(event)); svg.addEventListener('pointercancel', (event) => finishPointer(event, true));
  svg.addEventListener('wheel', (event) => {
    event.preventDefault();
    const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? 100 : 1;
    const deltaX = event.deltaX * unit, deltaY = event.deltaY * unit;
    if (event.ctrlKey || event.metaKey) {
      const delta = clamp(deltaY, -120, 120);
      setZoomTarget(zoomTargetScale * Math.exp(-delta * .008), svgCoordinates(event));
      return;
    }
    if (zoomAnimationFrame) cancelAnimationFrame(zoomAnimationFrame); zoomAnimationFrame = null;
    const bounds = displayedBounds(), rect = svg.getBoundingClientRect(), center = { x: (bounds.minX + bounds.maxX) / 2, y: (bounds.minY + bounds.maxY) / 2 };
    const horizontalDelta = event.shiftKey && Math.abs(deltaX) < 1 ? deltaY : deltaX, verticalDelta = event.shiftKey && Math.abs(deltaX) < 1 ? 0 : deltaY;
    zoomCenter = { x: center.x + horizontalDelta * (bounds.maxX - bounds.minX) / Math.max(1, rect.width), y: center.y + verticalDelta * (bounds.maxY - bounds.minY) / Math.max(1, rect.height) };
    zoomTargetCenter = { ...zoomCenter }; zoomTargetScale = zoomScale; renderViewport();
  }, { passive: false });
  svg.addEventListener('gesturestart', (event) => {
    event.preventDefault();
    if (zoomAnimationFrame) cancelAnimationFrame(zoomAnimationFrame); zoomAnimationFrame = null;
    const viewBox = svg.viewBox.baseVal, rect = svg.getBoundingClientRect(), ratioX = clamp((event.clientX - rect.left) / Math.max(1, rect.width), 0, 1), ratioY = clamp((event.clientY - rect.top) / Math.max(1, rect.height), 0, 1);
    safariGesture = { scale: zoomScale, width: viewBox.width, height: viewBox.height, anchor: { x: viewBox.x + ratioX * viewBox.width, y: viewBox.y + ratioY * viewBox.height } };
  }, { passive: false });
  svg.addEventListener('gesturechange', (event) => {
    if (!safariGesture) return; event.preventDefault();
    const rect = svg.getBoundingClientRect(), nextScale = clamp(safariGesture.scale * event.scale, 1, 8), ratio = safariGesture.scale / nextScale;
    const width = safariGesture.width * ratio, height = safariGesture.height * ratio, ratioX = clamp((event.clientX - rect.left) / Math.max(1, rect.width), 0, 1), ratioY = clamp((event.clientY - rect.top) / Math.max(1, rect.height), 0, 1);
    zoomScale = nextScale; zoomTargetScale = nextScale; zoomCenter = { x: safariGesture.anchor.x - ratioX * width + width / 2, y: safariGesture.anchor.y - ratioY * height + height / 2 }; zoomTargetCenter = { ...zoomCenter }; renderViewport();
  }, { passive: false });
  svg.addEventListener('gestureend', () => { safariGesture = null; });

  document.querySelectorAll('[data-step],[data-next-step]').forEach((button) => button.addEventListener('click', () => {
    const requestedStep = Number(button.dataset.nextStep || button.dataset.step); goToStep(requestedStep); if (state.currentStep === requestedStep) { mobileWizardTarget = 'plan'; scrollMobileWizard('plan'); }
  }));
  $('mobile-wizard-prev').addEventListener('click', undoAction);
  $('mobile-wizard-next').addEventListener('click', redoAction);
  $('mobile-wizard-focus').addEventListener('click', () => scrollMobileWizard(mobileWizardTarget === 'plan' ? 'controls' : 'plan'));
  ['sketch-room-tabs', 'measure-room-tabs', 'pattern-room-tabs'].forEach((id) => $(id).addEventListener('click', (event) => { const button = event.target.closest('[data-room-id]'); if (!button) return; state.activeRoomId = Number(button.dataset.roomId); state.selectedWall = 0; invalidateLayoutOptimization(); syncPatternControls(); renderDimensionControls(); render(); }));
  $('room-name').addEventListener('input', (event) => { rememberControlInput(); activeRoom().name = event.target.value.trim() || 'Помещение'; render(); });
  $('room-name').addEventListener('change', finishControlInput);
  const addNewRoom = () => { rememberState(); partitionMode = false; partitionDraft = null; const room = newRoom(nextRoomId++, `Комната ${state.rooms.length + 1}`); state.rooms.push(room); state.activeRoomId = room.id; $('room-name').value = room.name; render(); };
  $('new-room').addEventListener('click', addNewRoom);
  $('new-room-canvas').addEventListener('click', addNewRoom);
  $('split-room').addEventListener('click', () => setPartitionMode(!partitionMode));
  $('undo-point').addEventListener('click', removeLastPoint);
  $('run-plan-audit').addEventListener('click', () => {
    const report = runPlanAudit({ focusFirst: true });
    if (!report.errors.length) $('drawing-hint').textContent = report.warnings.length ? 'План готов. Проверьте предупреждения перед раскладкой' : 'План прошёл проверку. Можно выбирать раскладку';
  });
  $('plan-audit-list').addEventListener('click', (event) => {
    const button = event.target.closest('[data-audit-index]'); if (!button) return;
    const items = [...lastPlanAudit.errors, ...lastPlanAudit.warnings], issue = items[Number(button.dataset.auditIndex)], isError = lastPlanAudit.errors.includes(issue); focusAuditIssue(issue); if (isError) showValidationError(issue.message);
  });
  document.addEventListener('keydown', (event) => {
    const target = event.target;
    const editing = target.matches('input, textarea, select, [contenteditable="true"]');
    if (!editing && (event.metaKey || event.ctrlKey) && !event.shiftKey && event.key.toLowerCase() === 'z') { event.preventDefault(); undoAction(); return; }
    if (!editing && ((event.metaKey || event.ctrlKey) && event.shiftKey && event.key.toLowerCase() === 'z' || event.ctrlKey && !event.metaKey && event.key.toLowerCase() === 'y')) { event.preventDefault(); redoAction(); return; }
    if (event.code === 'Space' && pointerOverCanvas && !target.matches('input, textarea, button, [contenteditable="true"]')) {
      event.preventDefault(); spacePanActive = true; svg.classList.add('is-temporary-pan'); return;
    }
    if (event.key !== 'Backspace' || state.currentStep !== 1 || target.matches('input, textarea, [contenteditable="true"]')) return;
    event.preventDefault(); removeLastPoint();
  });
  document.addEventListener('keyup', (event) => {
    if (event.code !== 'Space') return;
    spacePanActive = false; svg.classList.remove('is-temporary-pan');
  });
  $('delete-room').addEventListener('click', () => { rememberState(); if (state.rooms.length === 1) { state.rooms[0] = newRoom(1, 'Комната 1'); state.activeRoomId = 1; } else { state.rooms = state.rooms.filter((room) => room.id !== state.activeRoomId); state.activeRoomId = state.rooms[0].id; } render(); });
  $('load-sketch-example').addEventListener('click', () => {
    rememberState();
    state.wallEntities = {}; state.nextWallEntityId = 1; state.wallNodes = {}; state.nextWallNodeId = 1;
    const room1 = newRoom(1, 'Гостиная'); room1.points = [{ x: 900, y: 900 }, { x: 5200, y: 900 }, { x: 5200, y: 3900 }, { x: 900, y: 3900 }]; room1.closed = true; initializeWalls(room1);
    const room2 = newRoom(2, 'Спальня'); room2.points = [{ x: 5200, y: 900 }, { x: 8500, y: 900 }, { x: 8500, y: 3900 }, { x: 5200, y: 3900 }]; room2.closed = true; initializeWalls(room2); if (!state.continuousLayout) room2.pattern = 'half';
    const room3 = newRoom(3, 'Коридор'); room3.points = [{ x: 900, y: 3900 }, { x: 5600, y: 3900 }, { x: 5600, y: 5700 }, { x: 900, y: 5700 }]; room3.closed = true; initializeWalls(room3); if (!state.continuousLayout) room3.pattern = 'third';
    state.rooms = [room1, room2, room3]; state.activeRoomId = 1; if (state.continuousLayout) syncContinuousLayout(room1); nextRoomId = 4; renderDimensionControls(); syncPatternControls(); render();
  });
  $('dimension-wall-list').addEventListener('click', (event) => {
    const addButton = event.target.closest('[data-add-niche]'), removeButton = event.target.closest('[data-remove-niche]'), room = activeRoom();
    if (addButton) {
      const index = Number(addButton.dataset.addNiche), reference = wallReference(room, index), wall = reference.wall;
      if (!Number.isInteger(index) || !wall) return;
      rememberState(); if (!Array.isArray(wall.niches)) wall.niches = [];
      const wallLength = Math.max(1, distance(room.points[index], room.points[(index + 1) % room.points.length]));
      wall.niches.push({ roomId: room.id, length: 600, thickness: defaultInteriorWallThickness, offset: wallLength / 2 });
      state.selectedWall = index; renderDimensionControls(); render(); return;
    }
    if (removeButton) {
      const index = Number(removeButton.dataset.wallIndex), nicheIndex = Number(removeButton.dataset.removeNiche), reference = wallReference(room, index), wall = reference.wall;
      if (!Number.isInteger(index) || !Number.isInteger(nicheIndex) || !Array.isArray(wall?.niches) || !wall.niches[nicheIndex]) return;
      rememberState(); wall.niches.splice(nicheIndex, 1); state.selectedWall = index; renderDimensionControls(); render(); return;
    }
    const index = Number(event.target.dataset.selectWall); if (!Number.isInteger(index)) return; state.selectedWall = index; renderDimensionControls(); render();
  });
  $('dimension-wall-list').addEventListener('input', (event) => {
    const index = Number(event.target.dataset.wallIndex), field = event.target.dataset.wallField, nicheField = event.target.dataset.nicheField, nicheIndex = Number(event.target.dataset.nicheIndex), room = activeRoom();
    if (!Number.isInteger(index) || (!field && !nicheField) || !room.walls[index]) return;
    if (!dimensionInputHistory) { rememberState(); dimensionInputHistory = true; }
    const reference = wallReference(room, index), sharedWall = reference.wall;
    if (nicheField && Number.isInteger(nicheIndex) && Array.isArray(sharedWall?.niches) && sharedWall.niches[nicheIndex]) {
      const value = Number.parseFloat(event.target.value); if (!Number.isFinite(value)) return;
      const niche = sharedWall.niches[nicheIndex], wallLength = Math.max(1, distance(room.points[index], room.points[(index + 1) % room.points.length]));
      const applied = attemptPlanMutation(() => { if (nicheField === 'length') niche.length = clamp(value, 100, 5000);
      else if (nicheField === 'thickness') niche.thickness = clamp(value, 40, 600);
      else if (nicheField === 'offset') niche.offset = clamp(value, 0, wallLength); });
      state.selectedWall = index; if (!applied) renderDimensionControls(); render(); return;
    }
    if (field === 'doorEnabled') {
      const applied = attemptPlanMutation(() => { if (sharedWall) sharedWall.doorEnabled = event.target.checked; });
      if (!applied) { renderDimensionControls(); render(); return; }
      const settings = event.target.closest('.interior-wall-settings');
      settings?.querySelectorAll('[data-door-options]:not([data-door-custom])').forEach((label) => { label.hidden = !event.target.checked; });
      const custom = settings?.querySelector('[data-door-custom]'); if (custom) custom.hidden = !event.target.checked || storedDoorMode(sharedWall) !== 'custom';
      state.selectedWall = index; render(); return;
    }
    if (sharedWall && field === 'doorHinge') { attemptPlanMutation(() => { sharedWall.doorHinge = reference.interior && !reference.ownsSharedWall ? oppositeHinge(event.target.value) : event.target.value; }); state.selectedWall = index; render(); return; }
    if (sharedWall && field === 'doorSwing') { attemptPlanMutation(() => { sharedWall.doorSwing = reference.interior && !reference.ownsSharedWall ? oppositeSide(event.target.value) : event.target.value; }); state.selectedWall = index; render(); return; }
    if (sharedWall && field === 'doorJointMode') {
      const displayMode = event.target.value, storedMode = reference.interior && !reference.ownsSharedWall ? oppositeSide(displayMode) : displayMode, displayOffset = displayMode === 'custom' ? (reference.interior && !reference.ownsSharedWall ? -1 : 1) * (Number(sharedWall.doorJointOffset) || 0) : doorPresetOffset(displayMode);
      attemptPlanMutation(() => { sharedWall.doorJointMode = storedMode; sharedWall.doorJointOffset = reference.interior && !reference.ownsSharedWall ? -displayOffset : displayOffset; }); state.selectedWall = index; renderDimensionControls(); render(); return;
    }
    const value = Number.parseFloat(event.target.value);
    if (!Number.isFinite(value)) return;
    const applied = attemptPlanMutation(() => { if (field === 'length' && event.target.dataset.geometryField === 'true') resizeWall(room, index, value);
    else if (field === 'angle' && event.target.dataset.geometryField === 'true') rotateWall(room, index, value * Math.PI / 180);
    else if (reference.interior && field === 'thickness') sharedWall.thickness = clamp(value, 40, 600);
    else if (sharedWall && field === 'doorWidth') {
      const sharedLength = reference.end - reference.start, maxWidth = Math.max(1, sharedLength - 1), oldWidth = clamp(sharedWall.doorWidth || Math.min(900, maxWidth), 1, maxWidth), oldMax = Math.max(0, sharedLength - oldWidth), storedOffset = clamp(sharedWall.doorOffset || 0, 0, oldMax), displayOffset = reference.interior && !reference.ownsSharedWall ? oldMax - storedOffset : storedOffset;
      sharedWall.doorWidth = clamp(value, 1, maxWidth); const maxOffset = Math.max(0, sharedLength - sharedWall.doorWidth), nextDisplayOffset = clamp(displayOffset, 0, maxOffset); sharedWall.doorOffset = reference.interior && !reference.ownsSharedWall ? maxOffset - nextDisplayOffset : nextDisplayOffset;
    }
    else if (sharedWall && field === 'doorOffset') { const sharedLength = reference.end - reference.start, maxOffset = Math.max(0, sharedLength - (sharedWall.doorWidth || 900)), displayOffset = clamp(value, 0, maxOffset); sharedWall.doorOffset = reference.interior && !reference.ownsSharedWall ? maxOffset - displayOffset : displayOffset; }
    else if (sharedWall && field === 'doorJointOffset') { const displayOffset = clamp(value, -100, 100) * 10; sharedWall.doorJointMode = 'custom'; sharedWall.doorJointOffset = reference.interior && !reference.ownsSharedWall ? -displayOffset : displayOffset; } });
    state.selectedWall = index; if (!applied) { render(); return; } updateDimensionStatus(activeRoom()); render();
  });
  $('dimension-wall-list').addEventListener('change', (event) => { dimensionInputHistory = false; if (event.target.dataset.wallField !== 'doorEnabled') renderDimensionControls(); });
  $('geometry-editor-form').addEventListener('submit', (event) => { event.preventDefault(); applyGeometryEditor(); });
  $('geometry-door-enabled').addEventListener('change', (event) => { $('geometry-door-options').hidden = !event.target.checked; });
  $('geometry-door-joint-mode').addEventListener('change', (event) => { const custom = event.target.value === 'custom'; $('geometry-door-joint-custom').hidden = !custom; if (!custom) $('geometry-door-joint-offset').value = String(doorPresetOffset(event.target.value) / 10); });
  $('geometry-add-extra-wall').addEventListener('click', () => appendGeometryExtraWall());
  $('geometry-extra-wall-list').addEventListener('click', (event) => { if (event.target.closest('[data-remove-geometry-extra-wall]')) event.target.closest('.geometry-extra-wall-row')?.remove(); });
  $('geometry-editor-close').addEventListener('click', closeGeometryEditor);
  $('geometry-editor-cancel').addEventListener('click', closeGeometryEditor);
  $('geometry-editor').addEventListener('cancel', (event) => { event.preventDefault(); closeGeometryEditor(); });
  $('undo-action').addEventListener('click', undoAction);
  $('redo-action').addEventListener('click', redoAction);
  $('canvas-undo-action').addEventListener('click', undoAction);
  $('canvas-redo-action').addEventListener('click', redoAction);
  $('export-project').addEventListener('click', exportProjectFile);
  $('share-project').addEventListener('click', async () => {
    const button = $('share-project'), label = button.textContent; button.disabled = true; button.textContent = 'Создаю ссылку…';
    try {
      const link = await createProjectShareLink();
      autosaveStatus(link.length > 30000 ? 'Ссылка скопирована · она получилась длинной' : 'Ссылка на проект скопирована');
    } catch (error) { autosaveStatus(error?.message || 'Не удалось создать ссылку', 'error'); }
    finally { button.disabled = false; button.textContent = label; }
  });
  $('import-project').addEventListener('click', () => { $('import-project-file').value = ''; $('import-project-file').click(); });
  $('import-project-file').addEventListener('change', async (event) => {
    try { await importProjectFile(event.target.files?.[0]); }
    catch (error) { autosaveStatus(error?.message || 'Не удалось открыть проект', 'error'); }
    finally { event.target.value = ''; }
  });
  $('zoom-in').addEventListener('click', () => setZoomTarget(zoomTargetScale * 1.25));
  $('zoom-out').addEventListener('click', () => setZoomTarget(zoomTargetScale / 1.25));
  $('zoom-fit').addEventListener('click', fitPlan);
  $('pan-tool').addEventListener('click', () => { panMode = !panMode; canvasPan = null; patternDrag = null; if (panMode) measureMode = false; $('drawing-hint').textContent = panMode ? 'Рука включена: перетаскивайте весь план' : 'Рука выключена'; render(); });
  $('snap-angle').addEventListener('click', () => { rememberState(); angleSnapEnabled = !angleSnapEnabled; cursorPoint = null; syncAngleSnapControl(); render(); });
  document.querySelectorAll('[data-layout-mode]').forEach((button) => button.addEventListener('click', () => { const continuous = button.dataset.layoutMode === 'continuous'; if (continuous === state.continuousLayout) return; rememberState(); state.continuousLayout = continuous; if (continuous) syncContinuousLayout(activeRoom()); invalidateLayoutOptimization(); measurement = null; $('drawing-hint').textContent = continuous ? 'Двигайте полотно активной группы помещений' : 'Двигайте рисунок внутри активной комнаты'; syncPatternControls(); render(); }));
  document.querySelectorAll('[data-pattern]').forEach((button) => button.addEventListener('click', () => { if (layoutRooms().every((room) => room.pattern === button.dataset.pattern)) return; rememberState(); updateLayout((room) => { room.pattern = button.dataset.pattern; }); invalidateLayoutOptimization(); syncPatternControls(); render(); }));
  function updateBoardSizePreview(room = activeRoom()) { $('board-size-preview').textContent = room.pattern === 'module' ? `${room.moduleSize || 600} × ${room.moduleSize || 600} мм` : `${room.boardLength} × ${room.boardWidth} мм`; }
  $('board-length').addEventListener('input', (event) => { rememberControlInput(); const value = clamp(num(event.target, 600), 200, 3000); updateLayout((room) => { room.boardLength = value; }); invalidateLayoutOptimization(); updateBoardSizePreview(); render(); });
  $('board-width').addEventListener('input', (event) => { rememberControlInput(); const value = clamp(num(event.target, 90), 30, 500); updateLayout((room) => { room.boardWidth = value; }); invalidateLayoutOptimization(); updateBoardSizePreview(); render(); });
  $('module-size').addEventListener('input', (event) => { rememberControlInput(); const value = clamp(num(event.target, 600), 200, 1500); updateLayout((room) => { room.moduleSize = value; }); invalidateLayoutOptimization(); updateBoardSizePreview(); render(); });
  $('pack-area').addEventListener('input', (event) => { rememberControlInput(); const value = clamp(num(event.target, 1.8), .1, 20); updateLayout((room) => { room.packArea = value; }); render(); });
  ['board-length', 'board-width', 'module-size', 'pack-area'].forEach((id) => $(id).addEventListener('change', finishControlInput));
  document.querySelectorAll('[data-french-angle]').forEach((button) => button.addEventListener('click', () => {
    const mode = button.dataset.frenchAngle; rememberState(); updateLayout((room) => { room.chevronAngleMode = mode; if (mode !== 'custom') room.chevronAngle = Number(mode); }); invalidateLayoutOptimization();
    syncPatternControls(); render();
    if (mode === 'custom') requestAnimationFrame(() => { $('french-angle').focus(); $('french-angle').select(); });
  }));
  $('french-angle').addEventListener('input', (event) => { rememberControlInput(); const value = clamp(num(event.target, 45), 30, 60); updateLayout((room) => { room.chevronAngleMode = 'custom'; room.chevronAngle = value; }); invalidateLayoutOptimization(); syncPatternControls(); render(); });
  $('french-angle').addEventListener('change', finishControlInput);
  document.querySelectorAll('[data-pattern-angle]').forEach((button) => button.addEventListener('click', () => { const value = Number(button.dataset.patternAngle); if (layoutRooms().every((room) => room.angle === value)) return; rememberState(); updateLayout((room) => { room.angle = value; if (Number.isFinite(room.startX) && Number.isFinite(room.startY)) { const local = patternLocalPoint({ x: room.startX, y: room.startY }, room); room.offsetX = local.x; room.offsetY = local.y; } }); invalidateLayoutOptimization(); measurement = null; syncPatternControls(); render(); }));
  $('pattern-angle').addEventListener('input', (event) => { rememberControlInput(); const value = num(event.target); updateLayout((room) => { room.angle = value; if (Number.isFinite(room.startX) && Number.isFinite(room.startY)) { const local = patternLocalPoint({ x: room.startX, y: room.startY }, room); room.offsetX = local.x; room.offsetY = local.y; } }); invalidateLayoutOptimization(); measurement = null; syncPatternControls(); render(); });
  $('pattern-angle').addEventListener('change', finishControlInput);
  $('set-layout-start').addEventListener('click', () => { layoutStartMode = !layoutStartMode; measureMode = false; panMode = false; canvasPan = null; patternDrag = null; $('drawing-hint').textContent = layoutStartMode ? 'Нажмите на плане, откуда начинать укладку' : 'Выбор начала отменён'; syncPatternControls(); render(); });
  $('clear-layout-start').addEventListener('click', () => { rememberState(); updateLayout((room) => { room.startX = null; room.startY = null; }); layoutStartMode = false; invalidateLayoutOptimization(); syncPatternControls(); render(); });
  $('optimize-layout').addEventListener('click', () => { layoutStartMode = false; $('drawing-hint').textContent = 'Сравниваю смещения и маленькие подрезки…'; const options = optimizeCurrentLayout(); $('drawing-hint').textContent = options.length ? 'Выберите один из трёх вариантов слева' : 'Не удалось подобрать варианты'; syncPatternControls(); });
  $('layout-optimization-options').addEventListener('click', (event) => { const button = event.target.closest('[data-layout-option]'); if (button) applyLayoutOption(Number(button.dataset.layoutOption)); });
  $('center-pattern').addEventListener('click', () => { if (layoutRooms().every((room) => room.offsetX === 0 && room.offsetY === 0 && !Number.isFinite(room.startX))) return; rememberState(); updateLayout((room) => { room.offsetX = 0; room.offsetY = 0; room.startX = null; room.startY = null; }); invalidateLayoutOptimization(); syncPatternControls(); render(); });
  $('apply-pattern-all').addEventListener('click', () => { if (state.continuousLayout) return; rememberState(); const source = activeRoom(); state.rooms.forEach((room) => copyLayout(source, room)); invalidateLayoutOptimization(); render(); });
  $('measure-tool').addEventListener('click', () => { measureMode = !measureMode; panMode = false; canvasPan = null; patternDrag = null; $('drawing-hint').textContent = measureMode ? 'Линейка включена: проведите строго под 90° от стены' : (state.continuousLayout ? 'Двигайте полотно активной группы помещений' : 'Двигайте рисунок внутри активной комнаты'); render(); });
  document.querySelectorAll('[data-measure-unit]').forEach((button) => button.addEventListener('click', () => { measurementUnit = button.dataset.measureUnit; render(); }));
  $('clear-measure').addEventListener('click', () => { measurement = null; $('drawing-hint').textContent = measureMode ? 'Проведите новую линию под 90° от стены' : 'Двигайте рисунок внутри активной комнаты'; render(); });
  $('cut-control-toggle').addEventListener('click', () => { rememberState(); state.cutControlEnabled = !state.cutControlEnabled; render(); });
  $('cut-minimum').addEventListener('input', (event) => { rememberControlInput(); state.minCutLength = clamp(num(event.target, 150), 30, 500); invalidateLayoutOptimization(); render(); });
  $('cut-minimum').addEventListener('change', finishControlInput);
  $('plan-notes').addEventListener('input', (event) => { rememberControlInput(); state.notes = event.target.value; $('sheet-notes-text').textContent = state.notes; scheduleAutosave(); });
  $('plan-notes').addEventListener('change', finishControlInput);
  $('print-planner').addEventListener('click', () => {
    preparePrintLayout();
    requestAnimationFrame(() => window.print());
  });
  $('reset-planner').addEventListener('click', () => {
    rememberState();
    autosaveSuspended = true; if (autosaveTimer) { clearTimeout(autosaveTimer); autosaveTimer = null; }
    try { window.localStorage.removeItem(autosaveKey); } catch (error) { autosaveAvailable = false; }
    state.currentStep = 1; state.activeRoomId = 1; state.selectedWall = 0; state.cutControlEnabled = false; state.minCutLength = 150; state.notes = 'Размеры проверить по месту перед началом работ.';
    state.rooms = [newRoom(1, 'Комната 1')]; state.wallEntities = {}; state.nextWallEntityId = 1; state.wallNodes = {}; state.nextWallNodeId = 1; state.continuousLayout = true; nextRoomId = 2; cursorPoint = null; patternDrag = null; cornerDrag = null; measurement = null; measureMode = false; measurementUnit = 'mm'; panMode = false; canvasPan = null; activeTouches.clear(); pinchGesture = null; safariGesture = null; partitionMode = false; partitionDraft = null; layoutStartMode = false; layoutOptimizationOptions = []; zoomScale = 1; zoomCenter = null; zoomTargetScale = 1; zoomTargetCenter = null; angleSnapEnabled = true; syncAngleSnapControl();
    $('room-name').value = 'Комната 1'; $('plan-notes').value = state.notes;
    goToStep(1);
    autosaveSuspended = false; lastSavedSnapshot = ''; lastSavedAt = null; autosaveStatus(autosaveAvailable ? 'Сохранение очищено' : 'Автосохранение недоступно', autosaveAvailable ? '' : 'error');
  });

  window.addEventListener('beforeprint', preparePrintLayout);
  window.addEventListener('afterprint', restoreScreenLayout);
  window.addEventListener('pagehide', saveProjectNow);
  if (new URLSearchParams(window.location.search).has('planner-test')) {
    window.__fakturaPlannerTest = {
      importPayload: (payload) => applyImportedProject(payload),
      snapshot: () => JSON.parse(projectSnapshot()),
      validate: () => validatePlanGeometry(),
      material: () => calculateMaterialGroups().map((group) => ({ name: group.name, netArea: group.netArea, usedBoards: group.usedBoards, cutBoards: group.cutBoards, packs: group.packs, orderedArea: group.orderedArea })),
      undo: undoAction,
      redo: redoAction,
      historyState: () => ({ undo: history.length, redo: redoHistory.length }),
      render: () => render(),
      preparePrint: () => { preparePrintLayout(); return { scale: printLayout?.scale || 0, appendix: Boolean(printLayout?.appendix), viewBox: svg.getAttribute('viewBox') }; },
      restorePrint: restoreScreenLayout,
      setLayoutStart: (x, y, roomId = state.activeRoomId) => { const room = state.rooms.find((item) => item.id === roomId) || activeRoom(); setLayoutStart({ x: Number(x), y: Number(y) }, room); return JSON.parse(projectSnapshot()); },
      layoutDirection: (roomId = state.activeRoomId) => { const room = state.rooms.find((item) => item.id === Number(roomId)) || activeRoom(); return layoutDirectionDegrees(room, layoutRooms().filter((item) => item.closed)); },
      optimizeLayout: () => optimizeCurrentLayout().map((option) => ({ offsetX: option.offsetX, offsetY: option.offsetY, ...option.stats })),
      applyLayoutOption,
      createShareToken: () => createSharedProjectToken(),
      decodeShareToken: (token) => decodeSharedProjectToken(token),
      createShareLink: () => createProjectShareLink({ copy: false }),
      mobileWizardState: () => ({ progress: $('mobile-wizard-progress').textContent, focus: $('mobile-wizard-focus-label').textContent, previousDisabled: $('mobile-wizard-prev').disabled, nextDisabled: $('mobile-wizard-next').disabled, previous: $('mobile-wizard-prev').textContent, next: $('mobile-wizard-next').textContent }),
      audit: () => { const report = buildPlanAudit(); return { errors: report.errors.map((item) => item.message), warnings: report.warnings.map((item) => item.message) }; },
      startMarkerCount: () => $('layout-start-layer').childElementCount,
      moveCorner: (roomId, pointIndex, x, y) => {
        const room = state.rooms.find((item) => item.id === Number(roomId)), nodeId = room?.nodeIds?.[Number(pointIndex)]; if (!nodeId) throw new Error('Точка не найдена');
        const backup = historySnapshot(); moveWallNode(nodeId, { x: Number(x), y: Number(y) }); const errors = validatePlanGeometry();
        if (errors.length) { Object.assign(state, backup.state); nextRoomId = backup.nextRoomId; reconcileUnifiedWallModel(); throw new Error(errors[0]); }
        renderDimensionControls(); render(); return JSON.parse(projectSnapshot());
      },
    };
  }
  restoreAutosavedProject();
  $('sheet-date').textContent = new Date().toLocaleDateString('ru-RU'); $('room-name').value = activeRoom().name; $('plan-notes').value = state.notes; syncAngleSnapControl(); syncPatternControls(); goToStep(clamp(Number(state.currentStep) || 1, 1, 4));
  loadSharedProjectFromLocation().catch((error) => autosaveStatus(error?.message || 'Не удалось открыть проект по ссылке', 'error'));
}
