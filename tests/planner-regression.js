(async () => {
  const summary = document.querySelector('#summary'), results = document.querySelector('#results'), frame = document.querySelector('#planner-test-frame'), storageKey = 'faktura-parketa-planner', previousSave = localStorage.getItem(storageKey), checks = [];
  const check = (condition, message) => { if (!condition) throw new Error(message); checks.push(message); };
  const wall = (length, angle) => ({ length, actualLength: length, angle, sketchAngle: angle, measurementLocked: true, angleLocked: false, thickness: 120, doorEnabled: false, doorWidth: 900, doorOffset: 0, doorHinge: 'start', doorSwing: 'inside', doorJointMode: 'center', doorJointOffset: 0, niches: [] });
  const room = (id, name, points, pattern = 'deck') => {
    const lengths = points.map((point, index) => Math.hypot(points[(index + 1) % points.length].x - point.x, points[(index + 1) % points.length].y - point.y));
    const angles = points.map((point, index) => Math.atan2(points[(index + 1) % points.length].y - point.y, points[(index + 1) % points.length].x - point.x));
    return { id, name, points, walls: lengths.map((length, index) => wall(length, angles[index])), closed: true, pattern, boardLength: 600, boardWidth: 90, moduleSize: 600, packArea: 1.8, chevronAngle: 45, chevronAngleMode: '45', angle: 0, offsetX: 0, offsetY: 0 };
  };
  const payload = (rooms, currentStep = 4) => ({ kind: 'floor-planner-project', schema: 1, version: 'test', nextRoomId: rooms.length + 1, viewport: { zoomScale: 1, zoomCenter: null, angleSnapEnabled: true, measurementUnit: 'mm' }, state: { currentStep, activeRoomId: rooms[0].id, selectedWall: 0, continuousLayout: true, cutControlEnabled: true, minCutLength: 150, notes: 'Автотест', rooms, wallEntities: {}, nextWallEntityId: 1, wallNodes: {}, nextWallNodeId: 1 } });
  const log = (message, ok = true) => { const item = document.createElement('li'); item.className = ok ? 'pass' : 'fail'; item.textContent = `${ok ? '✓' : '✕'} ${message}`; results.append(item); };
  try {
    localStorage.removeItem(storageKey);
    frame.src = `../planner.html?planner-test=1&run=${Date.now()}`;
    await new Promise((resolve, reject) => { frame.addEventListener('load', resolve, { once: true }); setTimeout(() => reject(new Error('Планировщик не загрузился за 15 секунд.')), 15000); });
    const api = frame.contentWindow.__fakturaPlannerTest; check(api, 'Тестовый API доступен');
    const patterns = ['deck', 'half', 'third', 'random', 'english', 'french', 'module'];
    for (const pattern of patterns) {
      api.importPayload(payload([room(1, 'Тестовая', [{ x: 0, y: 0 }, { x: 4000, y: 0 }, { x: 4000, y: 3000 }, { x: 0, y: 3000 }], pattern)]));
      check(api.validate().length === 0, `${pattern}: геометрия корректна`);
      const material = api.material()[0]; check(material && Math.abs(material.netArea - 12) < .01 && material.usedBoards > 0 && material.packs > 0, `${pattern}: материал и упаковки рассчитаны`);
    }
    api.importPayload(payload([room(1, 'Стартовая', [{ x: 0, y: 0 }, { x: 4000, y: 0 }, { x: 4000, y: 3000 }, { x: 0, y: 3000 }], 'deck')], 3));
    api.setLayoutStart(500, 600); const started = api.snapshot().state.rooms[0]; check(started.startX === 500 && started.startY === 600 && api.startMarkerCount() === 1, 'Точка и стрелка начала укладки сохраняются на плане');
    const optimized = api.optimizeLayout(); check(optimized.length === 3 && optimized.every((option) => Number.isFinite(option.offsetX) && Number.isFinite(option.small)), 'Оптимизатор возвращает три рассчитанных смещения');
    api.applyLayoutOption(0); check(Number.isFinite(api.snapshot().state.rooms[0].startX), 'Оптимальный вариант сохраняет видимую стартовую точку');
    api.importPayload(payload([room(1, 'Ёлка', [{ x: 0, y: 0 }, { x: 4000, y: 0 }, { x: 4000, y: 3000 }, { x: 0, y: 3000 }], 'english')], 3)); api.setLayoutStart(2000, 3000); check(api.layoutDirection() === 270, 'У английской ёлки стрелка идёт по оси рисунка и внутрь помещения');
    const first = room(1, 'Левая', [{ x: 0, y: 0 }, { x: 4000, y: 0 }, { x: 4000, y: 3000 }, { x: 0, y: 3000 }]);
    const second = room(2, 'Правая', [{ x: 4000, y: 0 }, { x: 7000, y: 0 }, { x: 7000, y: 3000 }, { x: 4000, y: 3000 }]);
    api.importPayload(payload([first, second], 2));
    const wizard = api.mobileWizardState(); check(wizard.progress === 'Шаг 2 из 4' && wizard.focus === 'Настройки' && wizard.previous.includes('Отменить') && wizard.next.includes('Повторить'), 'Мобильный мастер показывает текущий шаг и историю действий');
    const audit = api.audit(); check(audit.errors.length === 0 && audit.warnings.length === 0, 'Автопроверка пропускает корректный план к раскладке');
    const linked = api.snapshot().state.rooms; check(linked[0].nodeIds[1] === linked[1].nodeIds[0] && linked[0].nodeIds[2] === linked[1].nodeIds[3], 'Общая стена использует единые узлы');
    const previousLength = linked[0].walls[0].length, movedProject = api.moveCorner(1, 1, 4200, 100), movedRooms = movedProject.state.rooms; check(movedRooms[0].points[1].x === 4200 && movedRooms[1].points[0].x === 4200 && movedRooms[0].walls[0].length !== previousLength, 'Перетаскивание общей точки обновляет оба помещения и длины стен');
    check(api.validate().length === 0, 'После перемещения точки единая геометрия остаётся корректной');
    const roundTrip = api.snapshot(); api.importPayload({ kind: 'floor-planner-project', schema: 1, version: 'roundtrip', ...roundTrip }); check(api.validate().length === 0 && api.snapshot().state.rooms.length === 2, 'Проект проходит экспортно-импортный цикл');
    const shareToken = await api.createShareToken(), sharedPayload = await api.decodeShareToken(shareToken), shareLink = await api.createShareLink(); check(shareToken.length > 10 && sharedPayload.kind === 'floor-planner-project' && sharedPayload.state.rooms.length === 2 && shareLink.includes('#project='), 'Ссылка сжимает и восстанавливает весь проект');
    api.undo(); check(api.historyState().redo > 0, 'Undo сохраняет действие для повторения'); api.redo(); check(api.snapshot().state.rooms.length === 2, 'Redo восстанавливает проект');
    const compactPrint = api.preparePrint(); check(compactPrint.scale > 0 && /^[-\d.]+(?:\s+[-\d.]+){3}$/.test(compactPrint.viewBox) && !compactPrint.appendix, 'Компактный проект автоматически вписан в один лист'); api.restorePrint();
    const manyRooms = Array.from({ length: 7 }, (_, index) => { const x = (index % 4) * 2400, y = Math.floor(index / 4) * 1900; return room(index + 1, `Помещение ${index + 1}`, [{ x, y }, { x: x + 2000, y }, { x: x + 2000, y: y + 1500 }, { x, y: y + 1500 }], index % 2 ? 'half' : 'deck'); });
    api.importPayload(payload(manyRooms)); const extendedPrint = api.preparePrint(); check(extendedPrint.scale > 0 && extendedPrint.appendix, 'Большой проект получает отдельную страницу ведомостей'); api.restorePrint();
    let rejected = false; try { api.importPayload({ kind: 'floor-planner-project', schema: 999, state: {} }); } catch (error) { rejected = true; } check(rejected, 'Несовместимый файл отклоняется');
    checks.forEach((message) => log(message)); summary.className = 'pass'; summary.textContent = `Готово: ${checks.length} проверок пройдено.`;
  } catch (error) {
    checks.forEach((message) => log(message)); log(error.message || String(error), false); summary.className = 'fail'; summary.textContent = 'Проверка завершилась с ошибкой.';
  } finally {
    frame.remove(); if (previousSave == null) localStorage.removeItem(storageKey); else localStorage.setItem(storageKey, previousSave);
  }
})();
