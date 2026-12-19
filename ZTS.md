# ZTS log (Zeno Task Scheduler)

Rules: estimate in agent-hours before starting; bisect anything over ~2h into Half 1 (the real, live lemma that
makes Half 2 easy, or the riskiest spike) and Half 2; land Half 1 first (green `antt check --no-cache src` +
slop_check 0, push), then re-estimate Half 2 and recurse. Calibration: new invariants / frameworks run ~2x low;
threading an existing pattern runs ~0.5-1x.

| task | first estimate | split | actual / LOC | re-estimate after Half 1 |
|---|---|---|---|---|
| Clear win (insurance LP exit on the bytes, all traces) | ~2K lines (phase-A estimate) | H1 ShareSum invariant (share-trace); H2 phases C-G (PoolWatch, LpExitBytes, instant path, fixtures, SHOWDOWN) | H1 578 lines; H2 ~1.5K lines; landed 2f4b1f4 (logged after the fact: ZTS adopted mid-task) | - |
| lean-svm LOC for SHOWDOWN #4 | 0.5h (trivial) | none | 0.5h first cut (6fde262, withdrawn: name closure with no import bound inflated Lean); +1h redo: exact Lean closure (tools/lean_closure.lean) + import-bounded AnTT closure (tools/closure_loc.py) | - |
| Core op 10 RefreshLeg bridge (Prog refreshLeg = perc.CoreRefresh.refreshLeg) | 10h raw, 20h calibrated (new framework) | H1 (4h): `ReqsAt`, a reusable "Prog fragment = model check-list" relation + its exec lemma, applied live to `legHead` = dmpChecks ++ the two leg checks (shared by ops 10/13/17/12). H2 (16h): the bankrupt probe, then the settleLeg kernel = settleVG/realizeV/syncV checks, then the writes = refreshEffects | in progress | - |
