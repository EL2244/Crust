# ZTS log (Zeno Task Scheduler)

Rules: estimate in agent-hours before starting; bisect anything over ~2h into Half 1 (the real, live lemma that
makes Half 2 easy, or the riskiest spike) and Half 2; land Half 1 first (green `antt check --no-cache src` +
slop_check 0, push), then re-estimate Half 2 and recurse. Calibration: new invariants / frameworks run ~2x low;
threading an existing pattern runs ~0.5-1x.

| task | first estimate | split | actual / LOC | re-estimate after Half 1 |
|---|---|---|---|---|
| Clear win (insurance LP exit on the bytes, all traces) | ~2K lines (phase-A estimate) | H1 ShareSum invariant (share-trace); H2 phases C-G (PoolWatch, LpExitBytes, instant path, fixtures, SHOWDOWN) | H1 578 lines; H2 ~1.5K lines; landed 2f4b1f4 (logged after the fact: ZTS adopted mid-task) | - |
| lean-svm LOC for SHOWDOWN #4 | 0.5h (trivial) | none | 0.5h first cut (6fde262, withdrawn: name closure with no import bound inflated Lean); +1h redo: exact Lean closure (tools/lean_closure.lean) + import-bounded AnTT closure (tools/closure_loc.py) | - |
| Core op 10 RefreshLeg bridge (Prog refreshLeg = perc.CoreRefresh.refreshLeg) | 10h raw, 20h calibrated (new framework) | H1 (4h): `ReqsAt`, a reusable "Prog fragment = model check-list" relation + its exec lemma, applied live to `legHead` = dmpChecks ++ the two leg checks (shared by ops 10/13/17/12). H2 (16h): the bankrupt probe, then the settleLeg kernel = settleVG/realizeV/syncV checks, then the writes = refreshEffects | H1 ~1.5h, 454 lines (Prog/Chk.antt 136 + Prog/Core/HeadBridge.antt 318): `leg-chk` = legHead runs as dmpChecks ++ the two leg checks (incl. findLeg loop = model findLeg, keyAt words = 32-byte compare under key < 2^256) | H2 ~12h: bisect H2a (3h) = the bankrupt-probe branch end to end (flag 2: checks + the two writes = model's step), which builds the write-side pieces; H2b (9h) = the settle branch (settleLeg kernel = settleVG / realizeV / syncV, refreshEffects) |
| op 10 H2a: the bankrupt-probe branch | 3h | H2a.1 MathBridge (mulHi = HIf, mulDivCeilSat = mdcSat: the riskiest piece); H2a.2 RefreshBridge (probe-chk, model-probe, refresh-probe) | ~2h, 410 lines (MathBridge 160 + RefreshBridge 250); c1a01bc + this commit | H2b re-estimate: 8h (settleLeg is 17.6K instructions inlined: firewall loss, write-off, realization with fronting, syncLeg; the write side interleaves with tests, so Chk needs a db-changing step and read-after-write lemmas) -> bisect H2b1 = syncLeg (margins) bridge, H2b2 = settle + realize |
| op 10 H2b (settle branch) | 8h -> 18h after the write-reconciliation finding | H2b-1 write normal form, H2b-2 syncLeg, H2b-3 settle+realize | STOPPED 2026-12-19 by owner pivot (Prog = model, no per-program bridges); landed: mdc-chk, effq-chk (~250 lines) | - |
