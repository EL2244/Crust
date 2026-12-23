# Crust cross-check: measured setup and replay cost

Single run, one container (Linux 6.18, Python 3.13, no network cache), 2026-12-23, Crust pinned at
`d435a917441abc7323a6ace64787cc5f73b56006`. One sample per row, so treat the times as order-of-magnitude, not
benchmarks. Wall-clock, `time.perf_counter`.

## Setup (clean machine, stdlib Python only)

| Step | Wall time |
| --- | --- |
| Clone Crust and check out the pin | 2.4 s |
| Replay all seven model lanes and compare to committed receipts (`verify_op9_receipts.py`) | 8.4 s, exit 0 |
| Check `COMPAT-REPORT.md` is current (`compat_report.py --check`) | 0.05 s |

No toolchain install, no Lean, no Rust, no network after the clone. The compiled lifecycle replay is separate,
opt-in and rebuilds the reference programs (the workflow comment says about an hour uncached); it was not run here.

## Per-lane replay time

| Lane | Seconds |
| --- | --- |
| Op 9 settlement | 0.56 |
| Op 9 pre-NAV guards | 2.72 |
| Op 9 payout tail | 0.43 |
| Ops 5/6 request, cancel | 0.63 |
| Insurance receipt (Ops 3/4/5) | 0.56 |
| Insurance deposit, withdraw | 1.86 |
| Core + token linked withdraw | 1.03 |

All seven exit 0. (The sum is below the 8.4 s total because `verify_op9_receipts.py` also writes and compares output.)

## Coverage (from the committed receipts; see `COMPAT-REPORT.md`)

Seven model lanes plus one compiled-program lane with 5,037 local instruction executions. Model agreement only.

## Not measured

- **Reviewer time.** It needs a person with a stopwatch. Proposed protocol: a reviewer follows `REVIEWER-GUIDE.md` from a
  clean checkout and records time to first green replay and time to read `COMPAT-REPORT.md`.
- **Comparison to running the AnTT model.** No AnTT toolchain was run in this container, so no AnTT-versus-Crust
  speed or setup comparison is claimed.
- **Repeatability.** One sample; no variance.
