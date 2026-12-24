# A mempool and relay policy for the logged design

This is the prototype for [What a flood must pay](../../../notes/wallets/pool-relay-flooding.md), with the small models that the page quotes. Each `NAME.out` is the output of the program of that name.

## Models

- `served_bound.py` evaluates weights, fees, the times of the theorem Served and the page's other small counts. It needs numpy.
- `queue_model.py` gives mean waits in the long run, for given times to build a template and to check a block.
- `reach.py` gives the probability that a wallet's random dials land within one hop of a miner, within two, further out or on no route at all.

## The prototype

`pool.py` implements rules P1 to P8, and `open_merge.py` adds the option P9. They run on [the logged design's chain](../../systems/logged-design/chain), and need Python with numpy, blake3 and pycryptodome. Build the chain in its own folder first: `bash build.sh base` is enough for ideal proofs, and `bash build.sh` adds real ones. With `REAL=lans` the group, approval, merge and block proofs are all real.

The code uses the same names as the chain:

| In the code | On the page |
|-|-|
| form; ring | bundle; bundle of many groups |
| seal; closer | block proof; block prover |
| node of a tree (`Nd`) | merge proof |
| stub proof | ideal proof (unrelated to a proof's stub on chain) |
| host; bump | wallet; replacement at a higher fee |
| wid; gap | wtxid; slack |
| `Q`; `M` | first stage; second stage |

- `pool_cases.py` has scripted cases. Each runs with all rules on and, where it names a rule, again with that rule off as a control. Two of them fuzz templates.
- `relay_cases.py` has attacks on links, grants and asks, including those of Appendix C, with controls in the same way. Its default list gets verdicts. `bash relay_cases_all.sh` also prints what the other attacks achieve.
- `network.py` runs eight nodes with wallets through reorganizations, withheld blocks, floods and an upgrade.
- `open_merge_cases.py` has eight cases for P9. Six also run with `REAL=lans` (`open_merge_cases_real.out`).
- `build_times.py` times the real provers on parts of a template. `bash build_times.sh 3` and `bash build_times.sh 6`, each pinned to that many idle cores, give `build_times.out` in about 25 and 15 minutes, with 4 GB of memory.
- `list_lengths.py` measures real block proofs on the longest lists that P5 and P7 make, with four types of group mixed and every epoch full. `bash list_lengths.sh` takes about 15 minutes on four cores, after `KS="128 256 512" bash build.sh`.
- `load.py` submits honest payments at a given rate against a model clock, which charges proofs the times in `build_times.out`. For lists that mix trees and unmerged groups it adds the two times, which exceeds the measured time of each such list there. `releases.py` prepares those payments in advance. `bash load.sh` takes care of both for the runs reported on the page, at a few minutes a run. In `load.out`, each line `t` is a block.

`bash run.sh` runs `network.py`, and in both stages `pool_cases.py` and the default list of `relay_cases.py`. The totals in `run.out` count three skipped cases as passed: relay case c15 in the first stage, which has no merging, and pool case 29 in each stage. That case builds walls at full size, and runs as `NZ=3700 ONLY=29 python3 pool_cases.py` (`walls.out`). `REAL=lans bash run.sh` runs `network.py` and the pool cases marked real (`run_real.out`).

## The model of the network

All nodes run in one process, on one simulated clock with steps of a second. Scripts decide who is chosen, granted a rate or given a link, and when a miner builds, so no node dials its own peers, frees a link or revisits a grant. Weight, price and rooms are the same in both stages.

A node's intake is a parameter, net of offers and blocks. It is one account, divided three to one by the bytes asked for. Each link has its own rate, which a chosen peer's offers share with its answers. A message of offers counts at least 1 for every 32 bytes, so a chosen peer that pads its messages can send 25 MB per tick before it is banned, where P4's format allows 9 MB. Cases c10 and c14 of `relay_cases.py` add a shared uplink for blocks and a shared downlink, and elsewhere blocks, pulls and lanes arrive at once. A served template is honored until the next one is shown. An item is parked only if it has no pooled rival, and one that a stranger offers within 14 s of leaving the pool is parked whatever made it leave. Only `load.py` puts a miner's computing on the clock, and it is there that merging ahead yields to rebuilds.
