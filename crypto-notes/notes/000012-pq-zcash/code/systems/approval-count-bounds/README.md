# The logged design's bounds after $2^{64}$ approvals

These programs compute the figures in [Signing without a counter](../../../notes/systems/approval-count-bounds.md). They price the honest work, and evaluate the page's bounds on it with ideal values for the hash, the PRF and AES.

`bash run.sh` writes the `.out` files of the scripts. It needs Python with numpy, and `JOBS` sets the number of processes. The classical scripts build on [`merging_bound.py`](../logged-ledger-theorems-stages/bits/merging_bound.py), and `kept_bytes.py` on [`block_bytes.py`](../../shared/logged-design/block_bytes.py).

## Honest work

| Program | What it does |
| --- | --- |
| `steps.cpp` | Times a call of the permutation, an approval proof and the simulator of Lemma 2, and tests that simulated replies pass Check |
| `action.c` | Times the device's tests of one more action |
| `times.sh` | Builds and runs these two, and prints what `times.out` holds. The saved run is on one core of an Intel Xeon Platinum 8488C |
| `request_calls.py` | Counts the calls that the reference device of [the prototype chain](../logged-design/README.md) makes on a request, and its wallet on a scan |
| `honest_work.py` | Turns these and [the time to scan a memo part](../logged-design/scan/scan.out) into steps for an approval, a simulated reply, a full chain and the scans of $2^{30}$ accounts, and into the qubits that a timed reduction keeps. It holds the rounded values that the other scripts take |

The first three need what the prototype chain needs, and `request_calls.py` needs its libraries (`bash build.sh base` there).

## Classical bounds

| Script | What it computes |
| --- | --- |
| `tables.py` | The two tables on safety, their floors, and the terms for the KEM's failures |
| `kem.py` | The form of the failure term that counts queries, and what the factor on the KEM's terms leaves of the bound on privacy |
| `plans.py` | Privacy without the KEM's terms, at a given number of plans |
| `coin_widths.py` | The same by the width of the wallet's random values, with plans and addresses charged as work |
| `classical.py` | The bounds that `tables.py`, `plans.py` and `coin_widths.py` evaluate |

An entry gives the bits at probability 1/2, the bits at $2^{-20}$ and, where there is a third number, the $\log_2$ of the floor. A dash or `0.00` means that the floor is already too high.

`tables.py` takes ideal oracles and collisions at $2^{240}$, the generic cost for a 60-byte digest, as the page's tables do. The two scripts on privacy also take oracles built from BLAKE2b (`ct` 4), where simulating them makes a reduction four times slower, and a cap of `255`, which credits every width with its own generic cost, up to $2^{255.5}$.

## Quantum bounds

`quantum.py` evaluates the first stage's bound, and `quantum_table.py` runs it on each load, in about eleven core-minutes. A line of output is for supply integrity (`a`), theft with the approving seeds secret (`b`), or theft with any approving seeds (`r`). Its four groups give $\log_2 q$ at probabilities 1/2, $2^{-10}$ and $2^{-20}$, and the $\log_2$ of the floor. Each group has two values for a random function and two for an ideal sponge, and the page reports the worst.

`one_run_algebra.py` checks the algebra in the proof of Lemma 6(c), on a permutation of 18 points. That is too small to test the lemma's constants. A line such as `LQL` names three queries, each classical and logged (`L`) or superposed (`Q`).

| Field | Meaning | Expected |
| --- | --- | --- |
| `id` | Squared error of the telescoping sum | 0, up to rounding |
| `bad`, `inv` | States of the rigged run that are Bad, or violate the invariant | 0 |
| `over`, `k`, `nsx` | Violations of the pieces' norm bounds, of the range of $u'$, and of `ns` $\le x$ | 0 |
| `orth` | Largest overlap of terms that should be orthogonal | 0 |
| `ns` | The sum of $\lVert S\psi^{\circ}\rVert^2$ over classical queries | At most $x$ |
| `c1` | States with $u'>0$, which shows whether a run reaches that case | Any value |
| `cross` | Largest overlap of terms with different $u'$ | Any value |

## Bytes

`lengths.py` computes the lengths of memos and address strings, and the hash calls that they take, for each width and ML-KEM set. Its column `adds` is what a memo adds to a two-action payment: both parts and their length fields, less the 9 bytes that a payment without a memo already spends on them. `kept_bytes.py` turns these into on-chain bytes per payment, per day and per year. The first line of each block ends with the entries of the page's table.
