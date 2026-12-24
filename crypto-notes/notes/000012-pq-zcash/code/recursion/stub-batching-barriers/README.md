# Code for the lower bounds on stubs

These programs give the figures in Section H of [the lower bounds on the stub that each prover leaves in a batch](../../../notes/recursion/stub-batching-barriers.md). Run each script with `python3` from this folder. The `.out` file of the same name holds its output.

## The lower bounds

`stub_floors.py` evaluates Theorems 1 and 2 in bits per message, at 128-bit and 256-bit privacy. Its batch proofs of 50 and 130 KiB are 51 and 133 kB.

## The block fork

`block_fork.py` tunes the parameters of Theorem 5 in three rings, and compares its Module-SIS norm bound with that of a fold with small challenges.

## The ticket's sizes

`ticket_sizes.py` searches for the shape with the shortest message under the hypotheses of Theorems 6 and 7, with the bounds of Lemma 11. It admits a shape only if the Module-SIS instance of its commitment has BKZ block size at least 638, the figure for ML-DSA-65, by the estimate in `../../shared/lattice_size.py`. It also prints the errors of Theorem 7 and the size of the relation that registration proves.

## The ticket's prototype

`ticket/` makes and checks messages for 74 BLAKE3 calls, at the first three shapes of `ticket_sizes.out`. It needs AVX-512. There, `sh build.sh` builds the three programs and prints what `ticket.out` holds, in about seven minutes. `sh build.sh time` prints one line of times for each shape, and `ticket_times.out` holds three runs.

| Mode | What it does |
|-|-|
| `check` | Checks honest messages, altered ones, ones with false gates, inputs or outputs, and ones from malformed tickets |
| `rates` | Counts how often each bound fails, and prints how close honest runs come to it |
| `wiring` | Runs the attack on a handle that does not bind the circuit: a ticket made for another wiring passes Check on a false output |
| `rejection` | Runs the rejection step at widths near the norm of the shift, where its effect is visible |
| `time` | Times the ticket, one try of Prove, and Check, each as the best of nine calls |

The honest runs of `check` and `rates` cycle through three wirings (a chain of calls, fresh inputs for every call, and the same inputs for all) and four kinds of witness.

`ring.h` has the arithmetic, `circuit.h` the circuit and its tables, `ticket.h` the construction and `ticket.c` the tests. The prototype covers the arithmetic of Prove and Check, against the ticket's own commitments in place of a registered handle. It has no flag and no dummy gates, it compares the output with the statement by 256 gates in place of the check gate, and it draws the uniform value for each rejection step when it proves. It rounds continuous Gaussians and multiplies by floating-point transforms. Its generator is not cryptographic, and it is not constant time.
