# The device proof with a tag

This folder implements [the device proof](../../../notes/signing/seed-device-proofs.md): a reference prover and verifier, the wallet circuit that verifies the proof, a prover for an emulated Cortex-M4, and our attacks on that prover. `sh run.sh` builds everything and rewrites the `.out` files other than the times, in about half an hour on four cores. It needs what [blake3-proof](../../shared/blake3-proof) and [the emulator](../../shared/cortex-emulator) need, and the Python package blake3.

## Parameters

`params.py` evaluates the page's formulas for its three parameter sets, $t=32$, $33$ and $36$. In `params.out`, probabilities and query counts are base-2 logarithms.

For each set it prints the round errors of Lemma 4, the numbers of tweaks and verifier calls, and the proof's size in bytes. The lines marked `classical` evaluate the random-oracle terms of Theorem 5 at several session counts, and the least ratio of an attacker's work to those terms. Those with `f=2` allow the repeated faults of Proposition 6. The lines marked `quantum` evaluate Lemmas 8 and 9, and the cost of recording the oracle's calls. The PRF, collision and preimage terms are not included. The lines for opened accounts and for recording take the calls of a session from `device/measure.out`. The script also prints the average number of distinct columns in a few proofs, the bits that the gate's stop index can leak, and the cost of collisions on the bits that the wallet circuit compares (Sections B and F).

## The host

| File in `host/src` | What it holds |
|-|-|
| `lib.rs` | Tweaks, keys, the statement, the trace and its constraints |
| `prove.rs` | The reference prover, which follows Section C step by step. It is not constant-time |
| `verify.rs` | The verifier, which runs directly or as a circuit |
| `wallet.rs` | The wallet relation in a payment with two inputs and two outputs, on the ledger of the crate `payment` |
| `attack.rs` | Recovery of the tag key from two replies with the same masks, by linear algebra |

The target $T$ is SHAKE256 of a label. The lane $(h,\iota,j)$ has the index $h+16\iota+64j$.

The program `wallet` prints `wallet.out`: the size of the circuit and of its proof under the device proof, the host-key variant, a walk signature, two sets of the ladder hypertree, and both verifiers at once. Every line is a real proof. The shapes follow the rule of the program `bench` in blake3-proof, and proof lengths differ a little between runs. `sh times.sh` adds the times, as medians of 21 proofs. Those in `times.out` are three runs on one core of a Xeon 8375C.

`tests.out` records honest proofs under both witnesses, altered replies, provers that deviate at a single point, and cheating hosts. Where a verdict is marked `without`, the named or failing check has been removed to show that this check is the one doing the rejecting. The test `view` holds the challenges constant and computes the rank of the map from masks to the view and one unopened column, with the pad triple and the pad pairs left out. It finds the rank of 2,249 that follows if these parts of the view are jointly uniform, as Lemma 6 says.

## The device

`device/signer.c` is the oracle Approve. It computes the notes' identifiers, the input digest and the sighash, runs the prover twice, and sends the reply through the gate. `rounds.h` has Steps 1 to 9. `kernels.py` writes the assembly, and extends [the generator of the preimage-proof signer](../one-call-device-signatures/device).

No secret is used as an index or decides a branch. Tables hold either public values, or sums of secret words that are read at public indices.

| Script | What it does |
|-|-|
| `measure.py` | Compares replies with the reference, counts cycles, memory and calls, makes a wallet proof from a reply, and compares the address traces of three seeds |
| `faults_gate.py` | Injects one fault per session, without the gate and with it |
| `reuse.py` | Makes the device reuse its masks, and runs the attack |

The scripts build and drive the firmware through `rig.py`, and call the host's programs `reply`, `spend` and `attack`.

## Where it stops

The device has no operating system or drivers, and it does not display the payment. The gate's own code has no defense against faults, and the page's model excludes faults on it. The last two lines of `faults_gate.out` show that one such fault can make it send memory beyond its buffer, with the seed or a key. All seeds, keys and randomness come from fixed generators, those of the wallet proof too. The reference prover's build identifier and randomness are zero unless given. The ledger's trees, its leaves and the fee chain use the same hash domains as the crate `payment`. A transaction has one part and no transparent inputs or outputs. The circuit spends from a checkpoint but does not create one, and the test chain leaves proof checking to its caller.
