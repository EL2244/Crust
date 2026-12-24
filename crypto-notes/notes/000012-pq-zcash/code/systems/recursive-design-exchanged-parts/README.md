# Code for the recursive design with exchanged parts

These programs support [the page on exchanging the design's parts](../../../notes/systems/recursive-design-exchanged-parts.md). Each script's output is stored beside it in a `.out` file. The Python scripts need numpy, and the signers are for test keys only.

## `slh-counts/`: how many hashes an SLH-DSA verifier needs

The counts take the digits of a signed value as uniform and independent, and compute the checksum digits from them.

- `python3 slh.py law` prints each parameter set's signature size, the mean, spread and tails of its number of chain steps, computed exactly, and its other hash calls. `python3 slh.py vec FAMILY SET COUNT` writes test vectors.
- `python3 calls.py` compares ways to lay the chains out in a circuit: every chain at full length (`fixed`), all chains end to end (`tape`, whose longest case is `worst`), and slots of graded lengths (`stair`). It sizes the last two for several probabilities that a signature does not fit.
- `python3 plan.py 28` fits a staircase for SLH-DSA-128f into 28 copies of the circuit's signature region, which hold 7,728 steps. Each line starts from a different target and then spends the room left over. The best lines bound the probability of not fitting by 2^-77.1, which is the page's 2^-77.

## `slh-recursion/`: SLH-DSA inside our own recursion

This is row 3 of the page: [the recursive design's prover](../../shared/recursive-proof/) with SLH-DSA-SHA2-128f as the signer. It adds two circuits. `sl` verifies a signature in 28 copies of a region of bit constraints, and `fw` verifies `sl` and folds its claims. The circuits `null`, `sgx` and `rl` then take `fw` as a child in place of each signature check.

- `src/region.rs` and `src/leaf.rs` write the constraints of `sl` in the order in which Lean's `RegionBitRows` and `GlueText` read them. `src/route.rs` has the staircase of `plan.py` and the switches that take each chain to its slot.
- `run.sh seeded` (81 kB) and `run.sh cube-root` (128 kB) lay out the eighteen circuits, plant faults, count the signatures that fit, and run the test ledger to block proofs. A line that starts with `lie` is a table with one false claim, such as a larger digit or a chain in a slot too short for it, proved by a prover that does not stop. The lines on a thief put a valid signature under another key in the owner's place.
- `times.sh` gives the medians in `times.out`, in seconds on one core. Five such runs differ by up to 9%. Each step includes its witness and its final check.
- `check.sh` runs Lean's mechanical check on the files of the 81 kB variant. Lean has no such check for the 128 kB variant, whose two new shapes come from `shapes.py`. The files of the region and of `sl` are the same in both variants.
- `vectors.py` compares the signer with `slh-counts/slh.py` and with OpenSSL 3.5.

The time that sorting and routing take depends on the signature.

## `poseidon-signer/`: the CAPSS-style signer

This signer follows Feneuil and Rivain's [CAPSS](https://eprint.iacr.org/2025/061) and [SmallWood](https://eprint.iacr.org/2025/1085), with our own parameters. It uses Poseidon2 over the prime 2^31 - 2^24 + 1, with Plonky3's round numbers and matrices, and an extension field of degree `D` = 5 or 8. Its unforgeability is an assumption. There are two parameter sets, and the page quotes `set=c`, shown in the outputs as `pr: false` or `pr 0`.

- `test.sh` prints sizes and the error of each round, runs a cheating prover against each of twelve checks, and computes the ranks on which hiding depends.
- `sizes.py` lists candidate parameters.
- `device/all.sh 5` (or `8`) builds the signer for a Cortex-M4, runs it on [the emulator](../../shared/cortex-emulator/), and compares its signatures byte for byte with the Rust signer's. It needs `llvm-objcopy` as well as the emulator's own requirements.

In `degree5.out` and `degree8.out`, a summary line starts with the degree, the parameter set, the tree level kept in memory, and whether the device signs in two passes. Cycles are modeled, in millions. They are given without the grinding, and then with the cost of the expected number of tries. The page quotes the two lines with 17 runs, both in two passes, at 127.7 and 179.9 million. The line that says `equal None` is a deliberate fault: an input bit is flipped between the two passes, the device notices, and it sends no signature to compare.

## `fold-free/`: a recursive step without folded claims

This models a step of our own prover that verifies its children in full, with a side proof for the values of the circuit's matrices.

- `model.py` counts hash calls and bytes, and estimates relative proving time. The two weights of the time model are fitted to the measured steps of three variants of the recursive design, within 0.08 of a step. The sizes of the circuit keys are estimates.
- `close.py` searches for parameters at which the recursion closes. The page's figures, 1.04 to 1.11 times the bytes and 1.1 to 1.3 times the time, are the first lines under `side proof, joint`. The times are for the main proof, without the side proof.
- `variants.py` tries other ways to check the matrices, with estimated costs for each, and sizes the block proofs.
- `sumcheck_bench.c` times the side proof's sumcheck on random data.

In the outputs, `L`, `P` and `K` stand for the 81, 104 and 128 kB variants.

## `folding-sizes/`: what a folder hands on

`sizes.py` compares the messages of one fold with the witness that the next prover needs. It uses the parameters in Table 7 of [Osadnik](https://eprint.iacr.org/2026/1809) and Remark 4.18 of [Dall'Ava](https://eprint.iacr.org/2026/1857).
