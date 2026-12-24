# Scripts for line signatures

These scripts compute figures for [the page on line signatures](../../../notes/signing/aes-line-signatures.md). Each runs with `python3`, and `NAME.out` holds its output.

- `fields.py` checks that both field moduli are irreducible, that the AES field embeds as stated, and the two facts about the map N of Section B. It also samples the fraction of keys with no zero S-box input (Section A).
- `bounds.py` computes the thresholds of Theorem 9 in exact integers, and evaluates Theorems 13 and 15 (Section H). Its key terms are what our reduction guarantees, and the quantum ones are estimates with unit constants.
- `key_terms.py` evaluates the same key terms under adaptive corruption (Section A), and with many keys or with the simulation charged (Section H).
- `counts.py` counts the verifiers' hash calls and the signature's bytes for the three parameter sets of Section H, and the signer's hash calls (Section J).

## The payment circuit

`payment/` compiles the signature and its circuits against [the BLAKE3 proof system](../../shared/blake3-proof/), and proves one payment under each verifier of Section J. The crate `line` holds the signature, `auth` adds it to the payment's rules, and `wallet` proves. `sh run.sh 41` takes the median time of 41 proofs, and wrote `run.out` in ten minutes on one core. `sh run.sh` leaves out the times. The last two rows are the stand-in for Rijndael-256 of Section H. Proof lengths depend on the challenges, so a run can differ by 1 kB. `sh run.sh forge` tries payments that lack a signature (`forge.out`). Keys and the prover's seed are fixed.

## The device signer

`device/signer.c` is the five-phase signer of Section I, for [the Cortex-M4 emulator](../../shared/cortex-emulator/), with kernels in assembly (`kernels.py`) or plain C (`plain.c`). `bash run.sh` takes a few minutes on ten cores, and needs cargo besides the emulator's tools. It first writes `tables.h` (`tables.py`) and `kernels.s`. Seeds, messages and noise are test values from fixed seeds, and the network and the build identifier are constants. Both scripts below use `common.py`, the fields in `field.py` and the Rust signer through `reference/`.

- `run.py` compares the signer with the Rust signer byte by byte on both sets, and counts cycles, RAM and flash. The mean and the 99th percentile combine the measured cost of one try with the geometric distribution of the search for the final counter. It also checks that the wipes leave nothing in scratch memory or on the stack, reports the cost of hashing the firmware (`image_hash.c`), and compares the address and branch traces across eight keys.
- `faults_run.py` mounts the attacks of Section I on the signer, as well as on builds with a single pass and with two plain passes, and after that injects single faults at random. Since the emulator has no memory protection, the seed remains readable in phases 4 and 5, and a fault in those phases can make the signer send secret words.

The Rust signer and the circuit gadget are in [the cell prototype](../../shared/cell-prototype/sigrows), as `src/line.rs` and `src/line_gadget.rs`.
