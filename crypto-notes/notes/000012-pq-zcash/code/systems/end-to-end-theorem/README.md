# A shielded ledger with one end-to-end theorem

Scripts for [the page](../../../notes/systems/end-to-end-theorem.md). Each runs under `python3` with no arguments, and its output is in the `.out` file of the same name.

- `bound.py` evaluates the ledger's bound with long digests, for ideal oracles and under the page's hypotheses. It takes the round errors of Appendix E, the long block proof's error and the time-T terms as inputs, gets the short block proof's error from `short_block.py`, and rounds bits down.
- `late_loop.py` runs the recursion of Lemma 2 for each parameter set. It needs NumPy.
- `long_block.py` gives the grinding and opened columns that bring the long block proof's layers and opening to errors of 2^-128, and counts the proof's bytes. Its last line applies the count to the batch proof of the batching page, whose prototype [gives](../../recursion/cross-prover-batching/timings.out) 657 kB.
- `margins.py` evaluates the companion's bound for short digests, and for the wider variant with one kind of value left at 32 bytes.
- `plain_wrap.py` estimates the bits left when the bodies can be read only by rewinding the block proof.
- `rank_test.py` samples the key proof's rank test at 29 and 30 points. It needs NumPy and runs for about two minutes.
- `round_errors.py` evaluates the round errors of Appendix E, and the first round's error with SHAKE256.
- `short_block.py` lists the short block proof's parameters for 64 to 8,192 cells, and evaluates the quantities in Theorem S of its page. It takes the opening and the keel from [`shapes.py`](../../short-proofs/short-block-proof/shapes.py).
- `variants.py` gives the further figures of Appendices C and D: the least widths, the ceiling with 32-byte values, and the wider variant, whose proof errors are inputs. It uses `bound.py` and the companion page's [`bits.py`](../ledger-theorem-no-oracle/bits.py).
- `wallet_sizes.py` counts a cell's bytes on chain, its upload and the hash calls that check it.

## The key proof

`key-proof/` has the four-round key proof of Appendix E on TurboSHAKE256. `prover.c` is the device's prover, for [the Cortex-M4 emulator](../../shared/cortex-emulator/), and `host.c` builds it for an ordinary computer. Both are built with [the device kit](../../shared/device-kit/), and `tables.py` and `kernels.py` write `tables.h` and `kernels.s`. `verify.py` is a verifier written separately. `NP=10 bash run.sh` runs in roughly fifteen minutes on ten cores and needs the Python packages blake3 and pycryptodome.

- `run.py` verifies proofs for each parameter set, compares the device with the host, and counts cycles, RAM and flash. Sets 127 and 128 are the two grinding schedules of the wider variant. It then flips bits of a proof, and runs provers that deviate in one place.
- `forge.py` makes a forgery for each check of the verifier, which that check refuses and which passes without it.
- `faults_run.py` injects single faults. The device proves twice, and sends a piece of 512 bytes only if both passes agree on it. The script looks in what was sent for the seed, the secret key and the key from which all masks follow.

The page leaves these choices open. A reply is the key of the chain, $rk$, the four nonces with the messages $\mathsf{g}$, $P$ and $z_1,z_2,z_3$ between them, the opened leaves with their siblings, and the stub. A leaf is a 32-byte salt and the column's 96 elements of $B$, four of them for $U_0$, stored coordinate by coordinate. The first root hashes $rk$ and the strata's roots. $G$ is BLAKE3, keyed by a hash of the identifier, the round, the sighash, 32 bytes of the previous answer and the earlier digests. The rank test is run in its dual form: no nonzero binary sequence of length 32 obeys the recurrence whose roots are the opened points.
