# The AES-256 proof signature in a ledger, on a device and inside a circuit

Code for [Sections S9 to S12](../../../notes/signing/aes-proof-signature-flat-design.md). Run each script in its own folder. `NAME.out` is the stored output of `NAME.py` or `NAME.sh`. The reference signer, the emulator's harness and their requirements are in [`../../shared/aes-signer`](../../shared/aes-signer/).

## The flat design (S9): `flat/`

- `prices.py` computes the work at which the classical bounds reach 1/2 and 2^-20 with ideal oracles, and the uploads and on-chain bytes of each signer, from the formulas in [`../../shared/flat-counts`](../../shared/flat-counts/).
- `rows.sh` makes four signatures and runs `rows.py`, a model of their verifier in the wallet proof's rows. One of its negative tests flips a cell of a dummy gate, which nothing reads, and so reports "7 of 8".

## Comparisons and sealed forms (S10 and S12)

- `counts/line_signature.py` computes bytes, hash calls, cycles and RAM for [our AES line signature](../../../notes/signing/aes-line-signatures.md) with AES-128 and with Rijndael-256. Its cycles come from a model.
- `options/` (`bash run.sh`) implements sealed signatures with the simulator's branch (formats 12 to 15) and the tag form (16 and 17), which lie outside the byte format of [Section S1](../../../notes/signing/aes-proof-signature-hiding.md#s1-byte-specification). It also runs formats 1 and 2 on SHA-256, for [Section S8](../../../notes/signing/aes-proof-signature-quorums.md#s8-transparent-spends).
- `options/costs.py` runs `seal_cost.c` on the emulator to count the cycles for one sealed leaf. From these it computes the hash calls and cycles of the sealed forms, and it evaluates the bounds of Section S12.

In `options/run.out` and `flat/rows.out`, the `aes` counter records agreement with OpenSSL. That comparison is skipped for the basic signature (`rel 1`), so those lines show `aes 0`. Its key is compared with OpenSSL in `../../shared/aes-signer/test.cpp`.

## The device and faults (S11)

Both folders run on [an emulated Cortex-M4](../../shared/cortex-emulator/), and their counts depend on the compiler. The signers run bare, in the test frame of `../../shared/aes-signer/device` or in [the wallet shell](../../shared/device-shell/).

- `device/` (`python3 run.py`) holds six signers on suite C, whose hash is one BLAKE3 compression keyed by data: the basic signer, one-bit tables, the rerun schedule, hidden key, hidden key with streamed weights, and the formats without grinding. The last can also use TurboSHAKE's 12-round Keccak permutation. The script compares their bytes with the reference signer's, and counts cycles, flash, RAM and distinct traces.
- `device/hidden/` is the signer for P5 and P4, the hidden-key instances of [Section S1](../../../notes/signing/aes-proof-signature-hiding.md), that starts from the seed and computes the commitment itself, with or without self-tests. It sets the inputs `om` and `rest` of part 9 to zero. `python3 whole.py` in `device/` runs it alone, and runs it and the two signers of `faults/` as whole wallet firmware. `hidden/planted.py` plants single faults in it.
- `faults/` (`bash run.sh`) injects sampled faults into our signer with self-tests (`tested.c`) and into the rerun schedule (`rerun.c`). Neither is safe against faults: refusals, running time or two equal faults give the key. `sweeps.sh` reads the key from the time of the reply, and tries every instruction as a lasting skip. The samples are small, and keys are sought by one method, so the counts of recovered keys are lower bounds.

The scripts use these switches.

| Switch | Effect |
|-|-|
| `VEC` | Takes the build name from the test input instead of hashing the firmware, so that outputs can be compared with the reference |
| `NOSW` | Skips wiping the stack, so that its depth can be measured |
| `KAT`, `KM` | Add the known-answer test on that many columns, and choose its message |
| `FIXC` | For the trace test, holds public values equal across keys. The challenges ignore the messages, and one operand, the padded message of step 4, is replaced by a challenge. That message is sent in the signature |
| `NOCMP`, `NOIMG`, `NOLATE` | Controls for the fault runs, which remove the comparisons, the firmware's hash and the late tests |
| `NOLEAST` | A control with one routine for the last search and no check that nonces are least |
