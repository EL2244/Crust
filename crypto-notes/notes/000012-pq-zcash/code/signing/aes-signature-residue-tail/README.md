# Code for the residue tail and suite K

These programs accompany [two variants of the AES-256 proof signature](../../../notes/signing/aes-signature-residue-tail.md). The reference signers are not constant time. Each `.out` file is a stored output.

| Folder | Section | Contents | Run |
|-|-|-|-|
| `reference/` | 2, 3, 8 | Signer and verifier of the second form. Tests of acceptance, flipped bytes, false witnesses and the rank of the view, and times beside the first form's | `bash build.sh; bash run.sh; bash times.sh` |
| `sizing/` | 2 to 4, 8 | Bits of the classical and quantum bounds, round errors, counts of nonces and queries, bytes of the first form on test M, parameter searches and a toy over GF(16). `cut_and_lists.py` gives the firmware's rates of refusal and two terms for short digests | `bash run.sh; python3 cut_and_lists.py` |
| `nonce-free/` | 4 | Suite K (formats 69 to 74, and 75 to 80 with walks), a Python verifier, the outer bytes of a hidden key, and the verifier as a circuit (`payment_rows.py`) | `bash build.sh; bash run.sh` |
| `device/` | 5 | Cortex-M4 signers for shown keys, hidden keys and suite K, and the first form with a check of the columns. Emulated cycles, flash and RAM | `bash build.sh; python3 cycles.py`, after `reference/build.sh`. In the wallet shell: `python3 whole.py; bash wallet_faults.sh`. In the test frame: `bash frame_faults.sh` |
| `circuit/` | 6 | The second form's verifier as a circuit for several signatures. Hash calls, a check of the layout, forced errors and false witnesses | `bash build.sh; bash run.sh` |
| `steps/` | 6, 9 | The recursive design's circuits with the first form's checks, compiled from the Lean text by [the design's code](../../shared/recursive-proof). Hash calls, how many checks fit, and Lean's mechanical checks of the circuit files | `bash run.sh` |
| `faults/` | 7 | Two symbolic machines of the guarded schedule, without and with the wallet shell | `bash run.sh` |
| `guarded/` | 7 | The guarded firmware for format 85, a model of the core with memory protection and a timer, and fault campaigns (`campaign.py MODE n`) | `bash build.sh; bash run.sh`, after both scripts of `reference/` |

`python3 kernels.py` in `device/` rewrites `kernels_k16.s`, `kernels_k8.s` and `tables16.h`, and `python3 tables.py` in `guarded/` rewrites `tables.h`.

Run each script from its own folder. Libraries are under `../../shared`. The script `sizing/quantum.py` takes the inverter's circuits from `../aes-proof-signature-hiding/quantum`. Set `BLAKE3` to the folder of the BLAKE3 C sources, and `LLD` to an `ld.lld` that links for ARM. The C++ programs need AVX-512BW and OpenSSL. The Python programs use numpy, blake3 and pycryptodome; `guarded/decoder_test.py` runs `qemu-arm`.

## Names

The code follows the ASCII names of the byte format, and calls a challenge a *coin*. The string `LS-AES` is the scheme's name in its hash tags. Formats 92 to 102 in `reference/formats.txt` are further trade-offs between size and signing time. Relation `P4` in `relation.h` is the hidden-key relation with an AES-128 blinder, from Section S1 of [the supplement on hidden keys](../../../notes/signing/aes-proof-signature-hiding.md).

The switches `FIX` and `FIXC` make the challenges independent of the messages, for the rank and trace tests. A *control* is a build or run with a protection removed on purpose (`NOCMP`, `BRK`), to see whether a test notices.

## Reading the outputs

**Cycles.** The figures of `device/` and `guarded/` come from a model of the core with no wait states. They depend on the compiler, as do the time bounds in `guarded/bounds.json`. The signers of `cycles.py` run alone, and its format 82 includes the check of the columns. Those of `whole.py` run in [the wallet shell](../../shared/device-shell/). The signer for format 89 sets the inputs `om` and `rest` of Section S1, part 9, to zero. The guarded firmware has no shell. It takes its request as 26 words from the host, and has 35 cells.

The cycles that `sizing/model.py` and `sizing/deep_trees.py` print are estimates, which steer the searches for parameters. The latter adds a constant fitted to four emulated sets.

**Unhashed words.** `circuit/hashed_words.out` lists the free words of a circuit that enter no hash call. There are three kinds. Those tagged `hb` are the bits of challenge words, which constraints tie to those words, and one flag for each signature that says whether its check is in use. Those tagged `upper` are the flags that say which shared upper nodes are checked. The one tagged `hv` for each signature is an inverse, which shows that the opened positions are distinct. The field `delay` shows that every message of the shared rounds is hashed in the round in which it is sent. The circuit does not read padding bytes, nodes under a cleared flag, or whether a nonce is the least one.

**Symbolic faults.** The machines have finite lists of faults: one faulted cell or word, one arbitrary copy of the code, jumps, and pairs of cells. In `shell_machine.py` the noise word `A` is swept in a run of its own, with the option `noise`. The last lines of each output are controls and pairs of faults, which are expected to report findings.

**Emulated faults.** `guarded/campaign.out` is a small sample, with lines cut at 300 characters, and `sample.out` a larger one. Two equal faults give the key of this firmware. `weaknesses.out` shows the glitch at reset, the held bit of RAM and the flipped bits of flash of Section 7. In `device/`, the switch `ONCE` of `column_check.c` is a control that signs in one lane and relies on the check before sending (`frame_faults.sh`).

`guarded/decoder_test.py` runs random instruction encodings on our model of the core and on QEMU's Cortex-M4. The two agree on 56,731 encodings; on 80,718 both trap. Among encodings that the architecture defines, they differ on 60 that write an unaligned value to the stack pointer, whose low bits the model keeps, and on three unaligned exclusive loads, which the model lets pass. They also diverge on 4,393 unpredictable encodings, and the model omits 2,264 others, most of them signal-processing instructions. A faulted run that lands on such an encoding may therefore behave differently on a real core. The stored output has the counts, and the script also prints examples of each kind.

## Credit

The carry-less product in `guarded/cells.c` uses the method of Thomas Pornin's constant-time GHASH in BearSSL.
