# The wallet shell

This is the firmware of the signing device in [the recursive design](../../../notes/systems/recursive-design-specification.md) (§7, *Memo* and §15.1 of Appendix A), for [the Cortex-M4 emulator](../cortex-emulator/). It is a C port of `SingleDevice.device` in [the Lean ledger](../../../lean/shared/recursive-ledger/LedgerRules/SingleDevice.lean). It answers the ten requests on one branch row, around any signer that offers [the calls of `signer.h`](../device-kit/).

A run serves one request. The first press opens the seed. The firmware tests its RAM, the digest of its image and its primitives, makes the checks, puts the message in a latch and draws the pages. With the second press the port opens and the signers reply; then RAM is wiped, as are the core registers, the flags and the FPU registers, in which some kernels keep state. The wipe needs the FPU switched on, which is left to the board.

| File | What it holds |
|-|-|
| `main.c` | The order of a run, the self-tests and the wipe |
| `requests.c`, `bundle.c`, `lane.c`, `account.c` | The ten requests, the checks of a bundle and its memo, the transparent pool, keys and cards |
| `request.c` | Reading. The request stays with the host and is read in pages of 1 kB. The device keeps the digest of each page, and refuses a page that differs from its first reading. The signer reads its own part of the request (`aux`) for itself |
| `screen.c`, `hash.c` | The pages and the tagged hashes |
| `board.c` | The modelled hardware: button, seed store, latch, screen and port |
| `wallet.py` | The host's side: keys, addresses, plans and the bytes of each request |
| `shell.py` | Links a signer into the shell and runs requests; `batch.c` runs many without counting cycles |
| `cases.py`, `signer_toy.c`, `lane_toy.c` | The honest, hostile and damaged requests of the tests, and the stand-in signers that the tests link |
| `lean/` | The Lean device as a program that reads the same bytes |

A request has at most 65,279 bytes, 16 payees, 128 outputs and 128 transparent outputs. A refusal reports the number of the check, or a code of `shell.h`. Compiler switches adapt the shell to signers that test themselves (`SIGNER_TESTS`), derive their own keys (`SIGNER_ACCOUNT`), prove knowledge of a key (`KEY_PROOF`) or lend their memory as a stack (`STACK_IN_WORK`). With `KEY_CHAIN`, the message of a key proof is the SHA3 hash of the chain's start and the transaction id. `ROWS` is the number of signature checks in a group, `B3_MAXD` the depth of BLAKE3's stack, and `TWICE` runs all checks twice. For tests, `MEASURE` reports the stack and the bytes read, and `TRUST_REREAD` turns off the test of a page's digest.

| Program | What it shows |
|-|-|
| `python3 test.py` | A refusal for each check, the KEM against the package cryptography, presses, an altered second reading, self-tests, wiping of RAM and registers, the largest requests, and that removing a check is noticed, but for the eight in `test_kept.txt` |
| `python3 lean/build.py ../../../lean; python3 agree.py 2` | The same refusals, screens and replies as the compiled Lean device, on honest, hostile and damaged requests. The argument is a Lake project with Mathlib |
| `python3 skips.py` | What skipping one instruction of the shell gives an attacker |

Each program's output is in the `.out` file of its name. Seeds, keys and the device's random word are fixed test values. The programs need the emulator's tools and the Python packages blake3, pycryptodome and cryptography. The cost of whole firmware is in [the specification's folder](../../systems/recursive-design-specification/).
