# An implementation of the 22 kB proof

This code implements the proof of [Shortening a device's proof from 30 kB to 22 kB](../../../notes/signing/shorter-device-replies.md). The wire form has 21,872 bytes, or 21,760 without `rk`, and the three digests bring the reply to 21,940. It is a prototype with test keys: the C++ prover is not constant time, and no prover here is safe against faults.

## The folders

`approval/` has the prover, unpacking and Check in `short_proof.h`, built on the headers of [the 30 kB proof](../../systems/logged-design/chain/approval), and exported by `library.cpp`.

- `sh run.sh` tests honest proofs, flipped bytes and seven false provers (`test.cpp`), computes the round errors (`errors.py`), and runs a Python verifier on fresh proofs (`verify.py`). The output is in `run.out`.
- `sh run.sh rank` tests the ranks that hiding needs, at a small size (`rank.cpp`). The output is in `rank.out`. Control 0 is the real prover. The other controls spoil a point or a mask, and should lose rank.

`checks/` has a second prover and verifier in Python, which compute every weight from its definition. Run `sh run.sh` there after `approval/run.sh`. It compares proofs, verdicts on false proofs and the library's exports with the C++ code, and computes the ranks at full size and the round errors. The output is in `run.out`, where `bad 0` is the honest prover.

`device/` has the prover for a Cortex-M4. `python3 run.py` generates its kernels and tables, runs `prover.c` on [the emulator](../../shared/cortex-emulator), and compares its proofs with those of the C++ prover. The output is in `run.out`. Its first two runs are the builds for 45.6 kB and 35.3 kB of RAM, stack included, and the two with `-DNOSW` show how much stack they use. The figures are for the prover alone, with its inputs in memory, and depend on the compiler.

## Names

The C and C++ files share their types with the 30 kB proof, and keep its short names.

| In the code | On the page |
|-|-|
| `top` | subroot |
| `coin` | challenge |
| `stub` | the three digests |
| `pc` | the commitment `rk` |
| `nc` | the length of the co-path |
| fit R | the test that a column fits `R` |
| port, in `device/` | the device's link to its host |

Quarters are numbered from 0.

## Requirements

The code needs g++ on x86 with AVX2 and PCLMUL, and Python with numpy and pycryptodome. `device/` also needs the Python package blake3, and the tools that the emulator lists.
