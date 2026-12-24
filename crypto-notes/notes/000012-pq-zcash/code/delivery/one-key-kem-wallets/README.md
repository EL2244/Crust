# Code for the one-key memo

This folder has the memo of [the scanning wallet with one key per account](../../../notes/delivery/one-key-kem-wallets.md), and the script behind that page's figures. It uses [the diversified KEM](../diversified-kem/), so run `bash gen.sh` there first. The programs need gcc, clang and Python with the blake3 package, and the widest build needs an x86 core with AVX-512.

- `memo.c` derives accounts and addresses, writes entries, and reads them for a wallet of eight accounts: by full trials, by the shared trial, and by the shared trial with the owner test. The ledger's hash is tagged BLAKE3, with the tags and inputs of [the specification](../../../notes/systems/recursive-design-specification.md) and of [the Lean definition](../../../lean/shared/recursive-ledger/LedgerRules/DiversifiedKemMemo.lean). The first stage hashes for all eight accounts at once.
- `memo_reference.py` computes one address and one entry in plain Python.
- `bash run.sh test` runs `memo_test.c` and writes `test.out`. On six builds it compares `memo.c` with the Python values, pays every account, and offers the readers seventeen kinds of entry that they must refuse. The three readers must agree throughout. A last test gives two accounts the same lattice secret, so that only the address word keeps their masks apart. Ten builds with one planted fault each, listed at the top of `memo.c`, all fail a test.
- `bash run.sh timing` runs `memo_timing.c` and writes `timing.out`, with times per entry for bundles of four actions. The two programs share `memo_common.h`, which draws keys and payments from a fixed stream.
- `python3 costs.py` computes sizes, daily figures and the values of the bounds (`costs.out`).

[The leak tests](../../../bench/ct/README.md) cover the three readers.
