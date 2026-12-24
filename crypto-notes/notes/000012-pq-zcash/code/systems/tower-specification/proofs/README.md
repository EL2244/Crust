# Proofs for a block of payments

`bash all.sh WORK` makes the inputs that the tests and timings of the tower's other folders take. It needs GCC, Rust, Python 3 and a processor with AVX-512, GFNI and VPCLMULQDQ, but not Lean. On twelve cores it takes about ten minutes, 12 GB of memory and 3 GB of disk. `shared.sh` does the same once for several copies of the code, and links `work` in this folder to the result.

| In `WORK` | What it holds | Made by |
|-|-|-|
| `circuits` | The circuits of V and S, with their witness programs | [`../circuits/make.sh`](../circuits) |
| `files` | The circuit file `image` and its parts | [`image/compile.py`](../../proof-tower-machine-checks) |
| `payments` | The witnesses of 6,144 payments, their list and the table of anchors | `payments`, in [the ledger](..) |
| `records` | The two wallet proofs of each payment | `wallets.sh`, which runs `pay` in several processes |
| `blocks` | Six batches, and the statements of blocks of several sizes | `blocks.py` |

`pay.cpp` does what a wallet does after approval: the history proof, the two tables, the two proofs and their checks. It prints the time of each part. Its masks come from a fixed seed, and `blocks.py` fixes the salts of the batches, so that the files can be reproduced. `relay.cpp` tests that a wallet proof's last five nonces are the least that win. To prove and check a block of 910 payments, run this in `WORK`, with the program of [the block proof](../../../short-proofs/short-tower-block):

    block-proof prove files/image blocks/statement.910 proof blocks/batch.0
    block-proof verify files/image blocks/statement.910 proof
