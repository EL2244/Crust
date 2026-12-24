# A validator in Lean, run on real blocks

These programs go with [the Lean validator and its safety theorem](../../../notes/systems/lean-validator-trust.md), and with [the supply reduction](../../../notes/systems/lean-supply-reduction.md). They compile both validators, hand them the circuit files and blocks of [the prototype](../logged-design/chain/), and compare the verdicts.

    bash run.sh             # all steps, some hours on a few cores
    J=8 bash run.sh chains  # one step, on 8 processes

Each step writes a file `STEP.out`, and the exit status is 1 if a comparison fails or leaves a block out. The programs need Lean, what the prototype needs, and about 20 GB of memory. [The folder on native builds](../../shared/lean-native/) says how Lean code is compiled. Keys and chains come from fixed seeds, and counts move a little with the compiler.

| Step | What it does | Files |
|-|-|-|
| `chains` | Makes chains of the first stage with real proofs from the prototype's suites, random walks and honest wallets. Alters their blocks. Sets the verdicts of both Lean validators and of the prototype's second validator beside those of its first | `chains.sh`, `honest.py`, `alter.py`, `export_files.py`, `compare.sh`, `judged.py`, `tally.py`, `Validate.lean` |
| `busy` | A chain with fuller epochs | `honest.py` |
| `shapes` | One block for each shape of block proof that a list can reach | `shapes.py` |
| `spoiled` | Block proofs with right Merkle paths to a wrong table, in each tree | `spoiled.py` |
| `salted` | The same comparison with a fresh salt in the oracle | `salted.sh` |
| `device` | The theorem's device against the prototype's approval proofs | `device_trials.py`, `Device.lean` |
| `claims` | The statement's notes, accounts and plans against the wallets', with five altered openings as controls | `Claims.lean` |
| `limits` | Files that load although no payment fits them, a scheduled second stage, the stack, junk blocks, and the cost of the two tests of a column | `limits.sh`, `unsatisfiable.py`, `junk.py`, `Rename.lean` |
| `scan` | The main lines of the two scans in the Lean folders: flags such as partial or unsafe on the validators' code, the places that read the oracle, and the hashes that the tests of a column reach | |
| `times` | Seconds on one core, against the second validator | `times.sh` |

The drivers call the validators' own `step` on one block at a time, which the theorem `after_snoc` allows, and keep a state for each block taken. They drop the report after each block, so its caps on length are not exercised, and they skip the load tests on the altered copy of a chain. Only taking or refusing is compared, and not the reason. About half of the altered blocks fail to parse, a third reach the block proof, and 2% only change the miner's reward and are valid.

`bits.py` stands apart, and runs by `python3 bits.py`. It evaluates the theorem's bounds under the hypothesis on collisions, at success probabilities 1/2 and $2^{-20}$, and checks that the bound on theft passes 1 by $T=2^{115}$. It also gives the pseudorandomness terms when guessing a key is the best attack, the loss of a hybrid down to one key, the effect of many keys, of trying many genesis records and of guessing the victim, the bounds at $T=2^{91}$, and the cost of the payer in the clause `Takes`.
