# Tests of the further theorems' code against the prototype

These programs run the Lean code of [the page on spending, hiding and upgrades](../../../notes/systems/validator-further-theorems.md) beside [the logged design's chain](../logged-design), in its first stage. They supply what the page reports as tests. The Lean programs are compiled by [`shared/lean-native`](../../shared/lean-native), with $G$ as BLAKE2b and with the processor's product in place of the compiled one, which also shortens the load times. Keys and payments come from fixed seeds. Each `NAME.out` is the output of `bash run.sh NAME`, except `bits.out`. That is the output of `python3 bits.py`, which evaluates the page's bounds at chosen sizes and needs no build.

Build the chain with its proof libraries first (`bash build.sh` in `../logged-design/chain`), and then run `bash build.sh` here. The short names are those of [the design's programs](../logged-design/README.md).

| Part | What it runs |
| --- | --- |
| `signature` | $V$'s check of SLH-DSA signatures against OpenSSL's, on 800 cases |
| `relation` | Every clause of `RelFull` on the witnesses of 24 wallet proofs, and on altered ones |
| `prover` | The wallet prover on the prototype's randomness, the simulator, a payment with fee 0 and one with no approval |
| `builder` | The builder on four of the wallet's payments and on an empty block, judged by $V$ and by the prototype's two validators |
| `closer` | `owed` and the block prover, on five lists of one to five wallet proofs |
| `grab` | `Grab` and `Even` as tests, on three chains and three altered copies of each |
| `limits` | `lim` on the branches of the test chains of [the validator](../lean-validator-trust) |
| `tables` | Each equation of the group proof's tables blanked in turn, under the table tests of $V$ and of $V^+$ |
| `node`, `node_real` | The node on random moves, with placeholder and with real proofs |
| `node_cases` | The node on scripted moves |
| `load_times` | The time to load one branch |

The long parts are `prover`, `builder`, `node_real` and `closer`, at about 8, 3, 2 and 1 core-hours. The others take minutes.

**The prover's randomness.** `tape.cpp` proves a release again with the wallet's own key and writes out the salts and the first 8,192 columns. `Prover.lean` interpolates the rows from those columns and reads the masks from them. The simulator takes its challenges from seven fixed points of $G$, which the prototype's check reads in place of its own when built with `-DTEST`. At fee 0 the two checks differ, since the prototype tests the fee in its check of the proof and $V$ tests it in the ledger rules.

**The relation.** `RelFull` is a proposition. `Witness.lean` restates each of its clauses as a test, and `Grab.lean` does the same for `Grab` and `Even`. No proof ties these tests to the propositions. Seven clauses (`len`, `widths`, `fe`, `u`, `Dp`, `po`, `rem`) hold by the way the witness is read, since they define words that other clauses use. Each of the rest fails on some flipped bit.

**The builder** gets the words of the wallet's plan, so it arrives at the wallet's txid and the payee finds its note. Approvals come from the device in Lean, on the keys of the prototype's devices.

**The node.** `extended.py` equips the prototype with the rules that $V^+$ adds. `node_moves.py` samples moves. For each move it logs whether the move is allowed and whether the extended prototype accepts the records and chain that result. After each load it replays the chain from the beginning. When proofs are placeholders, `later-records/Node.lean` runs a copy of the node that lacks its tests of proofs and circuit files, and moves that only a proof check turns away are excluded. When proofs are real, it runs the node proper and parses the files once on every load. A control takes a rule out of the prototype, after which the verdicts must differ. The block size at which the node aborts depends on Lean's default stack and on the C compiler: with the one that Lean ships, it lies between 16 and 17 MB.
