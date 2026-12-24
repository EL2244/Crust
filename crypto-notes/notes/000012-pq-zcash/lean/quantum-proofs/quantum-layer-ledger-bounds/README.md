# Lean for the quantum bounds from one proof layer to the ledger

These files go with [the quantum bounds for the registry design](../../../notes/quantum-proofs/quantum-layer-ledger-bounds.md). One proves bounds for a single cell of the compressed oracle. The others model the design's ledger and signing device, with rules that are close to the written ones but are not matched to them clause by clause. The page's theorems rest on their written proofs.

## One cell

`OperatorBounds.lean` works in a complex inner-product space, with no model of a run and no tensor products. A cell is a uniform vector $\phi$, an empty vector $\perp$, a phase $O$ and a projector $L$ on a set of values of density $q$. `Kit.cell_bits` shows that every nontrivial character of $n$-bit strings gives one, and `Kit.concrete` does so for any sign function with as many plus as minus signs. `CellInstance.lean` has a cell of 256-bit values (`Kit.cell_256`).

| Theorem | Statement |
| --- | --- |
| `Kit.Cell.cell_leak_reflect` | Lemma 1(a): the squared norm is at most $2q$. |
| `Kit.Cell.hat_stay`, `Kit.offdiag` | The second bound of Lemma 1(b): inside the set, $\hat{U}$ is within $2q$ of $O$, so its off-diagonal part has norm at most $4q$. |
| `Kit.Cell.phys_leave`, `Kit.Cell.phys_line`, `Kit.Cell.phys_keep` | The three estimates of Lemma 1(d): the bound $2q$, in adjoint form; the overlap with $\phi$; and that a query keeps a vector physical. |
| `Kit.Cell.cell_leak_bound`, `Kit.Cell.cell_leak_leave`, `Kit.Cell.cell_leak_stay` | On arbitrary vectors, the squared amplitude that enters or leaves the set is at most $6q$, and inside the set $U$ is within $3q$ of $O$. `Kit.cell_leak_concrete` states the first for a concrete cell. |
| `Kit.Cell.empty_enters` | One query takes the empty cell into the set with probability exactly $q$. |
| `Kit.recursion`, `Kit.orth_accum` | The induction that Lemmas 4 and 5 use to add up their steps, and the step of Lemma 2 for one group. |

The first bound of Lemma 1(b), Lemma 1(c) and the identity of Lemma 1(e) are in [CellLeak.lean](../../recursion/flat-block-seal/CellLeak.lean), which builds on this file.

## The ledger

Hashes are arbitrary functions. Each theorem lists hash inputs that the chain's witnesses name, and holds unless two of them collide. Paths in the forest, the tiles and the cover list hold by definition: a root stands for the list under it.

**No double spend** (`NoDoubleSpend.lean`). The model has ports, checkpoints, covers and eras, and no values. Its hypotheses (`Good`) are these. The lowest anchor, the epoch and the base frontier $f_0$ never fall, and the frontier is at least $f_0$. Ports are chained in order, under one anchor. The key that a node takes from a note's entry filed in its interval is the note's key for that node. Two spends of one note conflict when each is filed at or after the other's frontier. For a table of eras these follow (`Era.OK`) if the same three quantities never fall, the eras are consecutive, a bridge starts no earlier than its era, and each admissible node lies in one era and holds its slot at each of its epochs. On an accepted chain, either two calls of the checkpoint hash collide, or the spend slots name distinct notes, each of which was created (`NoDoubleSpend.no_double_spend`, and `NoDoubleSpend.era_no_double_spend` for a table of eras). A small table meets the hypotheses (`ex_ok`) and accepts spends through a port and through a checkpoint leaf (`ex_spends`). With a collision, a note is spent that was never created (`NoDoubleSpend.collision_wins`). The examples at the end of the file (the chains `atk1` to `atk7`, and a tile fixed before its epoch closed) weaken the rules for ports, bridges, nodes, anchors and closed epochs, and each time a note is spent twice or without having been created.

**The listing rule** (`TileListing.lean`). The specification's rule C6 is the relation `Block` between the states before and after a block. The theorems are for runs from the empty state in which $U$ never falls and each available tile belongs to an admissible node that ends by $U$ (`Run`). They assume that the nodes admissible at an epoch contain it, that each epoch has a unit node that ends with it, and that covers have positive width (`Sched.OK`). The rule then has these properties. It keeps a list of tiles, the *lane*, without gaps or overlaps (`TileListing.invariants`), and its frontier never falls (`TileListing.monotone`). It stops, in exactly one state (`TileListing.terminates`). The listed covers take any note to the frontier (`TileListing.not_stuck`), and each block lists the last single epochs (`TileListing.lane_U`). If validators build every tile and the nodes are nested or disjoint, then a block keeps the lane canonical, in the specification's sense, and moves the frontier to $U$ (`TileListing.native`). The model lists every run of the lane once, where C6 appends the runs that have a new tile, and `TileListing.fresh_tile_rule` shows that C6 misses none.

**The listing facts** (`ListingInterface.lean`). These hold at the design's constants, for any table of eras and any chain of the rule (`Glue.chain_exists`, `Glue.default_chain`).

| Theorem | Fact |
| --- | --- |
| `Glue.listed_closed` | (T1), in part: each epoch of a listed tile is closed, and lies in the tile's node and in one era. |
| `Glue.frontier` | (T2). |
| `Glue.unit_listed` | (T3). |
| `Glue.era_listed` | (T4), when validators build every tile. |

`Glue.listed_ok` passes them on to the ledger: its clock is monotone, and it admits each listed tile that is built from all the entries of its interval, if the ledger's table has each node at each of its epochs. `Glue.design_ok` proves that condition, with the slot clause, for eras of 126 epochs with four label slots. So the default design meets all the hypotheses of `era_no_double_spend`, for any identifiers, labels and checkpoint hash. It accepts a part with a spend that proves absence with a tile, a dummy slot and two outputs, at anchor 7,680 in block 7,682. When validators build every tile, it refuses the same part without the tile (`Glue.design_spends`). Tiles are lists, so the capacity of the trees does not enter.

**Balance** (`BalanceRule.lean`). In this model a part has at most 8 input slots and 32 outputs, its values and its public amount are below $2^{51}$ in size, and its carries are below $2^{63}$. Linked parts then balance in every asset under 64-bit checks, unless two link openings collide (`ValueBalance.tx_balance`). Blocks spend only unspent leaves and existing transparent value, new notes take fresh positions, and the coinbase claims at most the subsidy and the fees that are not burnt. A spend reads the position, mode and $\mathsf{amt}$ of its leaf by definition, and opens the leaf's string, which may be a checkpoint string, to any asset and value with the same hash. A part's fee level is tested only by the ladder, whose two walks must reach the same $w_0$.

Take a chain that starts empty, and in which no two link openings of a transaction collide, nor any two calls of the ladder, of $E$, of the commitment or of the checkpoint string. Its shielded balance is the value of the unspent notes, and other assets have none (`ValueBalance.solvency`). On such a chain the unspent notes, the transparent value and the burnt fees add up to at most what was issued (`ValueBalance.supply`). A chain with hashes of 256 values meets the hypotheses (`accept`). A collision of links, of commitments, of a commitment with a checkpoint string or of the ladder creates value (`ValueBalance.collision_wins`, `ValueBalance.cm_collision_wins`, `ValueBalance.ck_collision_wins`, `ValueBalance.ladder_collision_wins`). If carries may reach $2^{64}$, then 512 linked parts with no input pay out $2^{64}$ (`ValueBalance.carry_bound_needed`).

## The device

These files model parts of [the bound on theft](../../../notes/signing/device-authority-quantum.md), outside its events Forge and COL, and have no probabilities.

**Approvals** (`ApprovalRanges.lean`, `MultiRangeCalls.lean`). The hypotheses are that no two recorded calls of a hash collide and no certificate equals a message, that every signature shown under an honest key was logged and every logged approval passed the device's check, that no leaf or transparent input is spent twice, that a policy belongs to one account, that honest keys certify only honest delegates, and that fees grow with the level. For (d′) the check includes the links and the balance of each part. It also tests that each transparent input under a key that signs in the call has a payer index for which one of the call's ranges answers. A call is logged with all its ranges, and each transparent input under one of the user's own keys was signed in a logged call. The effect commitment and the fee ladder are one hash $w_0$, and an accepted part's level is at most its cap.

| Theorem | Part of Theorem 2 there |
| --- | --- |
| `ApprovalLoss.wBinding` | (a): if each leaf of the policy that is live at the epoch of the spend has an honest key, then the policy has a leaf, live over the epochs of the spend, with an honest key, and each of its honest keys, or a certified delegate, approved this body and this preimage of $w_0$. |
| `ApprovalLoss.chain_loss`, `ApprovalLoss.key_loss`, `ApprovalLoss.covers_cert` | (d): an account whose spends all need an honest key loses at most the sum of the positive losses shown. |
| `ApprovalLoss.dest_chain`, `ApprovalLoss.dest_log`, `ApprovalLoss.closed_of_covers` | (d′): for accounts whose spends all need an honest key, the lines shown account for the loss, with one term for each message. |

Runs with hashes of 65,521 values meet these hypotheses (`loss_met`, `dest_met`, `closed_met`, `cert_met`), and a collision of commitments breaks the bound (`ApprovalLoss.collision_wins`). Other examples, with injective hashes, drop one check of the device (`ov`, `un`, `XO`), one rule of what it shows (`mv`, `twoAcctEx`), or the hypothesis that a policy belongs to one account (`mv` again), and lose more than was shown.

**Re-reads** (`ReadChain.lean`). A device checks each re-read of host data against a hash chain. If the hashes are injective on the recorded calls and the program reads each input name once, then whatever the host does, the session's events are those of an atomic call, up to where it stops (`ReadChain.session`, `ReadChain.device_run_atomic`). `Ex.runs` and `Ex.runs'` are sessions with a hash of 251 values that use every kind of read. With any hashes, a host whose calls do not collide cannot change what the first of their programs shows after the input 5 (`Ex.no_swap`). A program that reads a name twice can be given the older value (`Ex.once_needed`). Button presses and secrets are outside the model.
