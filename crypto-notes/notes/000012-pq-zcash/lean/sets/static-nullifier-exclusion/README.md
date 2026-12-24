# Static nullifiers, with exclusion proved by anyone

This folder goes with [the page of the same name](../../../notes/sets/static-nullifier-exclusion.md). It models the cell design's consensus rules on real BLAKE3 digests, in the standard mode. The main result is that, barring the bad hash events described below, a validator that prunes its nullifiers into tries accepts only what a validator with the whole set would accept.

There are three validators. `CReach` keeps the unpruned set, which the names here call *native*. `QReach` keeps roots and windows. `PReach` does the same, and takes its facts from stamps over the circuits' assignments. Each of the three belongs to one consensus branch, with one note-tree depth, one kind word in the statements and one set of circuits and prices. A circuit may list several signature algorithms, and each action of a cell uses one of them (`Rel2`, in `LedgerRules/PerCellCircuitRun`).

`UReach`, `QUReach` and `PUReach` are the same validators across upgrades. In them the circuits, their signature algorithms and verifiers, the kind word, the depth, the prices and the subsidy are set per height. The hash keys, the commitments' matrix, the number of shard digits, the cell relation and the numbers in the validators' rules do not change.

| Theorem | File | What it says |
| --- | --- | --- |
| `qrefine`, `no_double_filing` | `LedgerRules/PrunedValidatorRefines` | A chain that the pruned validator accepts is valid with the unpruned set, so no nullifier is filed twice |
| `native_accepted` | `LedgerRules/NativeAcceptance` | A chain that is valid with the unpruned set is accepted by the pruned validator, with no update items |
| `path_exists`, `no_double_filing_paths` | `DigestLedgerStamps/PathExistence` | An unfiled nonzero value has a path of at most $85-c$ levels under every root held for its shard, where $c$ digits name a shard |
| `step_exists`, `item_exists` | `DigestLedgerStamps/PathExistence` | An insertion step exists at full depth for a nonzero key that is absent from a list of distinct nonzero keys of its shard. In a state that the pruned validator reaches, an item of 16 keys has a witness once the 256 keys from the pointer on are 192 blocks old, unless its new root is zero |
| `evidence` | `DigestLedgerStamps/EvidenceExists` | In every state that the pruned validator reaches, a transaction that the unpruned set accepts passes its tests (`Passes`) with raw paths |
| `supply_cr` | `LedgerRules/DigestSolvency` | Unspent notes are worth at most the pool, and two openings have the same leaf exactly when they have the same nullifier |
| `spent_once_cr`, `spent_once` | `LedgerRules/DigestSolvency`, `DigestLedgerStamps/EvidenceExists` | No two accepted actions open the same leaf, and an action with value opens a leaf of the note tree, for the unpruned set and for the pruned validator |
| `exact_cr` | `DigestLedgerStamps/ExactPoolEquality` | Leaves are distinct, and the pool equals the value of the unspent ones |
| `exact_qt` | `DigestLedgerStamps/EvidenceExists` | The same for the pruned validator |
| `auth_cr` | `LedgerRules/AcceptedRunAuth` | The cells of an accepted transaction form one run of the balance and quorum rules, and a nullifier fixes its note's policy |
| `upgrades`, `spent_once_u` | `DigestLedgerStamps/BranchUpgrades` | The conclusions of `exact_cr` and `spent_once_cr` hold across upgrades, with the unpruned set |
| `padded_root`, `close_member` | `DigestLedgerStamps/PaddedTieredTree` | A note tree of padded block roots meets the rule for closing a block, and every leaf then has a path |
| `upd_sound`, `unode_sound` | `DigestLedgerStamps/UpdateNodeSoundness` | If an update circuit passes a mechanical check, then each of its valid assignments gives witnesses for the relation Update. A step there fixes its new root only if no zero precedes a key in the opened leaf, which holds under the root of a list of distinct nonzero keys |
| `built_all`, `no_double_filing_built` | `DigestLedgerStamps/StampValidator` | The pool equality, no double filing and the existence of paths hold for the validator that reads stamps |
| `qrefine_upgrades`, `no_double_filing_upgrades`, `spent_once_upgrades`, `exact_upgrades`, `paths_upgrades`, `item_upgrades`, `evidence_upgrades`, `built_upgrades` | `DigestLedgerStamps/PrunedUpgrades` | The conclusions of `qrefine`, `no_double_filing`, `spent_once`, `exact_qt`, `no_double_filing_paths`, `item_exists`, `evidence` and `built_all` hold across upgrades |
| `native_upgrades` | `DigestLedgerStamps/PrunedUpgrades` | The same for `native_accepted`, for every $c$, with bad events that concern the empty trie alone. So branches with pruning off are part of a chain of `QUReach` |

Witnesses are given, and the signature hash is an arbitrary value. The theorems in the table that start from a state of a validator that prunes take $c\le 68$, and the caps on path bytes and update items are not modeled.

The theorems on chains take the soundness of the cell circuits as a hypothesis (`C.ok`), which `circ_ok` derives from a mechanical check of the circuits, given that an accepted proof comes with a satisfying assignment, that the signature test is its gadget's, and that algorithm numbers fit in 64 bits. That check is for a circuit with one signature algorithm, for which `Rel2` is the cell design's relation `Cell.Rel` (`rel2_self`). For a circuit that lists several, `C.ok` stays a hypothesis. In it, even a signature check that counts for nothing passes the verifier of its action's algorithm. [Rule A3](../../../notes/systems/cell-design.md#a7-the-cell-relation) of the cell relation does not ask this, but a filler for that verifier can be read in place of the checked values (`refill`). The theorems on stamps also take the steps of the recursion as hypotheses.

The mechanical checks are Lean functions of a circuit's rows (`Cell.check`, `checkU` and `checkN`), and that one accepts a given circuit is a hypothesis of `circ_ok`, `upd_sound` and `unode_sound`. `DigestLedgerStamps/UpdateRun` runs `checkN` in compiled code, and it [accepts](../../../code/systems/cell-design/circuit-checks/standard.out) the prototype's three update circuits, for which no satisfying assignment is shown.

No hash function is assumed to be injective. Where a theorem needs the hash, it concludes that its property holds or that a bad event occurs among the hash inputs that it names. The bad events are a collision under one key, a preimage of zero and, for stamps, an input of the map that hashes to a padding value, which is zero (`op_zero`). For an update circuit in a stamp, the named inputs include those of the tree over its items, and the theorems hold for every such tree that has the circuit's root. A preimage of zero under the key `td` is the wallet proofs' *simulation trapdoor*. Nobody generates one, and whoever found one could forge proofs.

## Chains that meet the hypotheses

The folder `Witnesses` has eight chains on real BLAKE3, listed below. The first two avoid the bad events of `qrefine` and `qrefine_upgrades`, the next two those of `exact_cr` and `upgrades`, the next two those of `spent_once_upgrades`, and the last two the events on tries and maps in `built_all` and `built_upgrades`. In all of them an accepted proof is a bare witness for the cell relation, and every signature passes. At depth 57 the circuit lists a second signature algorithm.

The chains with a mint have price 8. The others have price 0 and notes of value 0, so no chain here spends a note with value after an update item. The statement of `pruned_chain` records only that no bad event occurs and where its chain ends: 258 nullifiers are filed, and the window of one shard starts at index 16 and holds 242.

| Theorem | File | The chain |
| --- | --- | --- |
| `pruned_chain` | `Witnesses/PrunedChain` | With $c=5$ and a note tree of depth 48, 128 transactions file 256 nullifiers in one shard. An item inserts 16 of them, the window is cut, and a last cell clears one nullifier by a Cleared leaf and one by a raw path |
| `pruned_upgrade_chain` | `Witnesses/UpgradeChains` | The same with an upgrade to depth 57 at height 256, between the item and the last cell |
| `value_chain` | `Witnesses/ValueChains` | A mint of 1,000 and its spend at depth 48, with the unpruned set |
| `upgrade_chain` | `Witnesses/ValueChains` | The same across an upgrade to depth 57 |
| `value_upgrade_chain` | `Witnesses/PrunedValue` | That chain for the pruned validator, with $c=5$ or $c=8$ and no items |
| `two_algorithms_chain` | `Witnesses/TwoAlgorithms` | The same, but the cell that spends the mint also spends a zero-value note under the second algorithm. The cell meets the relation for neither algorithm alone |
| `stamp_chain`, `stamp_upgrade_chain` | `Witnesses/StampChain`, `Witnesses/UpgradeChains` | One cell under a stamp of its own, at depth 48 with $c=5$, or after an upgrade to depth 57 with $c=8$. No chain here has a stamp with a clearing or update circuit |

`Witnesses/BrokenRules` changes what the validator holds for a shard, after a part of the first chain. A transaction of the chain is then accepted again, with no bad event: without the window (`window_needed`), with the window cut at the current pointer (`cut_needed`), and with the empty root added under the anchor (`held_root_needed`). With the state unchanged this cannot happen (`unchanged_safe`).

`Witnesses/TwoCircuits` gives a run of the kind that `auth_cr` concludes, over two cells with different circuit ids, each of whose verifiers accepts one signature of the quorum and a filler (`two_circuits`). In `two_algorithms_run`, `auth_cr` gives the run of the cell with two algorithms, on a chain of one branch.

The kernel computes the hashes. `KernelBlake3/Compression` restates the compression and the field product on natural numbers and proves them equal to the model's definitions (`cmp_eq`, `cmpHi_eq`, `kmul_eq`), and the tactic `fast_hash` rewrites a goal by these equations. [`tools/find_seeds.c`](tools/find_seeds.c) searches for the notes of one shard and writes `Witnesses/ShardData.lean`. The larger files take one to two minutes each, and up to 8 GB of memory.

## Other models

A model of the keyed-data mode with ideal hashes is in [`wallets/scan-stateless-wallet/chain/ShieldedLedger`](../../wallets/scan-stateless-wallet/chain/ShieldedLedger), and a symbolic wallet is in [`symbolic`](../../wallets/scan-stateless-wallet/symbolic) beside it. This folder imports [`systems/cell-design`](../../systems/cell-design) and [`shared/recursive-ledger`](../../shared/recursive-ledger), and [the top-level README](../../README.md) says how to build it.
