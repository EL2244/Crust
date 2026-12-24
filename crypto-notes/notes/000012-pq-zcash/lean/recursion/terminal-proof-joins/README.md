# The ledger theorems under any block check

This is the Lean for Section 3 of [Composing a short block proof with three back ends](../../../notes/recursion/terminal-proof-joins.md).

Each back end has an end theorem, which starts from its own block proof. The theorems here are the lower halves of those. They allow any block check, and take as a hypothesis that each accepted proof comes with the objects in the last column. That a terminal proof yields these objects is proved on paper, under the page's assumptions, except for `short_paid`, where [one step is open](../../../notes/short-proofs/seal-completeness.md#when-devices-reply-with-proofs). The first four theorems are for the tower design's three back ends, and the last two for the recursive design, whose proofs merge as those of the third do.

| File | Theorem | For | What must be handed over |
|-|-|-|-|
| `main-back-end/TowerJoin.lean` | `short_tower` | The main back end | For each item, a wallet proof, its verifier's table, or inputs of the top's program |
| `main-back-end/TowerJoin.lean` | `short_tower_batches` | The main back end | The same, with batches that pass in place of the top's inputs |
| `main-back-end/RankedJoin.lean` | `short_ranked` | The ranked merges | For each run, a table for the last merge, a proof of it that passes, or one copy's inputs in the wrap |
| `TerminalJoin/RecursiveModuleJoin.lean` | `short_module` | The cycle, the tower design's recursive module | A header with the statement's root, and linked satisfying assignments, one of them under the header's hash |
| `TerminalJoin/RecursiveStampJoin.lean` | `short_stamp` | The recursive design | The same, with each assignment given by what its circuit forces (`GoodFrame`) |
| `key-proofs/PaidFormJoin.lean` | `short_paid` | The recursive design, with its option in which a device signs by making a key proof | As for `short_stamp`, with the root that this option's validator computes (`rootU`) |

Each theorem keeps the other hypotheses of its end theorem. Among these are a mechanical check of the circuits, for which `GoodFrame` stands in the last two theorems, and the condition that, unless there is a collision, no transparent input or mint occurs more than once (`Fresh`, which in some cases appears inside the conclusion). The checks run as compiled code, not in the kernel. The files for the main back end pass `imageBase` in [this run](../../../code/systems/proof-tower-machine-checks/test.out), those for the ranked merges pass `imageU` in [another](../../../code/short-proofs/recursive-backend-block-proof/ranked/image.out), and the cycle's files pass `rec5` and `rec8` in [this one](../../../code/recursion/tower-recursive-module/check.out).

## The main back end and the ranked merges

The first three theorems further require extraction to succeed on the logs of the lower hashes. In names such as `KnowH` and `StepK`, the letter `H` refers to the batches' BLAKE3 and `K` to the wallet proofs' Keccak.

For any property Φ of the chain for which `StepK` holds, `short_tower` and `short_tower_batches` conclude Φ. Treating BLAKE3's cipher as ideal, the second bounds the probability that `KnowH` fails. Neither one bounds `StepK`. `short_tower_end` instantiates Φ as the Φ of the end theorem `imageBase_end`, together with the bounds for every step. `evidence_needed` proves that a payment lacking evidence does not satisfy the hypothesis. Like that end theorem, the folder `main-back-end` depends on [tower-history](../../shared/tower-history/README.md) and [tower-ledger](../../shared/tower-ledger/README.md).

`short_ranked` is about the formats that the check reads from the files (`tow`), and includes the bounds for its steps. It lies in the same folder, since the ranked merges stand on the same wallet proofs, with the history proof of 4,096 rows and round error $2^{-140}$. The check admits the rank, mask and table number of each format that [we built](../../../code/short-proofs/recursive-backend-block-proof/ranked), and merges without salted columns too (`built_records`).

`ranked_hides`, in `RankedHiding.lean`, adds a test for hiding (`Im.hide`), which asks for salted columns and free pads, and which our files pass in the same run as `imageU`. For files that pass both, each merge meets the conclusion of `ReferenceVerifier.hides` in [the shared Lean](../../shared/recursive-ledger/README.md). For Lean's model of the prover, with true randomness, two witnesses for one statement give the same distribution of released views, the digests of the first table's $c$ columns left out. With them, for any 256-bit hash of the columns, $n$ proofs differ by at most $2\sqrt{nc/2^{385}}$, and a simulator that reads only the statements comes within half of that.

## Proofs that merge to any depth

The last three theorems assume that the step extracted from each assignment is valid whenever the steps extracted from its children are (`App`, `App2`). The shared files prove this for each kind of circuit from a compiled check of its file (`mg_app`, `mg_app2` and their neighbors), and for payments from a decoded history proof as well (`pay_app`).

The cycle's circuits for quorums of three or more are the exception. An assignment of `null` or `sgx` cannot meet `App` without a collision or a preimage of zero (`glue_not_app`), so these are not among the assignments that `short_module` takes. An assignment of `sgt` enters as a leaf, by `sgt_enters`, which makes its own exceptions for a collision, a preimage of zero or the trapdoor in the assignments below it, and assumes that the signatures on their rows verify. On a branch that admits `sgt`, an assignment of `sig` enters by `sig_enters`. No theorem composes these two with `short_module`.

`short_module` adds the hypothesis that the statements those steps refer to meet the ledger's relation with signatures that verify (`AllTrue`), and `short_stamp` adds one that their signature rows verify (`Files`). In `short_stamp` and `short_paid` a payment's step leaves out its history, so both also assume that each payment comes with a derived cache or the rows of a history proof for its inputs, or that their nullifiers are in fact absent from the past epochs (`TwoLoose`).

`short_paid` checks no key proof itself. It assumes that each key proof which a step accepts comes with an opening of its blinded key (`Owes`), and what else such a proof shows is a predicate `Rec` that is its parameter. The folder `key-proofs` builds on [the option's Lean](../../signing/signer-proof-payments/README.md), which has the link's step and the end theorem `node_U0`. By `validator_root`, the option's validator checks its proof on a header with the root that `short_paid` asks for.

With these in place, the end theorem's conclusion holds except where two distinct headers collide under keyed BLAKE3 (`Collide`) or some assignment includes the simulation trapdoor (`Pre`). In `short_stamp` and `short_paid` it does so for all sufficiently large numbers `R` of reads of history. The three theorems also make an exception for a collision or a preimage of zero among the ledger's hash calls (`OrBreak`). `short_module` allows the same exception among the calls of the stamps and their derivations, and the other two rule it out by hypothesis (`NC`).

- `HeaderCollision.lean` derives the two events from `Lost` and `LostHeader` of the shared files (`Lost.real`, `LostHeader.real`). This needs headers of 10 to 16 or 129 to 256 words (`Sized`) and one set of trapdoor constants in all circuits (`Pin`). The three theorems take both as hypotheses, `short_module` with the longer lengths only, and `sized_needed` and `pin_needed` show why. The hash meets BLAKE3's keyed test vectors for 128 and 2,048 bytes, in the kernel (`vector128`, `vector2048`).
- `HandoverWitness.lean` shows that any valid derivation of a root meets what `short_stamp` and `short_paid` ask of headers, links and frames, with no collision and any word in the trapdoor's place (`handover`).
- `LedgerEvents.lean` shows what the conclusion excludes for the notes of honest users: an unspent note above the pool's balance, a note spent twice, and a note spent with no signature (`unsafe_short`, `unsafe_twice`, `unsafe_unsigned`). It also names the inputs in a break (`break_inputs`), and shows that the end statement of the ranked merges cannot drop all the decoded assignments (`end_needs_witnesses`).

The page's lemma on ranked constraints is in [the shared Lean](../../shared/recursive-ledger): part (a) is `txtB_inv` and `txtM_inv` in `TowerProofs/BatchMergeSound.lean` with `Chain.sound` in `LedgerRules/ProofTowerChain.lean`, and part (b), for at least as many merge steps as the two lists have words together, is `txtB_can` and `txtM_can` in `TowerProofs/BatchMergeComplete.lean`.
