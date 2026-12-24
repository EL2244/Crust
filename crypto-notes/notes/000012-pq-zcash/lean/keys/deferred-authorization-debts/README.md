# Recursive proofs that carry debts, in Lean

This folder holds the Lean formalization of [Signing after proving, with recursive proofs that carry debts](../../../notes/keys/deferred-authorization-debts.md). A recursive step may assert that a word holds once a debt is paid, and by the main theorems no sequence of steps loses a debt. `DebtFrame/` has no imports and states the page's definitions. `AuthorizationDebts/` models concrete steps layered over the recursive design's own. It adds the ledger states and lists that the page does not include.

## The page's definitions

`DebtFrame/Frame.lean` may be read alongside Sections 3 and 4. It takes as parameters the hash, the set of calls, value witnesses, signatures and the relations for links and rows. The final four are intended as the witnesses that a derivation holds. Its accounts cover the format of the page and those of the programs. The hashes $\mathsf{pol}$ and $\mathsf{clr}$ each take one extra word, and a call without it is the case of one fixed word, which the hash ignores. A subtree over zeros may be 0, and the second word of a leaf of kind H is 0 or a call under a dedicated tag. The programs build a group's word from several hashes, so $\mathsf{cell}$ has to be read as their composition, with the further inputs packed into $z$.

| Theorems | What they say | On the page |
|-|-|-|
| `root_true`, `item_true` | If the calls are clean, every step's root is true, and so is every item of an accepted form | Lemma 2 |
| `value_held` | If the calls are clean, value items of an accepted form have witnesses, even if every signature, link and row is accepted | Corollary 1 |
| `theft` | Let the calls be clean and include the account's enrollment, and take the conclusion of (Own). If an accepted spend lacks a threshold of bad or approving seats, an uncorrupted member never approved some message, and has a hidden signature on it or a linked row on a word that it never signed | Theorem 1, after extraction |
| `sole_link`, `sole_rides` | A sole member's link gives the root of a riding form with no signature, and the form is accepted once the row is there | Lemma 1 |
| `table_runs`, `thief_fails`, `forger_wins`, `weak_loses` | With a symbolic hash and a 2-of-3 account, the example runs, a thief with one seat fails unless it forges a row, and each of six weakened moves lets it spend | Section 3 |
| `root_tree`, `enrolled`, `kind_h`, `two_accounts` | The root that the programs compute, in which an empty subtree is 0, meets the hypothesis of `theft` on enrollment for any depth and leaves, if its calls are in the set. The example has depth 4, both forms of a leaf of kind H are the member's leaf, and one derivation holds two accounts that differ only in the extra word | Section 2 |
| `approval_signs` | In the same example an approval exists, and its member signs the word of the debt | Section 3 |

## The concrete steps

| Theorems | What they say | On the page |
|-|-|-|
| `derived_paid` | Every word below a derived root is true | Lemma 2 |
| `vleaves`, `whole_debts_supply` | Value items have witnesses whatever the signatures say, and supply integrity follows for a chain | Corollary 1 |
| `Ev.sound`, `whole_debts`, `whole_cut` | A spend from an account whose enrollment calls are listed has a threshold of seats that are bad, or show a hidden signature or a link with a valid row; on a chain, each such signature was approved or is a forgery | Theorem 1 |
| `Der.link`, `Der.hash`, `bundle`, `DebtCompleteness.complete` | Links, hidden signatures and the last step have witnesses at the circuits' sizes, and derivations for several payments combine | Lemma 1 |
| `Der.chain`, `Der.rider`, `stuck`, `limit` | The paying step can pay any debts in a list, or all but one in a tree, but not every subset of a tree | Move 7 |
| `stp_ok` | In a variant of `rl` with a trapdoor of its own, which the prototype does not lay out, a root made with it carries a hidden signature under a preimage of the target | A variant of Section 5; `checked_ev` has a separate exception for the trapdoor in the prototype's frames |
| `checked_ev` | Circuit files that pass the check, with satisfying assignments tied from parent to child, give a derivation, if Check's own tests pass and the signatures, links, rows and history proof's statement hold on the words that the circuits read, unless headers collide or a trapdoor's target has a preimage | Section 8 |
| `tieW_rows`, `kd_inj`, `ak_inj` | In a link or row leaf that passes the check, the digests of the keys are hashes of the leaf's input words, and without collisions among those calls a digest names one key | Section 8 |
| `needed`, `leaf_needed`, `ver_needed` | With a symbolic hash, deleting any one of checks 1 to 39 and 43 lets a false item through, deleting check 44 in the mode that leaves link and row leaves unopened lets through an item that the full checks refuse for the same derivation, and a form whose row fails Ver is derivable | A test of the model, with no result on the page |

**Hypotheses.** The soundness theorems take whole derivations as given, in which no root is made with the simulation trapdoor, and hold if the listed hash calls have no collision and no output of 0. The trapdoor's target is a public constant, for which nobody generates a preimage. The theorems for a chain also assume fresh identifiers on transparent inputs, that each run of an honest device passed the device's checks and, for spend authority, that each reply of a clear signer follows a run on its message. They leave out cached value proofs. In `whole_cut`, every signature, link and row in the conclusion is one that a derivation holds or a form shows. The theorems on truth and spend authority need link and row leaves opened. Those on value also cover the mode that leaves them unopened, with every link accepted.

**Instances.** `inst`, in `ClosedInstance.lean`, meets all the hypotheses of `Ev.sound` for a 2-of-3 account with a symbolic hash, but no instance is given for a chain. In `PrototypeAccount.lean`, the model's word for a 2-of-3 account of the prototype's devices, computed with BLAKE3 and with no seat bad, is the word that the prototype makes (`same_word`). Its enrollment calls are clean (`clean`), and the conclusion of `Ev.sound` asks there for an approval by seat 0 or 2, whatever seat 1 signs (`second_seat`). `LinkLeaf.checked`, in `LinkLeafInstance.lean`, shows that a toy link leaf, with real BLAKE3 calls and a link relation that holds on one pair, is `Checked`. No instance is given for the other cases, or for all the hypotheses of `checked_ev` together.

**Scope.** Signatures, the link and row relations and Ver are parameters; no probability is proved. Signatures are counted in increasing order of seat. The model does not show that members' keys are distinct, and leaves unspecified the statement for merging many proofs in a single step. It uses the two-word leaf of [the recursive design](../../../notes/systems/recursive-design-specification.md) (Appendix A), and its $\mathsf{clr}$ takes a free word as input alongside $ak$. In a leaf of kind H, the second word is a call on one word under tag 201, following the prototype, and this separates the kinds the way 0 does on the page. A seat whose second word has any other form, including 0, counts as bad. The verifiers of child proofs, hosts and privacy are outside the model.

`tools/` prints the steps' relations for [the prototype](../../../code/keys/deferred-authorization-debts/prototype) (`ExportDebts.lean`), and runs on its circuit files, as compiled code, the checks that `Checked` lists (`CheckDebts.lean`).

## Names

`RecursiveNode/` holds the recursive design's steps without debts, on which the concrete steps build, as variants of the modules of the same names in `shared/recursive-ledger`.

| In the sources | On the page |
|-|-|
| `bw`, `sn` | $\mathsf{owe}$, $\mathsf{pair}$ |
| `kd`, `kw` | the digest $\hat{v}$ of a one-time key, the debt $k$ |
| V, S | value item, authority item |
| `lk`, `ra` | link leaf, row leaf |
| `lj`, `sgx`, `rl`, `rj` and `jn` | the steps that link, sign, authorize and pay |
| hash row | a hidden signature |
| b = 1 | a step that uses the simulation trapdoor |
| cell, place, press | group, seat, approval |
