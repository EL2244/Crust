# Signing and proving in either order

Lean proofs for [the page of the same name](../../../notes/keys/either-order-signing.md). A device signs under a shifted lattice key, and a link proof ties that key to an account. The main result is that, given the witnesses of the proofs and barring collisions and preimages of zero among the run's hash calls, an accepted group of actions on an enrolled account was approved by a quorum or a signature was forged. This assumes that the sighash determines the groups. A quorum is counted in seats, and seats with malicious or opened keys count toward it.

All names are in the namespace `EitherOrderSigning`. Those in `FreeLink` treat the many-message scheme with a link that does not read the sighash.

## Spend authority

The soundness theorems in this table assume that the hash calls they list have no collision and no preimage of zero, and that the encodings of numbers and keys are injective.

| Theorems | What they say |
|-|-|
| `refine`, `auth` | In the one-message scheme, an accepted group lies in a range that a quorum of seats approved, or a row is forged; `auth` assumes that the sighash determines the groups, and so do `ids`, `joinW`, `FreeLink.authEither` and `FreeLink.authS` |
| `ids`, `honest` | Unless a row is forged, each row on an unopened key answers a request to that key; if the account lists no key twice and no device's key word is zero, the approving keys are distinct |
| `ranges` | Two approved ranges of one transaction are equal or disjoint |
| `one`, `nonce` | In the one-message scheme, two requests that share a shifted key get the same reply, unless two shifts give one key; the seed of the masks determines key, build, shift and digest; both assume that distinct keys have distinct secrets for these derivations |
| `rows` | Two authorizations that share the shift of one row share those of all rows, if the host's draw has no collision and the sighash determines the groups |
| `load` | An export that matches the account's list is the true one |
| `FreeLink.refineOwn`, `FreeLink.authEither`, `FreeLink.idsEither` | The counterparts of `refine`, `auth` and `ids` for a free link |
| `joinW`, `joinK`, `join0`, `kd_chain` | A link and its rows speak of the same keys and message, whether they are tied by shared wires (unless a row is forged), by a key digest kept in the transaction, or by a merge proof; the chained digest binds the key |
| `FreeLink.joinS`, `FreeLink.authS` | Spend authority when a free link and its rows are checked on shared wires |
| `refines`, `ledger`, `authority`; `FreeLink.refinesCover`, `FreeLink.refinesS`, `FreeLink.ledgerEither`, `FreeLink.authorityEither` | For a transaction whose groups pass their checks on calls without collisions, unless a row is forged, both schemes meet the hypothesis on spend authority in the recursive design's ledger theorems; `au_quo`, `logged_core` and `FreeLink.items` identify accounts, device checks and items with that design's |
| `FreeLink.clause_met`, `FreeLink.pad_not_good`, `FreeLink.clause_count` | Shared seeds enforce a k-of-n quorum, and one link for all quorums needs at least C(n, k − 1) rows |
| `full_S`, `full_D`, `FreeLink.fullEither`, `FreeLink.fullEither_D` | Honest requests are answered, and honest groups pass once their rows do, which `rowClass` shows for one-message rows that pass the final range test |

Theorems ending in `_mut` delete one rule (two for `nonce_mut`) and give a counterexample, in a toy instance whose hashes are free terms. In the same instance, `Toy.sat`, `FreeLink.satEither`, `FreeLink.sat_list`, `FreeLink.satS` and `FreeLink.satA` are honest runs that pass the decidable hypotheses; those against collisions hold because the hashes are free terms.

## Bounds

`auth_one_bound` and `auth_many_bound` bound the probability of theft in the classical random-oracle model, for independent seeds with one key each and in the mean over the matrix. The page's bound against quantum attackers is on paper.

**The event.** Theft is the acceptance of a group whose link opens its actions to an enrolled account and a range, although no quorum approved that account and range on this sighash. In the many-message bound, a quorum may need more rows than one group has. Its early groups then open to a hash of the account, and count as theft if one of the first seats did not approve. No call computes the sighash, so its collisions are not in the bounds, and the bounds show that the accepted groups are the approved ones only if the sighash determines the groups.

**Attackers and reductions.** Attackers are decision trees with a bounded number of queries, and `AdvW.le_all` gives attackers that use every move. The lattice terms are the success probabilities of explicit reductions, whose queries are counted and whose time is not. A reduction attacks the first row, in the order of groups, rows and keys, that opens an unopened key on a message on which the key never ran trials (`firstRow`). `Ee_ok` gives the constant e.

**The collision term.** The probability of a collision in the run stays as a term. That event is a collision or a preimage of zero among the run's calls (`Run.col`, `FreeLink.RunEither.col`), given injective encodings, at least one action and one row in a group and, for the free link, the option `M` of `Cls` off. `enc12_inj` and `e1W_inj` show that the encodings of keys are injective. In the many-message bound the event also includes a collision of the function `C` under which a group's link item and message are filed.

**The format of the code.** With `M` off, the rows of a free link sign the item that holds the sighash, and the link opens a hash under a tag of its own. In the hosts' code the link opens the item with zero in place of the sighash, while the rows sign a hash of that word and the sighash. `FreeLink.built_format` takes the model's two hashes to be these and shows that a collision among the model's hashes on words is then a collision of the code's hash. The code's seed of a shift also reads the group's index and the previous group. Letting the function `sr` return its first argument covers this, since the attacker then chooses the seed.

**The signers.** The one-message signer is `OneMessageSigner.sig`. Rows that the verifier accepts meet the signature relation (`ver_R`), and for positive bounds Z and U the extraction works exactly when they stay under two caps (`g3`, `gCaps_sharp`).

The many-message bound takes a signer with its simulator as a hypothesis (`Impl`), and `auth_many_set` puts in the page's parameters. `SignerInstance.lean` builds signer and simulator from inequalities on the sampler's tables (`auth_many_tables`), and `SignerTables.lean` puts in the integer tables proved in `../rerandomisable-lattice-signatures`. The result, `auth_many_signer`, holds for at most 2^94 requests of at most 512 trials each, counts a key whose low part has norm above 872 as opened, and leaves one hypothesis on the signer, the accuracy of its last test, which `testOk_coin` meets. This signer draws its mask exactly from the tables' weights and omits the test on the mask's norm. Its test on a shift is that of the algorithm Rand, with the rounding taken modulo q (`okOf_iff`), and by `off_key` its trials run under the shifted key.

## Ring arithmetic inside proofs

| Theorems | What they say |
|-|-|
| `LinkRounds.lane_ok`, `LinkRounds.lane_live` | The link's lane is sound round by round, for fixed committed bits, with errors counted before grinding; honest messages keep a true claim true |
| `SignatureRows.sealML`, `SignatureRows.sealMT` | So are the lanes that check one-message and many-message signatures, given the protocol that they extend and bounds on their integer sums; `honestML` and `honestMT` are the converses |
| `LinkRounds.row_eqs`, `RingIntegerLemmas.stages_link` | Products in the exponent give integer equations, and these give the one-message link equation with its ranges; `digits_sharp` shows that the bound on the sums is needed |
| `OneImage.lane_one_words`, `OneImage.rng`, `E_R`, `weightsM`; `SignatureRows.sealMany`, `ManyImage.rng`, `ManyImage.pos_inj` | On the words of each kind of row, the lanes' equations and weights are the signature relation |
| `K_field`, `K'_field`, `order128`, `psi`, `wMany` | The fields and roots of unity are as the page says |
| `BallSampler.ball_rows`, `BallSampler.sib_eq` | The constraints on the challenge hold exactly for the output of a sampler on bytes, which on the stream of a hash value is SampleInBall of FIPS 204 under the cap |
| `BallSampler.diagonal`, `BallSampler.places_ok`, `BallSampler.gates_iff` | Our program states the constraints on each byte as coefficients of one product in the field |
| `ord_lane`, `stage_ring`, `ord_slot` | A one-message link circuit that passes the mechanical checks states the link relation on the witness read off its bits, given what its lane proves; the five stages supply that premise, and link and rows together pass the check on a group |
| `RingIntegerLemmas.stages_linkCap` | For any bits, the integer equations of the many-message link give its ring equation, ranges and norm cap |
| `RingIntegerLemmas.stages_fill`, `RingIntegerLemmas.stagesCap_fill` | Conversely, a true link equation, with its cap, extends to bits that meet the integer equations |
| `ManyMessageSet.linkKey`, `ManyMessageSet.rowSeal` | The many-message lanes give the link and signature relations that the forgery bound uses |

`Instances.lean` builds objects that meet hypotheses of these theorems.

- In the toy instance there are a job and ledger configurations with a covered transaction.
- A toy lane circuit has one row. Over K and with an exact last check, its rounds doom exactly the false claims (`cirK_lane`).
- For every matrix there are bits that meet the stages of either link (`stages_sat`, `stagesCap_sat`).
- The row layouts have 2,048 live rows. The many-message layout loads for any centred matrix (`ManyMessageSet.par_ok`), and a row with challenge 1 meets its relation (`row_sat`).
- The one-message layout loads for any matrix that passes the check on loading (`OneImage.par_ok`). Entries of size at most 2,474,644 pass it (`fits_le`), and not every centred matrix does (`par_sharp`).
- The integer tables with the coin test meet the hypotheses that `auth_many_tables` puts on the tables (`tabCoin_ok`). For every matrix and secret, some offset lets a shift pass whose rounding wraps around q (`okOf_key_wrap`).
- `auth_sat` applies `auth_many_signer` to two keys, toy hashes and a toy attacker, whose request passes the device's checks and whose output holds no group. Its collision and lattice terms are zero, and the bound is below 2^-230.

## Reading the files

The files say *cell* for a group of actions, *place* for a seat, *press* for an approval, *shut* for an unopened key, *class* for a signature scheme and *image* for a circuit file. `L` is the link relation and `R` the relation on rows.

Modules that are not in this folder come from `../rerandomisable-lattice-signatures` (`RerandomisableKeys` and `ProbabilityFramework.RandomOracleFramework`), `../stock-verifier-key-shift` (`BoxRejection` and `MlDsaRounding`) and `../../shared/recursive-ledger` (the other `LedgerRules` modules).
