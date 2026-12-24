# The recursive design's ledger

This folder models [the recursive design](../../../notes/systems/recursive-design.md), a shielded ledger that checks sums and signatures inside hash-based proofs. The model starts at genesis and includes the consensus rules, the transparent pool, the signing device, the wallet and the circuits. Its proofs either merge to any depth or form a fixed stack, a *tower*. [The specification](../../../notes/systems/recursive-design-specification.md) gives the rules in prose.

The ledger's rules are written once and read in two ways: on bytes, with real hashes, and on *free terms*, where a hash is a symbol that never collides. Good places to start are `Facts.lean`, `RecursiveNode.lean` and `SafeNode.lean`, in `LedgerRules/`.

## What is proved

**Safety, given witnesses.** Suppose that every accepted proof comes with its witness, that no transparent coin or mint is used twice, and that the hash calls listed in the theorem include no collision and no zero output. Then no value is created and no note is spent twice (`Fam.Ok.ledger`), only a spend of a note can show its nullifier (`Fam.Ok.noBurn`), and every spend carries its account's signatures (`Fam.authority_seats`). For honest users, `Hon.words` restates these results on the chain's public words, `Hon.safe` adds the quorum behind each spend of their notes, and `endQuad` assembles the two on bytes. `lane_break` and `whole_lane` add the transparent pool, and `dev_words` adds what the device's screen showed. [The safety statements](../../../notes/systems/recursive-safety-statements.md) give the full hypotheses. Short chains meet them at the standard settings, with the real hashes and inside the first epoch (`ledger_std`, `endQuad_std`, `spread_std`, `device_std`). A spend across epochs meets them at the standard settings, up to 16,384 epochs late, with a model hash whose listed calls do not collide and with signatures taken as given (`late_spend`, `late_dials`), and at toy settings with the real hashes (`endQuad_ex`, on the chain of `acct_Q`).

**From bytes to witnesses.** `rec_all` and `rec_chainP` start from one line of accepted blocks, with constant issuance and one rule set per circuit digest. They assume that the circuits pass a mechanical check, and that each block proof yields a finite list of assignments, one for it and one for every proof inside it, each satisfying its circuit. They also assume a log that holds the hash calls of the history proofs and sync-service proofs inside, and on which every such proof decodes to a witness (`AllK`, `AllSK`). That is close to having witnesses already, and what the theorems add is that these assignments obey the ledger's rules. Safety follows, unless the listed calls or headers show a collision, a zero output or a preimage of a public constant. One such constant is the target of the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret for it, and whoever found a preimage could forge proofs. `cap_free` shows that the number of history reads in the conclusion sizes the decoded witnesses only. The mechanical check fixes a hash constant of a test network (`KA0`, in `svOk`), so a chain with a recursive rule set passes it on that network only.

For towers, `imageBase_endK`, `relSpread_end` and `relY_end` assume a similar check, and treat one line of blocks under one rule set. `span_mixS` joins such rule sets across upgrades, and `mix_std` reduces its check, for a tower followed by a seal at the standard settings, to the checks of their files. The first three bound the probability that extraction fails at each level separately, with that level's hash ideal and a bounded number of queries. The quantum bounds in this folder also hold for one level at a time. Two parts of these checks, on the history proof's verifier, read no circuit file, and are proved by evaluation in the kernel (`okAll_chid`, `omOk_true`).

**Liveness.** `chain_accepts` says which blocks a pruned validator accepts, in terms of the whole chain. Given witnesses for a chain on which no transparent coin or mint is used twice, and a complete prover, two theorems follow. `whole_live` shows that an approved payment with unspent inputs, whose transparent id, if it has one, is unused, can be proved and accepted at any fee up to its cap. `seed_back` shows that the device, with a correct signer, sweeps from the seed alone a note of an unshared account that a scan finds and the wallet credits. Both hold within limits on age and size, provided that the transparent pool accepts its part of the block, and up to a collision or a preimage of a constant. A chain at the standard settings meets the hypotheses of the second (`seed_std`). On a chain at toy settings, with the real hashes, a payment is proved and accepted as the first concludes (`seed_ex`).

**Games.** Appendix B of [the specification](../../../notes/systems/recursive-design-specification.md) defines 30 ledger games, played on free terms with ideal proofs and signatures. `HostCore.table` decides every one for three simplified models, whose hosts keep the chain's public words on disk, but no notes or plans. The first has proofs of bounded depth, the second merges to any depth, and the third also has a *sync service*, which helps a wallet to prove that an old note is unspent. Twenty-five games are met in all three, including those for balance, double spending and spend authority. Each of these is lost once the third model is given a suitable fault (`Faults.every_game`). The other five concern the order of proving, syncing and merging.

- `order` asks that all proving can precede the user's approval, and `delegAll` that all of it can be delegated. All three models lose both, because the proof of spend authority must follow the signature, and a delegate gets only the witness for the proof of value.
- `sync` and its variant `syncList` ask that, after a sync, a spend needs no discarded blocks. The two models without a service lose both.
- `agg` asks that anyone can merge payments' proofs and keep the result small. Only the first model loses it, because its wallet proofs stay separate in the mempool.

Privacy is also proved on free terms, up to a stated leakage and for restricted classes of runs (`SettingsPrivacy.honest`, `SettingsPrivacy.at_target`, `SettingsPrivacy.four`, `SettingsPrivacy.active`). Each of these theorems has a class with runs at the standard settings whose payments differ and look alike (`Pairs.alike`), and a core that shows amounts fails on one class of each theorem (`Pairs.shown_lost`). The leakage that we aim for is missed (`Lost.target_lost`). With a random function as the hash, `StandardPayment.quiet_words` and `quiet_Q` bound what an observer who writes nothing learns from the words of honest runs beyond the leakage, in terms of the runs' size. For the code on bytes, `quiet_Q` also assumes a trace of the words that the code compares.

The wallet program has nine games of its own, also with ideal proofs and signatures. At the standard configuration, on branch 1 with no upgrade, it meets the six that concern safety (`PlanLaws.std_run`), unless a listed call shows a collision or a similar failure of its primitives, which are parameters there (`Prims`). Of the other three, it loses two and meets one by assumption (Appendix D of the specification).

- `live` asks that the wallet catch up with the chain, pay in time, and take no input of a live plan. It is lost in the last clause. The liveness theorems above concern the ledger's rules, and that this program pays is tested.
- `quiet` asks that the wallet's behavior leak no more than is allowed. It is lost in the choice of inputs. Its clauses on shared randomness and on jobs for acts on transparent coins are not proved.
- `hush` asks that the device's replies contain no secret. `PlanLaws.hush_end` assumes part of that claim: that the seed does not leave the device, and that no secret appears in the parts of a reply that no hash call names, such as signature bytes, or that follow from the request alone.

[A program](../../../code/systems/recursive-design-specification/wallet-games/) plays the nine games on this wallet, on faulty variants of it, and on the plays that lose `live` and `quiet`. `WalletGames/SmallNet.lean` proves on a small net that a wallet can pay with no alarm, and that each of 16 faults loses one of the six games (`Small.pays`, `Small.lost`). On both specified rows, the device issues cards, shows an address and signs a payment from a transparent coin as the games' laws describe (`WalletProgram/DeviceLinkInstances.lean`). The laws on one pending payment, which the proof of `PlanLaws.pay_B` uses, hold on a toy protocol (`WalletProgram/TrackedFileInstances.lean`).

**Signatures and hiding.** `eufW_std` bounds forgery against [the hash-based signer](../../../notes/signing/recursive-hash-signer.md), for a quantum attacker with classical signing queries and with random functions as hashes. `forged_wins` ties that game to the ledger. `hideZ` and `hideK` prove parts of [the hiding of a masked block proof](../../../notes/recursion/masked-wallet-aggregation.md), for circuit files that pass a mechanical check. [Another folder](../../recursion/masked-wallet-aggregation/) records which of their hypotheses have instances at the seal's parameters.

**Other designs.** `SealedCell.main` is the ledger theorem for a variant of [the sealed-cell design](../../../notes/systems/sealed-cell-design.md). `TowerProofs/OneProofDesignTheorem.lean` treats [the one-proof design](../../../notes/systems/one-proof-design.md) against classical attackers, under the hypotheses `Build.Small` and `Build.HypW` or `Build.HypM`. The last two fix the layout of digests in `TowerProofs/TreePrograms.lean`, which differs from that of the prototype's close, and the order of words in `cmM`, `aggM` and `EStmt.Q`, which is not that of its notes, items and facts. The protocols in Appendix B of that page have their soundness in `nlS`, `clK_ok`, `safeQ` and `safeMX`, and their hiding in `nlZ`, `nlC` and `ReferenceVerifier.hides`, given checks on programs and shapes.

## Tests

The files at the top of this folder are test programs. `AttackTraces` plays attacks on our rules with the relevant checks on and then off ([its output](../../runs/AttackTraces-all.out)), on a small ledger with a toy hash and a simplified history slot. `AttackTracesKernel` proves, under the specified one-word window, that each fails with them on and succeeds with them off (`AttackTraces.needed`). `HistoryChecks` plays such attacks on the history check, on bytes, and `KeyVectors` recomputes [the test vectors for keys](../../../code/systems/recursive-design-specification/vectors/). `DevicePress` sends the device one bad request for each of its checks, on and off, and `DeviceToyTest` plays a deposit and a withdrawal with a lie in each field that the user compares. `EmptyStartRun` runs a chain from genesis through a deposit, a payment and a withdrawal, with its proofs taken as accepted. `SealCheck` runs the checks on an image, its records and its seals. [The plays of the wallet games](../../../code/systems/recursive-design-specification/wallet-games/) run the wallet program.

In `LedgerRules/`, small examples prove in the kernel that the hypotheses of other theorems can be met: `AuthorityNonVacuity`, `BytesEndExample`, `ClosedSeedStory`, `KernelRuns`, `LaggingIndexExample`, `LightScanExample`, `LiveFloorsExample` and `PassiveClassesMet`. `StandardDialPremises` and `StandardDialTest` do so for the numeric premises at the standard settings. The tables list further instances, first those in `LedgerRules/`.

| File | Meets the hypotheses of | Model |
|-|-|-|
| `CachedHistoryInstances` | `Der.tr`, `val_rows`, `val_R` | Free terms, standard sizes, 103 epochs |
| `CellOpeningInstances` | Theorems on a witness of V (`VOk`) | Any hash at `Par.stdLag`, and a toy hash at toy settings |
| `CoFundingInstances` | `Cx.out_once`, `Cx.tail_once`, `Cx.no_sink` | Toy hash, small sizes |
| `DeviceEndInstances` | `own_end`, `one_end` | Toy hash and signature |
| `DevicePressInstance` | `build_give`, `Built.sign` | Toy hash, KEM and signer, standard settings |
| `HonestClassInstance` | `Law.any_V`, `Law.any_N` | Free terms, standard settings |
| `LanePolicyInstance` | `Lane.opens_via` | Free terms |
| `LaneSafeInstances` | Theorems that assume `LaneSafe` | Toy hash, small sizes |
| `NoRoadblockInstance` | `COk.noRoadblock`, in each case of its conclusion, and `Fam.Ok.noRoadblock` | Toy hash, small sizes, bundles that are not on the chain |
| `PrivacyPremisesMet` | `twQuad`, `tag_eq`, `held_ok`, `bytes_of_oeq` | Free terms, at standard settings for the first two and toy sizes for the third |
| `ProofTowerChainInstance` | `Chain.sound` | An injective pairing as the hash |
| `PruningWitness` | `chain_accepts` | Real hashes, standard settings. A block without witnesses passes the native checks once, and is refused when sent again, before and after its words are pruned |
| `SeedBuiltInstance` | `whole_live` | Real hashes, toy settings, toy KEM, proofs taken as accepted |
| `SmallChains` | `words_state_bound`, `Reach.le`, `safeK`, `scanK` | Toy settings, with a toy hash for the last two |
| `StandardDialInstances` | Theorems that assume `Agrees` or `Cfg.Fit` | Standard settings, free terms for the first and real hashes for the second |

`road_virtual` shows that the conclusion of `COk.noRoadblock` can fail at a word of a virtual action.

| File | Meets the hypotheses of | Model |
|-|-|-|
| `SealedCellLedger/PaidChainInstance` | `SealedCell.main`, `no_theft`, `Accepted.reach` | Toy hash, one payment |
| `SealedCellLedger/ToyChain` | `SealedCell.no_theft`, `loss`, `no_gain` | Toy hash and signature check |
| `ServiceChild/LiveRowInstance` | `child_srv` | Real hashes, one live row |
| `TowerBytes/AttackerInstance` | `FinYBase`, only its bound on calls and sizes | One call to each oracle, and no number for the calls of the block's check |
| `TowerProofs/RegistryCheckInstance` | `Rgs.rows` | Two toy programs, one of which runs the other's verifier |
| `TowerZeroKnowledge/MaskedFormatInstances` | `safeMX`, `runM`, `ReferenceVerifier.hides` | Toy program at built levels, for which the zero table is honest |
| `TowerZeroKnowledge/MaskedWitnessInstance` | The honest table in `ReferenceVerifier.hides`, but no challenges on which a view is released | The same program, with a table of true calls for a statement that the zero table does not meet |
| `TowerZeroKnowledge/SmallFormat` | `safeQ`, `safeMX`, `runM0`, `ReferenceVerifier.hides`, and the conditions on a wallet proof's shape | Toy program at built levels, and a built shape |
| `TowerZeroKnowledge/WalletProofInstance` | Completeness and hiding of the wallet proof, except those on the challenges | The shapes of V and S, with the masked zero table as witness |
| `WalletProgram/CleanCallsInstance` | `OnceLinks.lam_au`, `tag_eq`, `key_eq` | Toy hashes and keys, a 2-of-2 account and a single account |
| `WalletProgram/CleanListInstance` | `OnceLinks.tag_eq`, `lam_au` | Toy hash and KEM, two single accounts |
| `WalletProgram/ProgramRunInstances` | `gate_run`, `Run.safe`, `Run.consent` | Toy runs, with a payment that is sent or dropped |

`TowerProofs/HistoryCoverInstance` is a toy registry in which an item is vouched for through a history alone or a cover alone, given which statements are accepted. [Another folder](../../systems/one-proof-design/) has toys for `fit_anchored`, with an accepted payment, and for `judge_end_bound`, without one.

## Step bounds

Some definitions under `rec_chainP`, `fin`, `finB` and `chain_safe` recurse on a count that could run out before the work is done. For most, the table states that a larger count gives the same result within a stated size, that running out refuses, or that the check is sound for every count. The theorems are in the namespace `StepBounds`, in `LedgerRules/StepBounds.lean`, `LedgerRules/FactorDepth.lean`, `LedgerRules/SubstitutionCount.lean` and the files `StepBounds.lean` of `RecursiveGate/`, `TowerProofs/` and `TowerBytes/`. The first two files are also compiled under `mainClaim`, [with separate counts](../../systems/recursive-design-theorem/README.md). Every other recursion on a number counts rounds, levels, bits, queries or items fixed by the format.

| Where | Count | Why it is enough |
|-|-|-|
| BLAKE3 on words and on bytes | height from the length | Any larger height gives the same digest (`words_hash`, `bytes_xof`) |
| Keyed BLAKE3 in the verifiers | height 4 | The same for messages of up to 2,048 words and 256 columns (`keyed_top`, `text_parents`, `model_parents`). The statements hash messages of a type with that limit (`Wi`), the registry test bounds the headers by it (`Top`), and the soundness proofs take the rest from the tests of shapes |
| BLAKE3 in towers | height 32 | The same up to $2^{42}$ bytes (`cipher_tree`, `image_tree`, `image_calls`), and the tower's test admits images below $2^{37}$ bytes (`image_hash`) |
| Trees that pin an image | least height for its pieces | Every piece is read (`pieces_fit`, `pieces_read`) |
| Merkle trees | depth | Every leaf lies under the root if the list fits (`root_under`, `append_under`). Trees of least depth fit (`tree_under`, `epoch_fits`), and the rules refuse blocks that overflow the tree of notes (`Chain.room`, `Ancs.splen`) or the height of the chain that the trees of epochs allow |
| An account's tree of keys (`Quo.au`) | depth $d$ | Keys past the first $2^d$ are not under the root. The statements admit such lists, and conclude for them, as for any account, that a quorum of the listed keys signed |
| Joins, cuts and parsers | length of the input | Any larger count gives the same result (`join_tree`, `gate_tree`, `cut_lists`, `bundles_count`, `rows_cut`, `merge_count`, `ops_count`) |
| Ordering the transparent transactions | their number | The same (`ready_count`, `ready_calls`) |
| Digest of the transparent pool | 256 bits of an id | It ends for distinct ids and words of 256 bits (`pool_tree`, `pool_net`), and otherwise the block is refused (`pool_refuses`) |
| Rows of the bit matrices | 128 entries | Any larger count decodes the six matrices alike (`matrix_digits`) |
| Factoring sums in the inner verifiers | 20 | Nine levels are enough for any sum (`factor_texts`) |
| Schedules and weights in towers | 40, 8; the number of factors | Enough for $2^{40}$ entries and 128 factors (`halves_count`, `tensor_count`), sizes that no theorem ties to the files; enough for any list (`eq_count`) |
| Tree over the list in a block proof's check (`ImagePinning.lt`) | height | A leaf must hold all its words, so a longer list is refused |
| Search for a shape's certificate (`crt`) | 4,000 candidates a level | What it finds is tested (`shB_ok`). It finds one at each level of the shapes of `shpBuilt` (`certificates`); for other shapes that is part of the compiled run of `recAll` |
| Counts read from a circuit file | caps such as 13, 32, 64 and 16,384 | The caps are part of how a file is read. The checks and the relations read the same capped lists. Some tests do not refuse a larger count; `Im.rng` admits more views than the 4,096 that are read |
| Parser of a memo (`PS.parse`) | whole entries that fit | A shorter tail is ignored, not refused |
| Reader of a cut (`rdCut`), under `fit_anchored` and `judge_end_bound` | height plus one | The same at any larger count when children have smaller heights, as the hypotheses give (`cut_count`) |
| Checks of a tower's circuits: `red` | number of solved columns | Nothing is left to substitute, and any larger count gives the same result (`red_count`) |
| Checks of a tower's circuits: `mon` | 9 and 1 | Enough for the products of up to eight bits that the check asks for (`mon_count`, `mon_depth`) |
| Checks of a tower's circuits: `split` | 99 | Enough for sums of up to 91,136 products (`split_count`); longer sums may be refused (`split_more`) |

The last three rows concern branches with a tower; `recAll` does not use them. That our files keep within the count of the last row is shown solely by [a compiled run](../../../code/recursion/masked-wallet-aggregation/circuit/release.out) in which the checks pass. The history circuits follow epoch trees to depth 13 (`exit`), which limits what an honest wallet can prove (`file_fits`) but not what the validator hashes.

`WalletProgram/StepBounds.lean` covers the counts on which wallets, hosts, signers and the row verifier recurse. Counts taken from the length of the input are enough (`leak_chunks`, `row_cut`, `host_merge`, `host_sort`, `makers_first`). The tree over the keys of a transparent account holds 128 words (`keys_root`, `keys_path`, `keys_calls`, `keys_tree`), which is 127 keys and the leaf for the view root (`view_keys`). The device does not refuse longer lists, of which some words are then not under the root; the games admit at most 64 keys. The search for a nonce and the reader of numbers give none when they run out, and an answer stays the same at larger counts (`nonce_more`, `number_more`).

## Reading the sources

Files with the same header usually repeat one proof for another variant, in another namespace. Names and comments use a shorter vocabulary than these notes do.

| In the sources | Meaning |
|-|-|
| end | A final theorem |
| break | A collision, or a preimage of a constant, among listed hash calls |
| dial | A setting. The standard ones are `Par.stdFour` |
| node | A validator, or a proof that verifies others |
| V, S | The statements for value and for spend authority |
| lane | The transparent pool. In a tower, the V or the S proofs |
| cell | A group of actions |
| pack | The payments under one proof, with their anchors |
| form | One proved version of a payment |
| press | The user's approval on the device |
| file | A closed epoch's published values, as a sorted Merkle tree |
| history slot | A format for those trees: `hGap` or the 4-ary `hQuad`. The *built slot* is `hQuad`, or its variant `ChainCircuits.hB`, which computes a nullifier in two calls and orders its two end words first and last |
| hidden child | An inner proof. The *history child*, inside V, shows that a note was unspent in closed epochs. The sync service's proof has a *service child*, in `ServiceChild/` and `HiddenChildCommitment/` |
| NL | A tower's wallet proof |
| seal, top | A final proof |
| image, pin | The circuit files, and their digest |
| `SliceQuantum` | The namespace of the bounds for one level of a tower, classical and quantum |
| profiles E, HU, W | Three ways to [sign and prove in either order](../../../goals.md#r6) |
| L0, `leakK` | The leakage that we aim for, and the design's larger leakage |
