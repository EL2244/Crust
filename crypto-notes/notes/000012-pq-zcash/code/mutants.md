# Mutants

To see what our tests are worth, we alter programs, circuits and models in one place at a time and run the tests again. They notice 2,774 of 2,981 alterations of prototypes and 1,459 of 1,468 of circuits, and attackers win against 1,498 of 1,735 weakened rules.

The tables list the runs that go through a list of alterations and give a verdict on each. They leave out the controls in which a forgery is built for one check and passes once that check is deleted, faults injected into running firmware, and most runs with a handful of variants. [`runs.tsv`](runs.tsv) has the command behind each output, and `python3 mutant_table.py` writes this page.

## Programs

The source of a prototype is altered, and its ordinary tests run. Every alteration that they miss has a line in a file of reasons, which are argued from the source.

| Folder | What is altered | Noticed | Missed | Outputs | On those missed |
|-|-|-:|-:|-|-|
| `systems/logged-design/chain/validator` | clauses, comparisons, constants and caps of the C++ validator's ledger rules | 163 | 25 | [mutants.out](systems/logged-design/chain/validator/mutants.out) | [mutants_kept.txt](systems/logged-design/chain/validator/mutants_kept.txt) |
| `systems/logged-design/chain` | tests in the C++ validator's proof checks | 52 | 0 | [compare_proofs_mutants.out](systems/logged-design/chain/compare_proofs_mutants.out) |  |
| `systems/logged-design/chain` | clauses, comparisons, constants and hash inputs of the Python validator | 312 | 10 | [mutants.out](systems/logged-design/chain/mutants.out), [mutants_text_ledger.out](systems/logged-design/chain/mutants_text_ledger.out) | [mutants_kept.txt](systems/logged-design/chain/mutants_kept.txt) |
| `systems/logged-design/chain` | the same, of the wallet and the device | 176 | 19 | [mutants_text_wallet.out](systems/logged-design/chain/mutants_text_wallet.out) | [mutants_kept.txt](systems/logged-design/chain/mutants_kept.txt) |
| `systems/logged-design/chain` | the name sets and the close of an era | 21 | 3 | [mutants_close.out](systems/logged-design/chain/mutants_close.out) | [mutants_kept.txt](systems/logged-design/chain/mutants_kept.txt) |
| `systems/logged-design/chain/seal` | tests of the block proof's verifier | 113 | 74 | [mutants.out](systems/logged-design/chain/seal/mutants.out) | [mutants_kept.txt](systems/logged-design/chain/seal/mutants_kept.txt) |
| `recursion/depth-tolerant-merge` | checks, claims and hash inputs | 257 | 5 | [mutants.out](recursion/depth-tolerant-merge/mutants.out) | [mutants_kept.txt](recursion/depth-tolerant-merge/mutants_kept.txt) |
| `recursion/oracle-free-merging/tests` | tests of the verifier and equations of slots | 241 | 4 | [mutants.out](recursion/oracle-free-merging/tests/mutants.out) | [mutants_kept.txt](recursion/oracle-free-merging/tests/mutants_kept.txt) |
| `recursion/four-coin-merge-node` | checks, hash inputs and weights | 63 | 0 | [mutants.out](recursion/four-coin-merge-node/mutants.out) |  |
| `quantum-proofs/quantum-lattice-fold-extraction/proof` | checks, constraints and hash inputs | 52 | 0 | [mutants.out](quantum-proofs/quantum-lattice-fold-extraction/proof/mutants.out) |  |
| `delivery/lattice-building-blocks/prototype` | checks of verifiers, hosts and readers | 121 | 0 | [mutate.out](delivery/lattice-building-blocks/prototype/mutate.out) |  |
| `signing/product-lane-signature-proof/standalone` | chosen bugs in prover, verifier and relation | 52 | 0 | [mutants.out](signing/product-lane-signature-proof/standalone/mutants.out) |  |
| `zero-knowledge/statistical-unlinkability/prototype` | chosen constraints | 13 | 0 | [mutate.out](zero-knowledge/statistical-unlinkability/prototype/mutate.out) |  |
| `short-proofs/inversion-gates` | checks of two verifiers | 21 | 2 | [deletions.out](short-proofs/inversion-gates/deletions.out) | [deletions_kept.txt](short-proofs/inversion-gates/deletions_kept.txt) |
| `shared/cell-prototype/wallet` | checks and hash inputs of the cell design's wallet model, under random histories and then one aimed case each | 444 | 9 | [mutants.out](shared/cell-prototype/wallet/mutants.out), [aimed.out](shared/cell-prototype/wallet/aimed.out) | [mutants_kept.txt](shared/cell-prototype/wallet/mutants_kept.txt) |
| `shared/cell-prototype/delivery` | integers and operators of the diversified KEM, drawn by rule | 166 | 19 | [mutants.out](shared/cell-prototype/delivery/mutants.out) | [mutants_kept.txt](shared/cell-prototype/delivery/mutants_kept.txt) |
| `shared/sealed-cells/kem` | the same, of ML-KEM and its wrappers | 137 | 14 | [mutants.out](shared/sealed-cells/kem/mutants.out) | [mutants_kept.txt](shared/sealed-cells/kem/mutants_kept.txt) |
| `shared/uniform-ciphertext` | chosen bugs in the padding code and the wrappers | 66 | 3 | [mutants.out](shared/uniform-ciphertext/mutants.out) | [mutants_kept.txt](shared/uniform-ciphertext/mutants_kept.txt) |
| `delivery/delivery-and-authority/many-key-kem` | chosen bugs | 33 | 0 | [mutants.out](delivery/delivery-and-authority/many-key-kem/mutants.out) |  |
| `delivery/diversified-kem` | chosen bugs, and modular reductions left out | 26 | 0 | [test.out](delivery/diversified-kem/test.out) |  |
| `delivery/trial-decapsulation` | checks of the scanner | 9 | 0 | [test.out](delivery/trial-decapsulation/test.out) |  |
| `sets/pruned-epoch-nonspend/streaming` | chosen bugs in the streaming wallet | 31 | 0 | [planted.out](sets/pruned-epoch-nonspend/streaming/planted.out) |  |
| `shared/device-shell` | checks of the wallet shell | 77 | 8 | [test.out](shared/device-shell/test.out) | [test_kept.txt](shared/device-shell/test_kept.txt) |
| `shared/mldsa-signer` | checks of the device's ML-DSA verifier | 13 | 0 | [checks.out](shared/mldsa-signer/checks.out) |  |
| `systems/flat-ledger-theorems/chain` | rules of the flat design's test chain | 11 | 0 | [walk-mutants.out](systems/flat-ledger-theorems/chain/walk-mutants.out) |  |
| `systems/lattice-node-design` | rules of device and wallet, each under an attack aimed at it | 55 | 12 | [fuzz.out](systems/lattice-node-design/fuzz.out) | [fuzz_kept.txt](systems/lattice-node-design/fuzz_kept.txt) |
| `systems/lattice-node-design/tests` | chosen bugs in the field and the kernels | 32 | 0 | [kernel_checks.out](systems/lattice-node-design/tests/kernel_checks.out) |  |
| `systems/lattice-node-design/tests` | chosen bugs in the samplers, filters and tests of admission | 17 | 0 | [sampler_checks.out](systems/lattice-node-design/tests/sampler_checks.out) |  |

## Circuit files

A circuit, or the file that describes it, is altered, and the program that checks it runs. Alterations missed have reasons as above.

| Folder | What is altered | Noticed | Missed | Outputs | On those missed |
|-|-|-:|-:|-|-|
| `systems/recursive-machine-checks` | proof parameters, bit matrices and constraints of the recursive design | 398 | 0 | [mutants.out](systems/recursive-machine-checks/mutants.out) |  |
| `systems/proof-tower-machine-checks` | the tower's circuit file | 56 | 0 | [mutants.out](systems/proof-tower-machine-checks/mutants.out) |  |
| `short-proofs/graded-tower-seal/proofs` | the graded tower's circuit file | 20 | 0 | [faults.out](short-proofs/graded-tower-seal/proofs/faults.out) |  |
| `recursion/masked-wallet-aggregation/circuit` | the masked seal's files | 15 | 0 | [controls.out](recursion/masked-wallet-aggregation/circuit/controls.out) |  |
| `recursion/masked-wallet-aggregation-layouts/lemma-check` | the program that a block proof proves | 24 | 0 | [run.out](recursion/masked-wallet-aggregation-layouts/lemma-check/run.out) |  |
| `quantum-proofs/quantum-query-pcd/prototype` | the verifier's list of operations and the index | 27 | 0 | [recursion.out](quantum-proofs/quantum-query-pcd/prototype/recursion.out) |  |
| `systems/prime-measured-costs/rows` | constraints of the prime-field design, by their place in the source; noticed by the tests (361) or the Lean check (397) | 408 | 6 | [deletions.out](systems/prime-measured-costs/rows/deletions.out) | [deletions_kept.txt](systems/prime-measured-costs/rows/deletions_kept.txt) |
| `systems/cell-design/circuit-checks` | named constraints of the cell design's circuits | 273 | 3 | [standard-deleted.out](systems/cell-design/circuit-checks/standard-deleted.out), [keyed-deleted.out](systems/cell-design/circuit-checks/keyed-deleted.out), [base-merges-deleted.out](systems/cell-design/circuit-checks/base-merges-deleted.out) | [deleted_kept.txt](systems/cell-design/circuit-checks/deleted_kept.txt) |
| `systems/sealed-cell-design/circuit-checks` | the same, of the sealed-cell design | 159 | 0 | [deleted.out](systems/sealed-cell-design/circuit-checks/deleted.out), [flat-deleted.out](systems/sealed-cell-design/circuit-checks/flat-deleted.out) |  |
| `systems/standard-parts-design/circuit-checks` | the same, of the standard-parts design | 66 | 0 | [deleted.out](systems/standard-parts-design/circuit-checks/deleted.out) |  |
| `keys/hash-key-blinding/circuits` | the key proof, the link and their verifiers | 13 | 0 | [controls.out](keys/hash-key-blinding/circuits/controls.out) |  |

## Attacks on weakened rules

A rule of a small model, or of the lattice-node prototype, is switched off, and scripted or random attackers play. Every rule that none of them breaks has a reason as above. Many reasons name a second rule, and the two fall together in a stored run. Others argue that no guarantee needs the rule. Some wins cost no funds or privacy and only trip a check of the model, as the READMEs of the folders say.

| Folder | What is altered | Noticed | Missed | Outputs | On those missed |
|-|-|-:|-:|-|-|
| `systems/recursive-pruned-ledger` | checks and hash inputs | 190 | 30 | [tally.out](systems/recursive-pruned-ledger/tally.out) | [switches_kept.txt](systems/recursive-pruned-ledger/switches_kept.txt) |
| `systems/hash-signature-ledger` | checks and hash inputs | 91 | 6 | [attacks.out](systems/hash-signature-ledger/attacks.out) | [attacks_kept.txt](systems/hash-signature-ledger/attacks_kept.txt) |
| `systems/thin-ledger` | rules | 44 | 0 | [fuzz.out](systems/thin-ledger/fuzz.out) |  |
| `systems/flat-ledger-theorems/symbolic-privacy` | wallet rules and items of the leak | 40 | 0 | [mutants.out](systems/flat-ledger-theorems/symbolic-privacy/mutants.out) |  |
| `systems/flat-ledger-memos/real-ideal` | rules, items of the leak and parts of the simulator, under random scripts and then aimed ones | 90 | 5 | [run.out](systems/flat-ledger-memos/real-ideal/run.out), [aimed.out](systems/flat-ledger-memos/real-ideal/aimed.out) | [aimed_kept.txt](systems/flat-ledger-memos/real-ideal/aimed_kept.txt) |
| `systems/logged-design/privacy-model` | wallet rules and items of the leak, under random scripts and then aimed ones | 91 | 24 | [mutants.out](systems/logged-design/privacy-model/mutants.out), [controls.out](systems/logged-design/privacy-model/controls.out), [aimed.out](systems/logged-design/privacy-model/aimed.out) | [aimed_kept.txt](systems/logged-design/privacy-model/aimed_kept.txt) |
| `zero-knowledge/privacy-game` | planted leaks, some of them under several settings, under searches and then aimed plays | 121 | 16 | [plants.out](zero-knowledge/privacy-game/plants.out), [slack.out](zero-knowledge/privacy-game/slack.out), [aimed.out](zero-knowledge/privacy-game/aimed.out) | [aimed_kept.txt](zero-knowledge/privacy-game/aimed_kept.txt) |
| `wallets/invoice-once` | rules of ledger, device and host, under searches and then aimed plays | 76 | 6 | [search_mutants.out](wallets/invoice-once/search_mutants.out), [hostile_mutants.out](wallets/invoice-once/hostile_mutants.out), [honest_mutants.out](wallets/invoice-once/honest_mutants.out), [aimed.out](wallets/invoice-once/aimed.out) | [mutants_kept.txt](wallets/invoice-once/mutants_kept.txt) |
| `wallets/scan-stateless-wallet/model` | rules, alone or in pairs | 38 | 2 | [properties.out](wallets/scan-stateless-wallet/model/properties.out) | [properties_kept.txt](wallets/scan-stateless-wallet/model/properties_kept.txt) |
| `keys/deferred-authorization-debts` | checks | 47 | 1 | [debts_mut.out](keys/deferred-authorization-debts/debts_mut.out) | [debts_kept.txt](keys/deferred-authorization-debts/debts_kept.txt) |
| `systems/consensus-checks-swaps` | rules | 24 | 0 | [swap.out](systems/consensus-checks-swaps/swap.out) |  |
| `systems/logged-design/ledger-model` | rules of the ledger, under random worlds and then aimed attacks; a tripped check of the model counts | 270 | 48 | [deletions_all.out](systems/logged-design/ledger-model/deletions_all.out), [aimed.out](systems/logged-design/ledger-model/aimed.out) | [aimed_kept.txt](systems/logged-design/ledger-model/aimed_kept.txt) |
| `systems/logged-design/game-model` | rules of the games, under random and scripted attackers and then aimed attacks | 286 | 83 | [deletions_ledger.out](systems/logged-design/game-model/deletions_ledger.out), [deletions_once.out](systems/logged-design/game-model/deletions_once.out), [deletions_privacy.out](systems/logged-design/game-model/deletions_privacy.out), [deletions_aimed.out](systems/logged-design/game-model/deletions_aimed.out), [flat.out](systems/logged-design/game-model/flat.out) | [deletions_kept.txt](systems/logged-design/game-model/deletions_kept.txt) |
| `systems/lattice-node-design/tests` | the same device rules, under random hosts | 20 | 13 | [fuzz_deletions.out](systems/lattice-node-design/tests/fuzz_deletions.out) | [fuzz_deletions_kept.txt](systems/lattice-node-design/tests/fuzz_deletions_kept.txt) |
| `zero-knowledge/recursive-privacy-liveness/encrypted-memos` | tests and hash inputs, under random walks and then aimed plays | 15 | 0 | [walk-mutants.out](zero-knowledge/recursive-privacy-liveness/encrypted-memos/walk-mutants.out), [mutants.out](zero-knowledge/recursive-privacy-liveness/encrypted-memos/mutants.out), [address_tag.out](zero-knowledge/recursive-privacy-liveness/encrypted-memos/address_tag.out), [outside.out](zero-knowledge/recursive-privacy-liveness/encrypted-memos/outside.out) |  |
| `recursion/proof-cycle-twins-census/abstract` | hash inputs and checks of an abstract recursion | 11 | 2 | [mutants.out](recursion/proof-cycle-twins-census/abstract/mutants.out) | [mutants_kept.txt](recursion/proof-cycle-twins-census/abstract/mutants_kept.txt) |
| `sets/generational-nullifiers/model` | checks | 21 | 0 | [test_bindings.out](sets/generational-nullifiers/model/test_bindings.out), [test_classes.out](sets/generational-nullifiers/model/test_classes.out) |  |
| `wallets/fee-note-channel/prototype` | rules, under aimed traces | 23 | 1 | [directed.out](wallets/fee-note-channel/prototype/directed.out) | [directed_kept.txt](wallets/fee-note-channel/prototype/directed_kept.txt) |
