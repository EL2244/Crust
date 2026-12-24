# The hidden selector and the hidden child

This code goes with [Hiding which circuit a proof ran](../../../notes/zero-knowledge/hidden-selector-child-proof.md). The two new steps of the protocol are part of [the shared BLAKE3 prover](../../shared/blake3-proof/prover): `Circuit::family` and `Cx::selector` for the selector, `with_pieces` for pieces, `with_gate` for the gate, and `verify_family_in` for the verifier inside a merge. It takes families of 2, 4 or 8 circuits of one shape, none with bit constraints of its own.

Both crates need a processor with AVX-512 and carry-less multiplication. The prover is not constant-time.

## `prototype/`: cells, certificates and merges

| File in `src/` | What it holds |
| --- | --- |
| `cell.rs` | The cell relation in the keyed-data mode: the common rules, the inline check and the check of a certificate |
| `approval.rs` | The approval circuit |
| `sig.rs` | The two schemes. The preimage-proof signature comes from `shared/blake3-proof/auth`, and the line signature from `shared/cell-prototype/sigrows` |
| `registry.rs` | The registry polynomial, the gate's slopes and the accumulation of claims |
| `merge.rs` | Merge proofs over single circuits, families and other merges, with the outer verifier |
| `system.rs`, `lineup.rs` | Setup of single cells, families in pieces and the certificate's registry; the cells that the page compares |
| `wallet.rs` | Test accounts, transactions and certificates |

    cd prototype
    sh run.sh counts   # shapes.txt, shapes.out, counts.out
    sh run.sh tests    # tests.out, for both crates
    sh run.sh bench    # bench.out, on one core, in about six minutes

`shapes.py` chooses the shapes and computes their round errors, verifier calls and privacy bounds. It also prints three shapes that the crate does not build: a cell with six inline checks, and the certificate's two proofs at 148 bits. In the outputs, `one` is the ordinary cell, `both` has both verifiers inline, `two` chooses between them by the selector, `four` and `sixteen` have that many inline checks, `child` has room for a child, and `all` has two schemes and a child. The suffix `-fast` marks the faster shapes, and `-shared` a cell whose checks share one matrix. The number after a name in `bench.out` is the member. Proof lengths depend on the challenges.

The tests in `tests/attacks.rs` make real proofs at these shapes. Checks have names, and an attack must fail against the circuit and succeed once the named check is deleted.

| Test | What it checks |
| --- | --- |
| `every_member_proves_and_merges`, `thresholds_in_one_cell`, `two_sides_and_two_cells`, `schemes_and_child_together` | Honest payments by all kinds of member verify and merge, among them 3-of-5 and 15-of-15 in one cell, with seeded and with true randomness |
| `tie` | With a second verifier that accepts everything, an account under the first is spent exactly when the tie is deleted |
| `allowed_ids` | Condition (D4): a merge that lets the prover name indices accepts an unsigned spend |
| `third_claim` | Condition (D5): a merge that drops the gate's claim accepts a cell that creates value |
| `gate_stops_a_forged_child`, `false_pair_without_a_child` | A false pair at the gate is rejected, also when it comes from a certificate with no signatures. An account that has not opted in is safe without the gate |
| `rules_of_the_inline_check`, `rules_of_the_approval_circuit`, `rules_of_the_member_with_a_child`, `bits_of_the_approval_rules`, `unlisted_schemes` | The rules that count approvals |
| `common_rules` | The rules on statements, links, notes, scopes, runs and balance |
| `heights`, `altered_merges` | A merge of merges verifies, and its height must exceed its children's. A merge with a changed statement, accumulator, height or proof is refused |
| `one_signer_cannot_stall` | Signatures are tested before the least indices are taken |
| `trapdoor_simulates` | With a test target and its preimage, member 0 proves the statement of a 15-of-15 payment |
| `replayed_pads_show_the_member` | Two builds that draw the same pads reveal the gate's first slope |
| `every_message_of_the_new_rounds_matters`, `setup_tests_*` | Changed messages and faulty setups are refused |

The wallet is a test harness. Its keys and notes come from fixed seeds, its notes are placed in the tree without being minted, and its transactions have no transparent part.

## `selector/`: the two steps on small shapes

| Test in `tests/family.rs` | What it checks |
| --- | --- |
| `any_member_explains_the_view` | Given a proof by one member, with or without a gate, it holds the challenges fixed and solves for masks under which another member sends the same messages and opens the same symbols. With equal pads, the two members' messages differ. |
| `non_boolean_selector` | Two members prove that a word is 5 and that it is 6. A selector outside {0, 1} proves that it is 9, exactly when the constraint that makes the selector a bit is deleted. |
| `family_duty`, `gate_duty` | A family in which a member reads a word of a pad is refused. |
| `every_word_matters` | For every fifth word of a proof, flipping one bit makes the verifier reject. |
| `pads_come_from_the_tape` | A change in the prover's tape of true randomness makes the same change in the selector pad. |
