# attacks-aggregates

These tests start from a statement that already has one accepted aggregate and build a second accepted aggregate for the same statement, targeting the crates of [Moraine](../../aggregate). They demonstrate that an aggregate's bytes are not unique, which means an aggregate used as a threshold signature [cannot be strongly unforgeable](../../../proofs/aggregate-limits.md#2-strong-unforgeability-needs-unique-signatures). The crates run with all checks from the specifications enabled; no rule is dropped. This limit is documented in the specifications for [the two-layer form](../../../specs/moraine-two-layer.md#11-what-the-caller-must-ensure) and [the flat forms](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure).

## Threat model

For the first two test files, the attacker has one published aggregate and the verifier's inputs but neither a key nor a signature. For the third, the attacker has the signatures and runs the prover.

## Running the tests

Run `cargo test -p attacks-aggregates -- --nocapture` in `code`. Once the provers are built, the run needs roughly four minutes on 8 cores.

## Tests

Each row lists the change that produces a second aggregate, the change used as a control, and the test file.

| Move | Control | Test |
|-|-|-|
| another value of the last nonce, two layers | the nonce before the last | [two_layers.rs](tests/two_layers.rs) |
| the same, flat forms at category 1 | the same | [flat.rs](tests/flat.rs) |
| a second proof under another counter, flat forms at category 3 | the same counter | [second_proof.rs](tests/second_proof.rs) |

## Results

None of these results is verified in Lean.

Across five [stored two-layer aggregates](../../aggregate/vectors/data/two-layer) and four [flat objects](../../aggregate/flat-verify/data), finding a second accepted object required between 8,735 and 72,810 trials, with a mean of 30,518 (15 bits of grinding predict 32,768). These counts are asserted in [two_layers.rs](tests/two_layers.rs) and [flat.rs](tests/flat.rs), and change if the stored objects are made again. Each second object differs from the first only in the last nonce. It names the same signers and does not verify on a different message. [The plain verifier](../../aggregate/reference) also accepts these five. The control instead changes the nonce before the last, with both nonces passing the grinding condition, and here the last equation of the opening rejects the object.

At category 3, each of the whole and half forms gave two accepted objects on nine signatures.

## Limitations

Every trial runs the full verification, while an attacker who keeps the transcript state needs one hash call per trial. The search uses the build with vector kernels.

Since the last message of an opening is sent in full, an outsider could also recompute the last rounds. This is not tested. At category 3, the last nonce of a flat object determines the queries, which means finding a new one requires the committed rows, and no test attempts this. No tests cover the ring, tree, registered or unregistered forms.

Any signer or message that a second object reveals is already revealed by the first.
