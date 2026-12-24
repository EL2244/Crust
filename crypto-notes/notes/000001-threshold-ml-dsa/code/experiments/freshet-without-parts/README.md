# freshet-without-parts

This crate tests [freshet](../../freshet) built with no features enabled. The freshet crate's own tests all enable the `lab` and `parts` features, and no other tests exercise a build without them. For the design, see [the page](../../../ideas/chain/freshet.md) and [the specification](../../../specs/freshet.md).

## Running

From the `code` directory:

```
cargo test -p freshet-without-parts
```

This crate must not be tested alongside other crates. Cargo unifies features across all crates built in a single invocation. Building it with crates that enable `parts` or `lab` would switch those features on, and the tests fail if either is enabled.

## Contents

The snippets in `src/lib.rs` use calls and modules that a featureless build does not expose, and they are required not to compile. The test `whole` performs a preparation and one view with nothing but the calls that such a build exposes. `tests/mutants.tsv` lists changes that open or close a call, a field or a module of freshet, for `python3 tools/test-mutants.py experiments/freshet-without-parts`.

## Coverage

None of this is backed by a Lean proof. The test uses four parties and checks that the table, the holdings and the card match [the vectors](../../freshet/vectors/prepare.txt), and that the stock verifiers accept the finalization. Dishonest runs and other sizes are not tested.
