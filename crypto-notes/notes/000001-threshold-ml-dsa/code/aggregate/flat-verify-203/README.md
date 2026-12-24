# aggregate-flat-verify-203

This crate verifies flat Moraine aggregates at category 3, in the whole, half and registered forms. It implements [the specification](../../../specs/moraine-flat.md). For an explanation of the design, see [the page](../../../ideas/aggregate/aggregate.md).

It reuses the source, tests and examples of [flat-verify](../flat-verify), building them at category 3. The flat-verify README sets out the assumptions, the map and the limits common to both crates. The features `threads` and `vector` do the same job here as in flat-verify.

## Build and test

    cargo run --release -p aggregate-flat-verify-203 --example demo
    cargo test -p aggregate-flat-verify-203
    cargo run --release -p aggregate-flat-verify-203 --features threads --example derive -- 64 1024 runs=5 times    # memory and time of Derive

For measurements, see the [measured rows](../../../benchmarks/designs/agg-flat-digest.md). The [refinement proof from code to model](../../../lean/ties/Refine/Flat203/Main.lean) covers the default build. Any change listed in `mutants.tsv` makes some proof of this build fail.

## Limits

Accepting an aggregate in the half form does not show that a signature exists.
