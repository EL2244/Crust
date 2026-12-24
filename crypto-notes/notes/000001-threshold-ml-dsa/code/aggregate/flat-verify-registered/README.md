# aggregate-flat-verify-registered

The crate verifies flat Moraine aggregates in the registered-key form, at category 1. It compiles the source, tests and examples of [flat-verify](../flat-verify). The README there covers the assumptions, the map and the limits. [The specification](../../../specs/moraine-flat.md) defines the checks, and [the page](../../../ideas/aggregate/aggregate.md) walks through the design.

## Building and testing

Commands for the demo, the tests, and the memory and time of Derive:

```
cargo run --release -p aggregate-flat-verify-registered --example demo
cargo test -p aggregate-flat-verify-registered
cargo run --release -p aggregate-flat-verify-registered --features threads --example derive -- 64 1024 runs=5 times
```

The `threads` and `vector` features work the same way as in flat-verify.

## Proofs and measurements

The changes listed in `mutants.tsv` each make a proof about this crate's code fail. The [measured rows](../../../benchmarks/designs/agg-flat-registered.md) live among the benchmarks, and the Lean tree holds the [refinement proof from the code to the model](../../../lean/ties/Refine/FlatRegistered/Main.lean), which covers the default build.
