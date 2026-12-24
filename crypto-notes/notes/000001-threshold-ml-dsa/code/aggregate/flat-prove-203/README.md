# aggregate-flat-prove-203

This crate provides the flat-aggregate prover at category 3, covering the whole, half and registered forms. It builds the source, tests and examples of [flat-prove](../flat-prove); the assumptions, map and limits are set out in that crate's README. For the construction, see [the page](../../../ideas/aggregate/aggregate.md), [the specification](../../../specs/moraine-flat.md) and [its part on the registered form](../../../specs/moraine-flat-registered.md).

    cargo run --release -p aggregate-flat-prove-203 --example demo
    cargo test -p aggregate-flat-prove-203
    RUSTFLAGS='-C target-cpu=native' cargo run --release -p aggregate-flat-prove-203 --example memory -- runs=5    # writes what runs/memory.txt holds

Benchmark figures appear in the [agg-flat-digest rows](../../../benchmarks/designs/agg-flat-digest.md) and the [agg-flat-registered rows](../../../benchmarks/designs/agg-flat-registered.md).
