# aggregate-flat-prove-registered

This crate is the prover for flat aggregates of signatures under registered keys, at NIST security category 1. Its design is Flat Moraine, which [the page](../../../ideas/aggregate/aggregate.md) describes. The code implements [the specification](../../../specs/moraine-flat.md) and [its part on registered keys](../../../specs/moraine-flat-registered.md).

The crate builds the source, tests and examples of [flat-prove](../flat-prove). The assumptions, the map and the limits are set down in the README of that crate.

## Build and test

    cargo run --release -p aggregate-flat-prove-registered --example demo
    cargo test -p aggregate-flat-prove-registered
    RUSTFLAGS='-C target-cpu=native' cargo run --release -p aggregate-flat-prove-registered --example memory -- runs=5    # writes what runs/memory.txt holds

## Benchmarks

Figures for the prover appear in the [measured rows](../../../benchmarks/designs/agg-flat-registered.md).
