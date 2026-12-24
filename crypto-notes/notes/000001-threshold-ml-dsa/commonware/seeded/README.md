# chain-seeded

This crate implements the *pair*, a generic product of two certificate schemes for Simplex consensus. Its main half is a list of ML-DSA-65 votes, and [chain-prepared](../prepared/README.md) puts the fields of [Varve](../../ideas/seeds/varve.md) in its side half. [The specification](../../specs/simplex-seeded.md) defines the pair and [the proof file](../../proofs/simplex-seeded.md) holds its claims.

## Design

Finality comes from the pair's list half, and the side half has no part in it. Finality needs no assumptions beyond those of [the list scheme](../../specs/simplex-lists.md).

## Running

Run these from the commonware/ directory:

```
cargo run --release -p chain-seeded --example demo
cargo test -p chain-seeded
cargo bench -p chain-seeded --bench rows
```

The tests take two side halves: [a toy](tests/all/common/toy.rs) that marks the round alone, which the demo also takes, and a second list under other keys. The benchmark times lists alone and Commonware's own threshold scheme on the same steps.

## Correspondence with the specification

| Section of the specification | Item |
|-|-|
| 2, the pair | `Pair`, `Half`, `evidence::evidence` |
| the rules of these items on plain values | src/rules.rs |

## Requirements on the caller

This crate assumes that the caller meets the conditions below, and never checks them.

- The keys and coins of the side half must be drawn independently of the vote keys, or [as Varve's secret is](../../specs/simplex-seeded.md#2-the-pair), at one PRF term for each draw.
- Assess faults with `evidence::evidence`, since a list can hold a vote whose side half is false ([attack](../attacks/tests/seeded.rs)).
- Give no vote to a pair made by `Pair::for_certificates`.
- A validator that restarts inside an epoch in which it has voted, with the key of one half gone, takes `Pair::keeping_role`, or the engine panics on its journal ([test](tests/all/restart.rs)).
- Keep [the duties of the application and the driver](../../specs/commonware-interface.md#duties-of-the-application-and-the-driver), on which Theorem 1 rests.

## Verification

| Item | Evidence |
|-|-|
| Finality, with all secrets of the side half known | [Theorem 1](../../proofs/simplex-seeded.md#1-finality-does-not-lean-on-the-side-half), Consensus.paired and Consensus.jointSafety in Lean; [tests](tests/all/forgery.rs) with controls that forge |
| Verdicts on votes, and evidence | [tests](tests/all/votes.rs) and [more](tests/halves.rs), which fail under rows of tests/mutants.tsv |
| Formats | [vectors](vectors/formats.txt) |
| src/rules.rs acts as a second form of the same rules does (not an independent one) | [a twin](tests/twin/mod.rs) on random inputs, with a planted change |

The theorems concern the protocol. The Rust code is tested and has no refinement proof. The Simplex code comes from Commonware. Nothing in this crate branches on secret data.

## Limitations

Under a pair, a validator that cannot sign the side half cannot vote ([test](tests/all/votes.rs)). chain-prepared calls neither `Pair::keeping_role` nor `evidence::evidence`. There a node with no vote key runs on another journal, but a voter whose session secret no longer fits the table can stop on its journal when it restarts.

## See also

[Rows of bls-threshold](../../benchmarks/designs/bls-threshold.md), [rows of list-certificate](../../benchmarks/designs/list-certificate.md).
