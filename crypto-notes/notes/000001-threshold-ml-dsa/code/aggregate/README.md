# Moraine aggregate crates

The crates here produce and check proofs that many ML-DSA-65 signatures verify under the unmodified FIPS 204 scheme. A Moraine aggregate is one short proof in place of a list of signatures; the forms are described and compared on [the page on aggregation](../../ideas/aggregate/aggregate.md). The half form proves only the ring equations, and its acceptance does not show that a signature exists. Each form comes with a prover and two verifiers:

| Form | Specification | Prover | Verifier |
|-|-|-|-|
| flat, half and registered flat | [flat](../../specs/moraine-flat.md), [registered](../../specs/moraine-flat-registered.md) | [flat-prove](flat-prove) and its two builds | [flat-verify](flat-verify) and its two builds, [flat-reference](flat-reference) |
| two layers, module digest | [scheme](../../specs/moraine-two-layer.md), [outer proof](../../specs/aggregate-proof-system.md), [inner proof](../../specs/aggregate-inner-proof.md) | [prove](prove) | [verify](verify), [reference](reference) |
| ring digest, and near category 3 | [variants](../../specs/two-layer-variants.md) | prove | verify, [variants-reference](variants-reference) |
| unregistered keys | [unregistered keys](../../specs/unregistered-keys.md) | prove | verify, variants-reference |
| the tree, which merges proofs | [tree](../../specs/moraine-tree.md) | prove | verify, variants-reference |

## Building and running

The `aggregate` crate, in [api](api), gathers the calls for the two-layer forms. With `RUSTFLAGS=-Ctarget-cpu=native` set:

    cargo run --release -p aggregate --example demo
    cargo test -p aggregate -- --include-ignored    # with a long test of an hour of one core; allow 10 GB
    cargo bench -p aggregate --bench rows
    cargo run --release -p aggregate --features cheat --example remake

For the flat forms the command is `cargo run --release -p aggregate-flat-prove --example demo`; for the other builds, append `-203` or `-registered` to the crate name. Setting `RUSTFLAGS='-C target-cpu=native'` speeds the provers up many times over.

## Trusted code

A verifier must be correct. A prover need not be, since a fault in a prover leads to a refusal. Hence the code to trust consists of a verifier, its tables and the circuits the tables are generated from. The trusted code is:

- [reference](reference), a straightforward verifier for two-layer Moraine, written solely from the specifications, with one function per step;
- [verify](verify), whose default build has a [refinement proof in Lean](../../lean/ties/Refine/Aggregate) for two layers on the module digest;
- [digest](digest), the extractable digest along with the trapdoor used in its proof, which has a refinement proof in Lean;
- [registry](registry), the plain form of the commitment to keys, and the default build of [flat-verify](flat-verify), both of which also have refinement proofs in Lean;
- [circuits](circuits), from which the verifiers' tables are generated, together with the code in [prove](prove/README.md) and [flat-prove](flat-prove/README.md) that writes the tables and pins.

In the proofs for digest and for `check_signature` of verify, the model of challenge sampling (SampleInBall) reads at most 256 bytes of hash output, matching the code, and produces no challenge beyond that bound; FIPS 204 permits any limit of 221 bytes or more ([bounds on steps and bytes](../../lean/BOUNDS.md#s4)). For a signed string longer than 71 bytes, `check_signature` and [its model](../../lean/ties/Refine/Aggregate/Statement/Lists.lean) stop at the 136 bytes the circuit reads, which is below that minimum limit, and as a result reject some honest signatures. The proofs for verify and flat-verify take as premises tests on the lists of the built circuits and on the crates' table files; scripts in [lean/run](../../lean/run) and [lean/ties/test](../../lean/ties/test) carry out these tests ([premises tested by programs](../../lean/BOUNDS.md#premises-that-a-program-tests)).

[flat-reference](flat-reference) and [variants-reference](variants-reference) are plain second verifiers, which the tests set beside the trusted ones. Every other crate is optimized for speed.

## Verifier performance

The default builds of [verify](verify) and [flat-verify](flat-verify) are safe and portable; the sha2 crate chooses its kernels at run time. When compiled for the target processor, with its tables loaded, the default build of verify needs 30 ms to check a two-layer aggregate of 683 signers on one message ([rows](../../benchmarks/designs/moraine-two-layer.md)). Enabling the feature `clmul` swaps in only the processor's carry-less multiplication, confined to one small module of unsafe code, and cuts the time to [3.6 ms](../../benchmarks/designs/moraine-two-layer.md#verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-small-build-clmul). The `vector` feature brings in further kernels with unsafe code, and the check then runs in [0.73 ms](../../benchmarks/designs/moraine-two-layer.md#verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-small).

## Shared crates

[circuits](circuits) specifies the statements proved by the two-layer proofs and builds the pinned tables. [hash](hash) contains the SHA-512 oracles; the default verifiers take only its constants and, in verify, its numbering of trees. [vectors](vectors) has the test cases run by the verifiers of the two-layer forms. The provers and circuits use [simd](simd) and [buffers](buffers). Tests of the crates with unsafe code also run under [sanitizers and Miri](../tools/README.md#sanitizers-and-miri). [list](list) checks a plain list on the same kernels, as a baseline. Folders with a suffix build the same source over other fields or parameters (circuits and prove with -gf128, -gf192, -narrow and -ring; for example [prove-gf128](prove-gf128)) or with a fixed selection of features (verify-clmul and verify-portable).
