# Frazil on ML-DSA-44 and ML-DSA-87

This patch adapts a copy of [frazil](../../frazil) so that its signatures verify under the standard verifiers of ML-DSA-44 or ML-DSA-87. It applies [the changes for these parameter sets](../../../proofs/other-sets-frazil.md), which are tables on half-integers, the same ring for both parts, keys on five values, phases modulo 11,264 on ML-DSA-44, and the profiles in section 7 of [the counts](../../calc/variants/sets_frazil_costs.out). The patch also adds the sizes of both parameter sets to [moulin-core](../../moulin/core), behind two features, and the example `count` to frazil. [The page](../../../ideas/across/other-sets.md) sets out the design.

## Scope

The patched code exists to take measurements. Its timing behaviour goes unchecked, and no proof covers it. The preprocessing engine is left at its ML-DSA-65 sizes. After patching, the crate builds for one of the two parameter sets and not for ML-DSA-65 any more, and it does not accept the levers, the sealed form or the robust form. There are no rows on coverings or of the robust form, and for that reason the two tests on coverings and the one on the robust form are skipped. The patch does not carry over the crate's other tests, its vectors or the crates that depend on it.

## Usage

In a copy of the folder code, run:

    patch -p1 < prototypes/frazil-sets/sets.patch
    python3 frazil/vectors/make.py 44 | cmp - frazil/src/tables/data44.rs    # makes the tables again, and checks levels and caps against calc/variants
    cargo test --release -p moulin-core                                # with no feature, as before the patch
    cargo test --release -p frazil --features set44,lab,whitened --lib --test e2e --test items --test keys -- --skip families --skip the_masks_of_verdict_bits --skip robust_form
    cargo bench -p frazil --bench rows --features set44,whitened -- 7-of-10 rounds=3 firsts=0 runs=4 batches=12 > 7-of-10.jsonl
    python3 prototypes/frazil-sets/sum.py 7-of-10.jsonl
    cargo bench -p frazil --bench rows --features set44,planted -- 7-of-10 rounds=3 firsts=0 runs=4 batches=12    # the control
    cargo run --release -p frazil --features set44,lab --example count -- 17 25 8 2 36 0    # bytes of an attempt, from the plan

For ML-DSA-87 the feature is set87, and make.py takes 87 and is compared with data87.rs.

## Tests and measurements

Each run performs a set-up on ML-KEM keys, generates a key through the key generation protocol and signs from real batches of preprocessing. Three standard verifiers check each signature. The tests assert that the scalar of the rejection test equals the logarithm of the ratio of the two Gaussian densities, and that a changed message, false replies and false points are rejected. As a control, the feature `planted` moves the level of the test down by 0.1 nat, a shift that must show up in the count of passes.

[model.py](model.py) provides the expected counts for each profile and the share `narrow` of messages whose steps name two positions and not three, at which the two-round profile reaches a mean of 2.15 rounds. [sum.py](sum.py) sets the measured rows next to these counts. [runs.txt](runs.txt) holds the reports.
