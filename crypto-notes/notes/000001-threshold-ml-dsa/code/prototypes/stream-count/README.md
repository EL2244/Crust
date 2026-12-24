# Stream counts for Frazil for large groups

This prototype patches a copy of the Keccak implementation in [common/mldsa](../../common/mldsa) to count calls, bytes read out and permutations separately per holder and per label. The patch also adds the example `streams`, which runs [frazil-large](../../frazil-large) with a dealt key. It runs one batch of [kits](../../frazil-large/README.md) and one batch of attempts with Commit, and then produces lists until no attempts remain. For one kit, one attempt and one list, it prints the mean counts as well as the counts of the busiest holder. [large_streams.py](../../calc/variants/large_streams.py) carries these figures into [the limits of the proof under adaptive corruption](../../../proofs/seed-engine-large-adaptive.md).

## Scope

Use the patched copy only for measurement. Because its counters take locks and expose lengths, it is not fit for timing, and it must not be used with real keys. The calls that draw noise and challenges go to the Keccak in moulin-core and are left uncounted.

## Usage

In a copy of the code folder, apply the patch and then run the example:

    patch -p1 < prototypes/stream-count/count.patch
    cargo run --release -p frazil-large --example streams -- 67 100 33

As a control, the final line of output reports one KMAC call reading 1,000 bytes, which uses ten permutations. Reports for 17 of 25, 34 of 50 and 67 of 100 are in [runs.txt](runs.txt).
