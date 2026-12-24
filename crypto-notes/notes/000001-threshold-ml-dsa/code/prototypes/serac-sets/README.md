# Serac on ML-DSA-87

[This patch](set87.patch) adapts a copy of [serac](../../serac) so that it produces signatures that the standard ML-DSA-87 verifiers accept (`ml-dsa`, `fips204` and `aws-lc-rs`, through [common/harness](../../common/harness)), following [the file on other parameter sets](../../../proofs/other-sets-serac.md). It uses the constants of Table 1 of that file, either of the two nonce tables, and keys on five values, generated either by a dealer or by the program of section 4. It adds two functions on roots to [the engine](../../seed-engine) and gives [nunatak-cores](../../nunatak-cores) the lengths for this parameter set, so in the copy that crate serves Serac alone. The design is described in [the page](../../../ideas/across/other-sets.md).

## Scope

The patch is meant for measurement. It does not check timing, nor is it tied to a proof. The engine retains its ML-DSA-65 sizes. With the short table, the nonce is held doubled in the 17-bit ring in place of the 16-bit ring. All rows use 10-bit cells with six kept digits (11 bits at 17 of 25). A key has one, two or four stages. The examples open keys, nonces and kits and compute on them in floating point.

## Usage

[run.sh](run.sh) creates the copy in a folder WORK, patches it, writes the tables (vectors/make.py, mpmath) and prints a report. It builds for x86-64-v3. The second argument chooses the nonce table (`short` or `long`), or `base` for the unpatched crate:

    bash run.sh WORK short rows 7-of-10 runs=4 batches=16  # bytes, rounds and rates, each signature under three stock verifiers
    bash run.sh WORK short example control                 # verdicts on signatures, on a changed bit and on another message
    bash run.sh WORK short example numbers                 # the number of the test against the log-ratio, its rate, and the lean of responses
    bash run.sh WORK short example keys 5000               # runs of key generation that fail, and the values of keys
    bash run.sh WORK base example keys 40000               # the same on ML-DSA-65
    bash run.sh WORK short example plans                   # bytes and rounds of the built programs at computed pass rates
    bash run.sh WORK short test serac --test keygen        # the crate's tests, where the patch carries them over

## Tests

The patch ports the tests attacks, e2e, hiding, items, keygen, keys, labels, once, refusals and rules; hostile, hostile_keys and stack pass unchanged. In keygen it adds tests with false claims on the kept powers, on the fifth powers and on the replies that drop candidates; it drops the test that no trit serves twice, which reads values as two trits, and has none in its place. The tests counts, lean, noise and sealed, the unit tests and the test vectors keep the ML-DSA-65 constants and do not apply to the copy. The patch does not cover the robust form, the engine sizes for this parameter set, or ML-DSA-44.

## Output

A `rows` line, which [sum.py](sum.py) forms, reports means for the busiest party and for a later signature, counted as in [the benchmarks](../../../benchmarks/README.md); TIMES=yes adds processor time. Bytes, rounds and counts do not depend on the machine. The reports are in [runs.txt](runs.txt).
