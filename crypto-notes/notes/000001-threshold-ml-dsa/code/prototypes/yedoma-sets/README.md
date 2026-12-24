# Yedoma on ML-DSA-44 and ML-DSA-87

This patch adapts copies of [yedoma](../../yedoma) and [its engine](../../seed-engine) so that they sign for the other two ML-DSA parameter sets, following sections 1 to 5 of [the proof](../../../proofs/other-sets-yedoma.md). For background, see [the page](../../../ideas/across/other-sets.md). Cargo features select the parameter set at build time. The version string in the profile records which set was built.

## Builds

| Features | Build |
|-|-|
| `set44` | ML-DSA-44: residues modulo 509, the rounding on 44 cells, gates of 9 bits, the fresh part of the nonce beside the low part, keys on five values |
| `set87,p509,early,short-gates` | ML-DSA-87: the same with the rounding on 16 cells and gates of 8 bits |
| `set87` | ML-DSA-87 on the circuits for ML-DSA-65, modulo 1021 and with gates of 10 bits |
| `early` | ML-DSA-65 with the fresh part beside the low part |
| none | ML-DSA-65, with the crate's vectors |
| `wrong-beta`, added to a build | a control: the tests read a bound on the shifts that is far too low |

## Running

In a copy of the `code` folder, apply the patch and run the commands below. Replace `F` with the features of one of the builds listed above:

    patch -p1 < prototypes/yedoma-sets/sets.patch
    cargo test --release -p yedoma --features lab                  # the crate's tests and vectors on ML-DSA-65
    cargo test --release -p yedoma --features F --lib --test e2e --test hostile --test released
    cargo test --release -p seed-engine --features lab,p509 --lib --test short --test short_ties --test dots -- --skip firm
    cargo bench -p yedoma --bench rows --features F -- 2-of-3 keygen=dealt at-once=1 firsts=0 runs=8 > rows.txt
    cargo run --release -p yedoma --example keys --features F > keys.txt
    python3 prototypes/yedoma-sets/table.py 44 rows.txt keys.txt   # the output beside the counts

## Tests

The unmodified verifiers check every signature. The driver also runs the standard signer's test on the low bits of $`\mathbf{w} - c\mathbf{s}_2`$, a check that no verifier can perform. For generated keys, the `released` test opens the key and confirms that every signature is identical, byte for byte, to the output of a passing attempt of the standard signer.

The unit tests evaluate the circuits in the clear, from the rounding or the nonce up to Mark. For three codes they cover every residue, and for seven they cover edge cases. For every shift, the high bits, near values, zones and marks have to agree with both the standard and [the proof](../../../proofs/other-sets-yedoma.md). Planted faults must also be detected.

The example `keys`, which the patch adds, measures key generation apart from the setup. The reports are in [runs.txt](runs.txt). Figures for bytes, rounds and counts do not depend on the machine.

## Limitations

The patch is for measurement. It makes no timing checks and is not bound to any proof. Sizes in the engine remain those for ML-DSA-65, namely a check ring of degree 29, 23 sums of the link modulo 509, streams from plain AES and 32 spare strings. All digits of a batch are drawn through a single window. The firm programs and locks of the engine retain the prime 1021. Under the `lab` feature, the tests exercise only ML-DSA-65. Comments that the patch does not touch give the values for ML-DSA-65.
