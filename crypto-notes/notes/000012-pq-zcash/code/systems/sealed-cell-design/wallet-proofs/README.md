# The wallet proofs of the sealed-cell design

These runs cover the value proof P, the authority proofs Au0, Au, J and Arr (A.3 of [the page](../../../../notes/systems/sealed-cell-design.md)), and the variants of G.4, G.8 and K.3. The code is in the crates `values` and `authority` of [`shared/sealed-cells`](../../../shared/sealed-cells/), and needs what [the prover](../../../shared/cell-prototype/) needs.

    sh run.sh          # counts, attacks and tests, about six minutes
    sh run.sh times    # on one core, about ten minutes

| Output | What it holds |
|-|-|
| `counts.out` | Hash calls, capacity, bytes, verifier calls and bits of each circuit and shape |
| `attacks.out` | Each attack four times: against the relation and as a forced proof, with all checks and with its check deleted. Then the checks that the others imply, and a comparison with a model of the relations on plain integers |
| `tests.out` | Honest flows on real proofs (thresholds up to 15, 32 cells, joins of up to 16 parties), the variants, the joiner's tests, a search of the matrices for words that no constraint fixes, and the recovery of the key from a signer that measures only part of its code (A.10) |
| `times.out`, `times-no-gfni.out` | Medians and least times on one core of an Intel Xeon Platinum 8375C. Proving includes the prover's check of its output. The second file is for a build with AVX-512 alone, without GFNI and wide carry-less multiplication |

An attack is a witness for a false root, and a forced proof is what the prover makes of it when it ignores the failed constraints. The children of an attacked step are honest proofs. The checks inside the signature check and the recursive step have tests in their own crates.

The single-proof variant is run on honest flows and on the quorums of G.8, and has no attacks. The other half of the bridge is in [`../supply-option`](../supply-option/).
