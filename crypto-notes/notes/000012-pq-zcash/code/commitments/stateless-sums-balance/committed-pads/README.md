# Committed pads as a late proof

This crate proves, for one party of $k$, the relation of [committed pads with listed hashes](../../../../notes/commitments/masked-sum-balance.md#the-listed-form), as a proof of its own. It gives the figures in Section G.4 of [the page on stateless sums](../../../../notes/commitments/stateless-sums-balance.md#g4-other-ways-to-balance). The proof system is [the BLAKE3 wallet proof](../../../../notes/short-proofs/blake3-leaf-proof.md), from [the shared workspace](../../../shared/blake3-proof/README.md), and needs AVX-512.

The party's advert is a 32-byte hash of a 256-bit salt and $v+2^{51}$, and each listed hash covers a 256-bit salt and a 64-bit pad. The circuit opens them, checks that $v+2^{51}$ has 52 bits, adds and subtracts the pads, and hashes the statement. Every call is keyed BLAKE3 under a public key that names its domain. One more call is the simulation trapdoor. There is one circuit for each $k$ and position.

`sh run.sh` writes these files.

| File | What it holds |
|-|-|
| `search.out` | For each $k$ from 2 to 16, the shortest hiding shape with 128-bit round errors in which the prover makes at most $2^{19}$ hash calls for leaves, trees and grinding, once with binary and once with ternary trees |
| `budgets.out` | The same search at $k=2$, 8 and 16, for budgets from $2^{18}$ to $2^{22}$ calls |
| `sizes.out` | For the shapes of `search.out`, the mean bytes of 40 proofs, the bytes per party with $z_i$ and half of each listed hash, and the hash calls of the verifier that a merge circuit runs |
| `rounds.out` | The round errors of those shapes, in bits, by Theorem 1 of the wallet proof |
| `tests.out` | Altered statements and proofs, and a value out of range |

`sh run.sh times` prints the mean times to prove and to verify on one core, and `pads_times.out` holds the medians of three such runs. Values, pads and salts come from fixed seeds. The prover uses randomness expanded from a seed that includes 32 bytes from the operating system. With ternary trees a proof's length depends on its challenges, so from run to run those rows of `sizes.out` vary by some tens of bytes, and the counts of places in `tests.out` by a few.
