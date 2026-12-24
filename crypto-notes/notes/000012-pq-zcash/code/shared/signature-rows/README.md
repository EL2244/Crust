# Checking ML-DSA signatures inside a wallet proof

This prototype [verifies ML-DSA inside a payment's proof](../../../notes/signing/hidden-stock-signatures.md), so that neither key nor signature is published. The code calls one such check a signature *row*, and a standard key a *stock* key.

It builds on [blake3-proof](../blake3-proof), needs AVX-512 and carry-less multiplication, and is not constant-time.

    RUSTFLAGS='-C target-cpu=native' cargo test --release
    sh sizes.sh
    python3 times.py

The script's output, `sizes.out`, covers proofs for two inputs and two outputs. It gives each circuit's size in blocks (one for each hash call, and those of the signature's arithmetic), the capacity, which is the number of blocks that the proof's parameters have room for, [the hash calls that open one key's handle, the round error](../../../conventions.md#profiles-p1-and-p2) in bits, and the hash calls needed to verify the proof recursively. The calls after "+" hash a wrapped proof's header. The unsigned proof is the first proof of the *early-leaf variant* on the page linked above, which fixes the signers before they sign. `times.out` gives the bytes and times of the same proofs, and the cost of merging them, on one core of a Xeon Platinum 8488C.

## Crates

- `mldsa` is the signature circuit. Its tests compare it with the `fips204` and `ml-dsa` crates, and check its integer bounds. They also find masks under which two witnesses answer the same challenges with the same proof, apart from the first Merkle root and its paths. Its programs prove one signature alone (`one_row`), find parameters with a round error of $2^{-132}$ (`shape`), and time the accumulation of the product lane's claim (`claim_cost`).
- `auth` has the policies that say which keys may spend, and a signer that derives its key from a seed. If a signature has no witness in the circuit, it signs again. Each attempt signs with a hash of fresh randomness and the attempt's number.
- `payment` has the payment relation, and tests it with cheating witnesses. The signature is checked in the same proof (*inline*), in a second proof beside it (*detached*), or in a second proof that verifies the first (*wrapped*). `bench` times proving, verifying and merging, and `capacity` sets up merging over several signature circuits. Usage is in each program's source.

The signature circuit has seven numbered variants.

| Arithmetic | One matrix for all keys | Standard keys |
|-|-|-|
| Adders | 0 | 1, 2 |
| Adders with fused NTT butterflies | 3, 4 | |
| [The product lane](../../../notes/signing/product-lane-signature-proof.md), which adds in the exponent | 5 | 6 |

## Shortcuts

The ledger's validator takes the inline and wrapped forms. The detached form runs only as two circuits, whose statements `detach` builds on the wallet's side. A validator for it must derive the second statement from the first, including the anchor's epoch, or a key could spend before its start date.

The scheme identifier is one 64-bit word, with 40 bits for a hash of the key layout, the signing context and the seed of the shared matrix, which is a fixed text string, or its hash with the feature `hashed-seed`. That separates the variants above, but is too short to resist a search for two layouts with one identifier. Tests use insecure parameters, and both tests and benchmarks insert their notes without minting them.
