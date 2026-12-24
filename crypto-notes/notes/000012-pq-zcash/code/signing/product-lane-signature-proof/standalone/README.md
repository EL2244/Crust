# The stand-alone proof of a hidden ML-DSA signature

This crate implements the stand-alone proof in Sections E to G of [the page on the product lane](../../../../notes/signing/product-lane-signature-proof.md): a proof that reveals the digest $\mu$, and shows knowledge of a key, a message and a FIPS 204 signature behind it, for keys with a shared matrix. It takes $K$ and BLAKE3 from [blake3-proof](../../../shared/blake3-proof), and plain ML-DSA from [signature-rows](../../../shared/signature-rows). It needs AVX-512 with carry-less multiplication, and is not constant-time.

    sh run.sh

| File in `src` | What it holds |
|-|-|
| `protocol.rs` | Steps 0 to 9, written once. The prover offers each message, the verifier reads it and the simulator draws it |
| `relation.rs`, `instance.rs` | The clauses (layers), (rows) and (ring) as data, and ML-DSA's instance with its witness |
| `setup.rs`, `prover.rs` | The six shapes, the grinding table, $\mathsf{sid}$ and the committed table |
| `sumcheck.rs` | The prover's tables for steps 2, 3, 5 and 6 |
| `code.rs`, `oracle.rs` | Encoding, trees and the pin; tweaks, transcript and nonces |
| `field.rs`, `ring.rs` | Arithmetic in $F$ and $E$ |
| `wallet.rs` | The five rules for the prover's randomness and the salt rule, with KMAC256 as the PRF. `build.rs` computes the build digest |

`sizes.out` has the layout, the mean length of 100 proofs with $\mu$, and the verifier's hash calls. `times.out` has medians over 21 proofs, in three runs on one core of a Xeon 8488C.

The tests are listed in `tests.out`. They check the relation against the `fips204` crate in both directions, and check the shapes against [the computed parameters](../parameters.out). They feed the verifier invalid witnesses, false messages, wrong triples and altered proofs. They also pit it against a prover that gets through each sumcheck by lying about the next value, and one that makes the zero claims cancel. Keys and seeds in the tests and benchmarks are fixed. To test privacy, they run the simulator. Following the proof of Theorem 4, they then find the random values under which a second signature produces the same view. They also run the two attacks of Section G, in which new challenges on old pads let an observer test a candidate key. `mutants.py` inserts 52 bugs into the source, and for each one `mutants.out` lists the tests that catch it.

`wallet.rs` also computes the handle and the salted message, which the wallet proof checks in the digest form. The fields of `Faults` serve the tests, and `prove` leaves them empty.
