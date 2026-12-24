# The witness and constraint circuits

`tf_circuit::owf` and `tf_circuit::quicksilver` compute ExtendWitness and the constraint polynomials of OWFProve (FAEST v3, Figs. 7.13 to 7.19) within the arithmetic black box (`tf_mpc::Abb`). Next to the tree their cost is minor: computing the witness takes no extra rounds, and the constraints take three layers of products. The circuits are exact and deterministic and bring in no assumption or error term. Their one departure from the specification is the order of operations.

## Witness

Once per batch the witness is recomputed from the key, using 160 S-boxes for FAEST-EM and 200 for FAEST. Appending these S-boxes to the first ten S-box layers of the tree means they add no rounds. If those layers are [masked](fewer-rounds.md), the values these S-boxes reveal are uniformly masked, as are those of the other S-boxes of the layer. Beyond these values, the circuits reveal nothing.

## Constraints

The commitment to a witness bit `w` is the polynomial `v + w X`. There are 640 (FAEST-EM) or 960 (FAEST) constraints saying that the witness consists of bits, and each equals `v^2 + v X` up to a power of `X`. The polynomial is F2-linear in `v`; evaluating it involves no communication.

In each of the 80 encryption constraints, conjugates of two committed bytes are multiplied. A degree-`d` product is obtained by interpolation from its leading coefficient together with `d` values. The leading coefficients are elements of GF(256); a reverse multiplication-friendly embedding (Cascudo, Cramer, Xing and Yuan, CRYPTO 2018) computes eight of their products with a single product in GF(2^128).

| Round | Polynomial products per constraint | Values | Leading coefficients |
| --- | --- | --- | --- |
| 1 | 7 of degree 2 | 14 | 7 |
| 2 | 3 of degree 4, 5 of degree 3 | 27 | 8 |
| 3 | 3 of degree 7 | 21 | 3 |

Round 1 also covers the key-space constraint and FAEST's 80 key-schedule constraints, all of degree 2.

The `rep3` and `shamir` backends perform GF(2^128) multiplications directly. Any other backend goes through `tf_mpc::gadgets::gf128`: it turns each such product into 86 products in GF(16), evaluating at 17 rational and 23 quadratic places.

| Per presignature | GF(2^128) products | GF(16) products | Rounds |
| --- | --- | --- | --- |
| FAEST-EM-128 | 5,143 | 442,298 | 3 |
| FAEST-128 | 5,313 | 456,918 | 3 |

## Tests

The test file `crates/tf-circuit/tests/constraints.rs` checks the output, the witness and each coefficient against those of the single signer and against two stored digests; `tools/constraint_digests.py` regenerates these digests from `tools/faest.py`. The same file verifies the product counts given above. The GF(2^128) circuit is bilinear; its test covers every pair of basis elements.
