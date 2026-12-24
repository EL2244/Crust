# Ring proofs

This crate proves the two ring relations of shifted ML-DSA keys inside [the recursive proof](../recursive-proof): the link $L$ between an account's key and a shifted key, and the check $R$ of a signed row. The pages are [either order under recursion](../../../notes/keys/either-order-under-recursion.md) and [deferred authorization](../../../notes/keys/deferred-authorization-debts.md), and the keys, rows and witnesses come from [the signers](../shifted-keys). A ring proof verifies no other proof and hides nothing. It is a child of a recursive step, and Check refuses it on its own.

`sh run.sh` runs the tests and writes three files. `shapes.out` has the bits of every round of the six shapes (`shapes.py`, which can also search for shapes), `sizes.out` the sizes of regions, proofs and frames, and `times.out` times on one core. The code is fastest with AVX-512 and GFNI, and does not run in constant time.

| File | What it holds |
|-|-|
| `exponent.rs` | Programs of product equations: digits, lookups, links, bases, the transform, and a solver |
| `bits.rs` | Keccak-f and SampleInBall as bit constraints |
| `regions.rs` | The regions for one link and for one row |
| `leaves.rs`, `twice.rs`, `shapes.rs` | The circuits around the regions, their outputs for twice-shifted keys, and their shapes |
| `demo.rs`, `cheat.rs` | A small recursive system for tests and timings, and a prover that lies in a hint |

The protocol is that of Appendix G of [the standard-parts design](../../../notes/systems/standard-parts-design.md), for shapes that do not hide. Its code is in [the recursive proof's prover](../recursive-proof/prover/src/): `region.rs`, `lane.rs` and `product.rs` for the two lanes, `rings.rs` for the tables, and `node.rs` for the fold.

## The regions

**Link.** $2^{13}t_1+e=2^{11}h+Ar$ in $R_q^8$. The bits of $r$ have the weights $2^0,\ldots,2^{11},-2^{12}$, those of $e$ the weights $2^0,\ldots,2^{11},1024,-5120$, and $h$ and $t_1$ have 12 and 10 binary weights. An adder forms $t_1+1023-\lfloor h/4\rfloor$, so that the left side has ten digits. The circuit hashes the words of $h$ and $t_1$ that the region reads.

**Row.** $Az-2^{13}ct_1=2\gamma_2w_1+u$, with $|z|\le Z$, $-U<u\le U$ and $w_1<16$ by weights as in Lemma 10 of [the product lane](../../../notes/signing/product-lane-signature-proof.md). Eleven Keccak calls give $\mu$, the seed of $c$ and one block of SampleInBall. The identifier of the parameter set is a constant of the region.

The equations follow Sections C and D of that page, with three changes. The key is transformed inside the lane. Its transform gives the bases, and that of $c$ gives the strings of 23 bits, by one more equation with a quotient. The digits of the right side join the equations for the matrix. The builder follows the range of every exponent over all values of the bits, and asserts the bounds of Lemma 8.

## Copies and tables

A proof holds $2^k$ copies of a region: block $u$ of copy $n$ is block $2^ku+n$ of the witness, and likewise for groups of product equations. So the region starts at block $2^k$, and its matrices are those of one copy times the identity on $k$ bits. The verifier multiplies the hints $v_3$ and $v_4$ by the factor for those bits, and leaves claims on the table of one copy. One table therefore serves one or two links, and another serves 1 to 32 rows. They are laid out as $M_2$ in Section F.3 of the standard-parts design, and the registry key hashes both. An accumulator has one more value for each. The fold runs one sumcheck, or two if it is split, and Check evaluates all tables.

## Tests

- Each range is met at both ends and refused one step outside, where the ring equation still holds. Each term of the equations, each input of $\mu$ and a sample of all words is changed and refused. The sampler is compared with a plain one on streams that run out.
- The evaluators of both tables are compared with sums over their entries, and the fold's prover with its verifier.
- Proofs of false links and rows are forced. The verifier refuses them. With a lie in one hint they pass a step, Check refuses the result, and accepts it once the ring tables are left out. A lie about an ordinary proof moves to a ring table in the same way, unless the fold is split.
