# Masks in the circuit: code

These programs go with [Hiding a plain hash-based proof with masks in the circuit](../../../notes/zero-knowledge/circuit-masks-hiding.md), whose notation they use.

## Scripts

One script evaluates the page's bounds. The other three test its linear algebra on small models of the protocols, at fixed challenges. Run each as `python3 NAME.py`; its output is stored in `NAME.out`. The univariate and multilinear models need NumPy.

- `bounds.py` computes the terms of the hiding and binding bounds, the sizes of salts and masks, the draws and the term of the tree generator, and the probability that challenges fail the public test. Its example table has 300 columns, a round figure.
- `univariate_coupling.py` tests Theorem 5 over the field of 769 elements and its quadratic extension. It takes two witnesses, solves for the second one's masks in the four stages of the proof, and compares the whole views. They agree at the sizes that the theorem asks for. The solving fails in three controls: with one row fewer in $A$, with one fewer in $B$, and without the point $`z^{*}`$.
- `multilinear_ranks.py` tests the rank conditions (R1) and (R2) of Section 4 for the layout of Appendix S2, with $D=2$ and $K=3$. A "data leak" of 0 means that (R1) holds, and a full "mask rank" that (R2) does. Both hold for two choices of free rows, and (R1) fails when only odd rows are free. The last three lines each drop one of that appendix's mask columns. Dropping the tall mask $`I'_2`$ (`Ip2`) breaks (R2). Dropping the unread column $O_1$ or the short mask $I_2$ has no effect in this model.
- `sumcheck_masks.py` tests both parts of Lemma 8 by computing ranks over the field of 101 elements, on random challenges. "Bad" counts the draws that contradict the lemma. "Excluded" counts those that fail the inequalities of part (a), which the script often arranges on purpose.

## `prototype/`

Provers and verifiers in Rust for Protocol U (one table, rate 1/16) and for Protocol M over the prime field, plain and masked, on one thread. `bash run.sh` builds them and writes the six `.out` files in about fifteen minutes, and `bash run.sh NAME` runs one test. The tests fix the three strings of the seed and all other randomness, so their proofs hide nothing. The only dependency is the `blake3` crate. AVX-512 is used where the processor has it.

| File | Contents |
|-|-|
| `field.rs`, `ntt.rs`, `expr.rs` | The field and its extension of degree 5, transforms, and constraints as straight-line programs |
| `hash.rs` | Poseidon2 of width 24 (the permutation of [the CAPSS-style signer](../../systems/recursive-design-exchanged-parts/poseidon-signer/)), trees with plain or coset leaves, the transcript, and the seed map of Appendix S7 |
| `circuit.rs` | The test circuit of Section 10 |
| `uni.rs`; `multi.rs`, `whir.rs` | The two protocols, which do not know which columns are masks |
| `umask.rs`, `mmask.rs` | The masks, the key-generation checks, the test of the challenges for M, the retry loops and the couplings |

- `u-cost` and `m-cost` give the randomness drawn, the median size and the least times over nine witnesses. A field element takes four bytes, and paths share their common nodes. Times leave out computing the witness, and grinding is listed apart. A masked time includes the seed, the test of the challenges and the prover's check of its own proof.
- `u-couple` and `m-couple` prove with one witness, solve for the masks that should give a second witness the same view at the same challenges, and compare the two proofs. `m-couple` names the masks as [the page on the two layouts](../../../notes/zero-knowledge/multilinear-mask-layouts.md) does: $R_e$, $R'$ and $U_e$ are $`I'_e`$, $J'$ and $I_e$ of Appendix S2.
- `u-keys` and `m-keys` run the key-generation check on faulty circuits, change single elements of an honest proof, and try to prove false statements. At $2^{12}$ rows they also change one message at a time, make the rest of the proof on the changed transcript, and name the check that refuses it.
- `python3 params.py` computes the error of each round, and shows that the grinding in the source brings it to $2^{-128}$ or less. Its output is `params.out`.

In FRI, a leaf holds the parts $P_l(y)$ of $P(X)=\sum_lX^lP_l(X^{16})$, which determine $P$ at the 16 roots of $y$. In M, $\zeta$ is the point at which GKR ends, and a second run of WHIR opens the public columns.
