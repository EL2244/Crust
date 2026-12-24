# The signature lane

These programs check signature rows inside the batch proof of [the tower](../../../shared/wallet-proof/batch/), as in Appendix E of [signing and proving in either order](../../../../notes/keys/either-order-signing.md).

| File | What it holds |
| --- | --- |
| `text.h`, `text_one.h`, `text_many.h` | The lane's verifier, round by round, in the clear and in its form under a top. Steps 1 and 2 differ between the schemes |
| `native.h`, `constraints.h` | Run that text on values, to prove or to check, or turn it into constraints of the block proof |
| `ring.h`, `ring_many.h` | The prover's steps 1 and 2 |
| `trees.h`, `products.h`, `passes.h`, `planes.h` | The prover's steps 3 and 4 |
| `layout.h`, `layout_many.h`, `lane_file.h` | The lane words of a row, and the lane's section of the circuit file |
| `alone.cpp`, `prove.cc` | Test the lane alone, with its last claim checked directly on the words, and prove a batch with the lane |
| `files.py`, `Check.lean` | Make the circuit file, and run `okM` on it |
| `bounds.py` | Counts the rounds and adds up their errors |

`build.sh` builds both schemes. `run.sh` writes `lane.out`, or `times.out` with the argument `time`, and `check.sh` writes `check.out`. They take the tower's files from [its proofs folder](../../../systems/tower-specification/proofs/). In these runs the two halves of a slot come from different payments, which changes no size or time.

## The form under a top

The page sketches this form, and the text completes it as follows. In formulas $[a]$ means $g^a$, and a number in brackets after a round or a challenge is its degree, as on the page. An *instance* claims $P=\mathsf{a}^b$ for a value $\mathsf{a}$, a word $b$ and a value $P$. The bitwise complement of a 127-bit word is its negative modulo $M$, so $[(1-r)a]=[a][-ra]$ takes one instance. Every sent value is the output of an instance, or a factor of a product that is checked against a nonzero value, so no separate test for zero is needed.

1. Step 1 draws $\omega_i=\omega'_a\omega''_b$. The 76 coefficients of $V'$ are sent as words, offset by $2^{103}$ and checked to lie below $2^{104}$. A challenge's byte polynomial at $x$ is an instance with one base for each bit.
2. After the rounds on $i$, every term is a product $\eta(m+d)\,\mathsf{x}[m]\,\mathsf{y}[d]$, where a linear term has $\mathsf{y}=1$. Eight rounds [2] fold $m$ to $r'$, and eight fold $d$ to $r''$. The kernel $\sum\mathrm{eq}(r',m)\mathrm{eq}(r'',d)\eta(m+d)$ follows from the carries of $m+d$. The prover sends the columns of $A$, folded at $\rho$ and $r''$. Powers of a challenge merge them into the rounds on $\nu$, where each slot contributes the polynomial of $A$ in its constant words.
3. The weights of the slots split as $y_j=y'_ay''_b$, with $b<32$. Step 3 runs first on $\prod_a G'^{\,y'_a}_a$. Product layers then descend $G'_a=\prod_bG_{ab}^{y''_b}$, over $b$ and then over the bits of $y''_b$.
4. Over the bits of a word, a node is $\mathsf{A}\cdot\mathsf{B}^{2^{s}}$ with $s=64,32,\ldots,1$. Sum rounds [3] end in claims on $\mathsf{A}$ at $r$ and on $\mathsf{B}$ at $r^{2^{-s}}$, which one challenge [1] merges.
5. A bit's weight is $2^q b_p\,\mathrm{eq}(r,i)$ for the word $b_p$ of its polynomial and $r=r'$ or $r''$. The prover sends 23 values, one for each $q$. After the draw of $\theta$, one draw [38] merges them with all instances, at most $2^{15}$, and seven layers as in 4 and 22 sum rounds [2] reduce them to sent words.

In the many-message scheme, $z_0$ takes the side of $m$ and $t_1$ that of $d$. A challenge [1] adds the norm equation before the rounds on $m$, and four more rounds [2] fold the 16 polynomials of $z_1$ and $\rho$, so that one value serves the ring equations and the norm. The linear forms are products of $z_0$ with the table that slot $a \bmod 128$ holds, under a kernel that shifts by multiples of 64. The prover sends three folded values, for $A$, $b_0$ and that table, merged by a challenge [3], and the six values after the rounds on $\nu$ are merged by one of degree 5.

On loading, the matrix is tested for errors below $7\cdot2^{48}$ for all bits. With at most $2^{13}$ rows, the coefficients in step 1 then stay below $15\cdot2^{123}<M$, and those of the weighted norm equations below $2^{96}$.

## The odd half of a slot

| File | What it holds |
|-|-|
| `slot.h`, `slot_build.h`, `slot_program.cpp` | The odd half of a batch slot: the link's verifier, then for two rows the calls for μ, for the challenge digest and for SampleInBall's block, the ties of (J2), the ball constraints and the committed words. It also writes the lane section, `<program>.lane` |
| `slot_rows.h`, `slot_records.cpp`, `slot_sample.cpp` | Records of slots from links and rows, and sample groups |
| `slot_test.cpp`, `slot.sh` | Each tie and each bit of the ball constraints made false alone, with and without its constraint, on values and in batches; SampleInBall on chosen blocks. The output is `slot.out` |

The ball constraints take one 128-bit hint for each byte of the block. Twenty products of bits are read off one product in the field, at places with no three terms in arithmetic progression, and the hint spells the counter and the carries. `diagonal` and `gates_iff` in [PackedGates.lean](../../../../lean/keys/either-order-signing/SigningProofs/PackedGates.lean) prove that these are the byte rows of `ball_rows`. The selection of positions and the sixty steps are tested against SampleInBall.

In the many-message form the listed item is a Keccak hash of the link's item, the message and the *cover*, which is a Keccak hash of the token. A validator reads the cover from the group.
