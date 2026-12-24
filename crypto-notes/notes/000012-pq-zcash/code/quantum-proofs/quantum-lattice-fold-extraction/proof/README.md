# The wallet proof

This is a prover and verifier for the four-round proof in Sections B.1 and H of [quantum extraction for one lattice fold](../../../../notes/quantum-proofs/quantum-lattice-fold-extraction.md). The headers take any relation of the form below. [The lattice value commitment](../../../commitments/lattice-value-commitment) uses them for its leaf and closes.

Run `sh run.sh`. It needs g++, glibc's vector mathematics library, x86-64 with AVX-512 IFMA and VAES, and the BLAKE3 C sources in `$BLAKE3`, against which the circuit is tested. `verify.py` needs numpy, mpmath and pycryptodome.

| File | Contents |
|-|-|
| `field.h`, `ring.h` | $\mathbb{F}_p$, the field $K=\mathbb{F}_p[t]/(t^4-2)$, and exact ring products by a transform modulo a 50-bit prime |
| `hash.h`, `coding.h` | Keccak, SHA-512 and AES in counter mode; bit packing and a range coder for the response |
| `transcript.h` | Both digest levels, the sponge $h$, the oracle $G$, work bits and the map $\mathsf{ch}$ |
| `relation.h`, `sumcheck.h` | How a relation is described, and the two sumcheck rounds |
| `fold_proof.h` | The prover and the verifier |
| `payment.h` | The payment relation |
| `wallet_proof.cpp`, `measure.h` | The shapes, with sizes and planted faults in `wallet_proof.out` and times in `wallet_proof_times.out` |
| `parts_test.cpp` | Tests of the arithmetic, hashes, coder and filter, in `parts_test.out` |
| `verify.py`, `fault_samples.cpp` | A second verifier, in Python, that shares no code with the first. `verify.out` has its verdicts on honest proofs and on those of provers that deviate |
| `mutants.py` | Removes one check, constraint or hash input at a time. `mutants.out` lists the planted faults that then pass |

## The relation

A witness is a table of entries in $0,\ldots,7$. Each constraint says that a weighted sum of functions of single entries equals a public value. A function of an entry $w$ is a polynomial of degree at most 7 in $u=2w-7$, and the range check is $\prod_j(u-u_j)$, of degree 8.

Column $i$ has $h_1h_2$ ring elements, and element $bh_1+a$ sits at the point $(a,b)$ of $H_1\times H_2$. The $h_1$ elements with one $b$ form strip number $bk+i$. Where bit $t$ of a public 64-bit word for the column is set, coefficient $t$ holds $7-w$ in place of $w$. This keeps runs of equal bits from lining up under a challenge.

The payment has two inputs and two outputs. All hashes are keyed BLAKE3, under the nullifier key or a constant for the role.

- Each input has six calls: its owner, from the nullifier and approval keys; its address; its note commitment, in two blocks; its nullifier; and a salted commitment to its approval key. Each output has a note commitment whose $\rho$ is a nullifier. The last of the 17 calls is a tag on the outputs' randomness.
- One G function fills one ring element. An entry holds the three bits that two successive XORs combine, and additions are equations between words, with carries.
- Each input has a path of depth 30. A node has 37 or 53 residues, and is a uniform matrix times the bits of its children. An entry holds the path bit and one bit of each child. The map is linear, so an empty leaf should be a fixed nonzero string (see Limits).
- Values have 51 bits, and balance against a public fee. That the two nullifiers are new and differ is left to the ledger. The filler is a string of bits with a public image under a ring matrix of rank 2.

## The proof

Keys are AES-256 in counter mode, keyed by SHAKE256 of the role's length, the role and the identifier. In place of the identifier, the tree's key takes the word `payment` and the filler's key the name of the relation. Each residue is read from the top 36 bits of a 64-bit word and is resampled whenever it is $p$ or more. The commitment matrix splits into a witness part and a blinding part. Beneath the blinding part are four rows for the masks $\mu$, together with the rows of $g$, the sumcheck's mask.

The statement is the identifier and the public input. Numbers are packed from the low bit up, a residue in 36 bits and an element of $K$ in four residues. The verifier accepts only one string for each value: a residue is below $p$, padding is zero, and the coder starts and ends in its proper states. The proof has these parts, in order.

1. $m_1$: the commitments $U_1,\ldots,U_k$, rounded to multiples of $2^{D}$ and divided by it, and then the sum of $g$ over $H_1\times H_2$. The rounding error is the column's part under the identity block.
2. $m_2$ and $m_3$: the values of $s_1$ and $s_2$ at $1,2,\ldots$. The value at 0 is the one that makes the sum right.
3. The claims $Y_1,\ldots,Y_k$. Each has four ring elements, which give the column's interpolant at $(\hat\rho_2,\hat\rho_3)$ plus $\mu$ times the vanishing polynomial of $H_2$, for each of the 64 coefficients. It also has 32 residues modulo $X^{32}-r$, which hold eight elements of $K$ and open $g$.
4. Four nonces of 48 bytes, and the digest $d_4$.
5. The response $z-\mu(c)$ on the witness, the response on the blinding entries, and a hint, each under the range coder and padded to a byte.

From $d_4$ the verifier gets $c$. It solves the two linear equations for $Y_0$ and for $U_0$, which is a multiple of $2^{D_0}$ that the hint places near $Az-\sum_ic_iU_i$. The difference is the response's part under the identity block, and counts in the norm. Then $m_4$, which is $U_0$, $Y_0$ and the claims, must have the digest $d_4$.

Block $j$ of $G(y)$ is SHA-512 of $y$ and $j$ in four bytes. The work bits are the first bits of block 0. An element of $K$ takes one later block, with 16 bytes to a residue. The first challenge gives the weights of the range check by lane, by $a$ and by $b$, and then the weights of the constraints by group and by row. Column $i$ tries up to 32 blocks of its own for a challenge that passes the filter. `verify.py` spells out the identifier, the coder's tables, the monomials of $g$ and the order of the constraints.

The prover draws its randomness from SHAKE256 of a 32-byte tape, the statement and the witness. It keeps a try with the probability that makes the response on the witness a rounded normal vector, and $M$ is the mean number of tries.

## Limits

The code is not constant-time, and the programs draw their payments and tapes from fixed seeds. The prover tests its witness only by the batched sum, after its first queries. To be honest in the sense of Lemma 14, a wallet checks beforehand that both paths reach the anchor and that the fee is not negative. The other constraints hold by the way the witness is written. Normal variables and the rejection test are computed in double precision, which is too coarse for a distance of $2^{-128}$, and a 32-byte tape gives computational hiding at best. The blinding columns are sized by the entropy count of [wallet_shape.py](../wallet_shape.py), which is an estimate and not a proof of zero knowledge. For the payment, $T$ is the typical length of $\sum_ic_i(\mathbf{w}_i-\mu^{\circ})$, which the measured lengths match within 3%. That holds for a nearly empty tree too, unless its empty leaves are zero: the length is then 8 to 9% above $T$ on average, and up to 25% in 200 proofs. The range coder's tables, the filter's cosines and $\beta^2$ come from the C library's floating-point functions. The times leave out the expansion of the keys, which is done once and is listed beside them.
