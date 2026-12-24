# 6. Short proofs

In [Tachyon](01-tachyon.md), the proofs of many payments are merged, and one *final proof* goes on chain for them all. It takes [17.7 kB](code/shared/tachyon-sizes/), and the proof that a wallet sends takes 6.2 kB. They owe these sizes to an inner-product argument. Because curve commitments add, a prover can halve a committed vector again and again, sending only a couple of 32-byte points each time.

How close can hashes come? Our [recursive design](notes/systems/recursive-design.md) is a ledger whose hash-based proofs anyone can merge. It has two main variants, and in the one with the simpler analysis the final proof takes 107 kB. A published theorem and a slower prover bring that to 66 kB. Three ideas then take it to 60 kB, to 29 and to 15. The first also makes the prover faster, while the other two are paid for in time and in assumptions.

## A proof made of spot checks

Suppose that Alice holds two numbers. She reads them as the coefficients of a line, evaluates it at 100 points, and commits to the values with a Merkle tree. Later she tells Bob what the line was, and he has her open one value at random. Two different lines meet at most once, so this *spot check* catches a lie at least 99 times in 100.

Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), makes a proof system of this. The prover splits its witness into polynomials with $k$ coefficients each, and evaluates them at $n$ points. The values form a table. Each row is a *Reed–Solomon codeword* of *rate* $k/n$, and each column is a leaf of the Merkle tree.

A short exchange then reduces the statement to a claim about one random combination of the rows. The prover sends that combined polynomial, and the verifier spot-checks it against a few columns. If it is too long to send, the prover commits to it as a new, smaller table and repeats, as in [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito. Each table is a *level*.

Our statements consist largely of hashing, so most of our tables are over *binary fields*, where addition is XOR. The XORs and rotations of BLAKE3 or Keccak are then linear, and only carries and ANDs need products. A prime field suits a hash designed for it, such as Poseidon2, and we also [describe the recursion in that form](notes/systems/recursive-design-exchanged-parts.md#the-recursion-over-a-prime-field).

Each spot check costs a column and a Merkle path, and together these fill [nearly nine tenths](notes/short-proofs/proof-codecs-split-merge.md) of our 107 kB. To shorten the proof, we need fewer checks.

## What a check is worth

Bob's odds were so good because Alice really had committed to a line. She could instead follow one line at 50 points and another at the other 50. Either claim would then pass half the time. So a soundness proof has to deal with tables whose rows only partly match codewords.

It does so by choosing a *threshold* $a$. If the prover's polynomial matches at least $a$ columns, a coding theorem says that the rows almost surely match codewords there too, and we can read a witness from those. If it matches fewer, each check passes with probability below $a/n$, and so is worth $\log_2(n/a)$ bits of soundness. The challenges come from a hash, so a cheater can keep retrying, and we ask for 132 bits to leave a margin against $2^{128}$ tries. A small proof of work supplies about 20 of them, and the checks supply the rest.

So there are two ways to need fewer checks. We can lower the rate, but then the prover has more columns to compute and hash. Or we can lower the threshold, but then the theorem is harder to prove. We [built the same recursion on three such theorems](notes/short-proofs/self-verifying-proof-coding.md), choosing rates to suit each.

| Theorem | Threshold, roughly | Bits per check at rate 1/64 | Our final proof |
|-|-|--:|--:|
| Unique decoding | $(n+k)/2$ | 1 | 212 kB |
| Cube-root bound | $\sqrt[3]{kn^2}$ | 2 | 107 kB |
| Johnson bound | $\sqrt{kn}$ | 3 | 66 kB |

Above the first threshold, only one codeword can match a row. Below it there may be a *list* of them, like Alice's two lines, but the list stays short down to the Johnson bound. [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) showed that random combinations can be trusted that far, and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), among others, prove the stronger form that we need. Our simpler variant stops in between, because the cube-root bound has a proof of a few lines. (Coding theorists count the columns that may differ, and call $1-a/n$ the *decoding radius*.)

The limit, called *capacity*, is a threshold of $k$, since a polynomial can be made to match any $k$ values. A check would then be worth six bits, twice as much as at the Johnson bound. [Diamond and Gruen](https://eprint.iacr.org/2025/2010) and [Crites and Stewart](https://eprint.iacr.org/2025/2046) refuted conjectures that the usual test, which combines the committed codewords with random numbers, works right up to that limit. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) prove that it does work beyond the Johnson bound, in fields of large characteristic. Over binary fields, [Dao, Kominers, Thaler and Zheng](https://eccc.weizmann.ac.il/report/2026/237/) show that it can fail just beyond that bound, at rates such as 1/4. To go beyond it there, we change the test.

## Multiply by polynomials: 60 kB

The usual test multiplies each row by a random number, from a field of $Q$ elements. Fix $k+1$ columns on which some row is not a codeword. For the cheater to pass on all of them, the multipliers must satisfy a linear equation, which happens with probability $1/Q$. We would like to add this up over every such set of columns, but there are far too many sets. [Baum et al.](https://eprint.iacr.org/2023/996) and [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) make the sum small by asking for many combinations. Each brings one more equation, and costs a whole polynomial.

There is a cheaper way to get equations: multiply the rows by random *polynomials*.

Take the smallest case, a single row $U$ with $k=1$, so that an honest row is constant. The verifier picks a random line $z$, and the prover must send the product $zU$, which should be a line too. Now look at four points. The prover's line can match $zU$ at any two of them. To match the other two, it needs the coefficients of $z$ to satisfy two equations.

If the equations are independent, that has probability $1/Q^2$. If they are not, then some nonzero line $D$ satisfies both. So $DU$ equals a line $P$ at all four points, and the row is the fraction $P/D$ at those where $D$ is not zero. Either the row is such a fraction, or one message catches it twice over.

In general, each added degree of the multipliers brings another equation, and costs just one more coefficient. In return we learn only that the rows are fractions with a small common denominator. That turns out to be enough. Two fractions of low degree, like two lines, meet at few points, so spot checks still work and the rest of the proof can be adapted to them.

We call this the [polynomial-multiplier test](notes/short-proofs/reed-solomon-polynomial-multipliers.md). Ligero already uses such multipliers to check linear constraints, and [Frigo and shelat](https://eprint.iacr.org/2026/2481)'s Polygero makes a proximity test of them, also proved by counting. Our analysis uses fractions and takes the error far below $1/Q$.

The test pays at low rates over large fields. In an example sized for 128 bits, with $k=414$ and about 230,000 columns, the threshold falls from the Johnson bound's 9,800 to about 730. A check is worth 8.3 bits instead of 4.6, so 13 checks do the work of 24.

We use the test at the last level, where the combined polynomial is short enough to send. This gives the design's *81 kB variant*, named for the size of the proofs that it merges, whose final proof takes 60 kB. That is a larger gain than it looks, because the 66 kB proof leans on a low rate and takes about three times as long to make.

So low a threshold needs its own theorem. The published bound for unique decoding applies to this test, but at one bit per check it guarantees the recursion's proofs [only 31 to 43 bits](notes/short-proofs/folded-tower-openings.md). The full 132 rest on our theorem, which uses no conjecture and is [proved in Lean](lean/short-proofs/reed-solomon-polynomial-multipliers/).

## Make the prover choose early: 29 kB

The earlier levels of that proof still stop at the Johnson bound. Far below it, the list of codewords that a table might stand for can be exponentially long. A cheater that could choose among them late would get a try with each.

So we make it choose at once. As soon as Alice has committed to her mixture of two lines, Bob asks for her line's value at a random point outside the original 100. The two lines almost surely differ there, so her answer *pins* her to one. This is the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336).

Bob could also ask at several points, as [Bloemen and Garreta](https://eprint.iacr.org/2026/2930) do. [Frolov, Thaler, Yogev and Zheng](https://eprint.iacr.org/2026/3053) show that enough samples handle very long lists, beyond the Johnson bound. [Note 000001](../000001-threshold-ml-dsa/ideas/aggregate/outer-proof.md#fold-error-at-the-johnson-bound) uses five, in a proof that aggregates signatures.

To tell exponentially many candidates apart with a single point, Bob must draw it from a huge field. In our example with $k=414$, the answer is a single number of 1.4 kB, which we can afford. But the usual way to check such an answer takes a whole polynomial over that field, a *quotient*, which would fill 585 kB. A polynomial over the huge field is just a few hundred polynomials over the table's own field. We show that one random combination of these is enough, and that takes 1.7 kB. This [projected-quotient test](notes/short-proofs/projected-quotient-testing.md) also yields fractions and is likewise [proved in Lean](lean/short-proofs/projected-quotient-testing/), both in this form and in one that replaces the single point with many points of a 128-bit field.

A final proof is made only once per block, so we can afford it a very long code. [Ours](notes/short-proofs/commit-first-block-proof.md) uses the second form. It spreads rows of about 7,000 coefficients over 15 million columns, and opens just eleven of them. With a small second level, the whole proof comes to 29 kB.

## Prove the checks instead of sending them: 15 kB

Even eleven columns are long. But all that the verifier does with them is to hash them and test some linear equations, and that is a small job to hand to another proof. So the prover keeps its columns, and [proves in a second *layer*](notes/short-proofs/recursive-backend-block-proof.md) that they would pass, much as [the Linea prover](https://eprint.iacr.org/2022/1633) does. In one of our proofs the first layer covers about 22,000 BLAKE3 calls. Its own trees use Keccak, a larger hash, and the second layer has only about 590 of those calls to prove.

The catch is that we analyze each layer with its hash as a random oracle, while the next layer runs that hash's code. No theorem joins the two, so at every layer we assume afresh that the real hash does as well as the ideal one.

We [carry out that analysis](notes/short-proofs/recursive-backend-block-proof.md) for the [tower design](notes/systems/tower-specification.md), a ledger with a fixed stack of proofs. The same page joins the layers to the recursive design, but there it needs further assumptions and gives no figure in bits. For that design, [two layers give 17 kB](notes/short-proofs/short-hash-proofs.md), and three give 15.

A cheaper hash in one layer leaves the next less to prove. With twelve rounds of Keccak in place of 24, as in [Bertoni et al.](https://eprint.iacr.org/2023/342)'s TurboSHAKE, three layers for the recursive design [reach 11.6 kB](code/short-proofs/recursive-backend-block-proof/lengths/). [Settling for 128 bits](notes/short-proofs/short-hash-proofs.md) and about half an hour of proving on one core brings that to 10.0 kB.

## The steps side by side

These are times on one server core, for [the recursion's own proofs](code/systems/build-timings/), [the 29 kB proof](code/short-proofs/commit-first-block-proof/block/) and [the layers](code/short-proofs/recursive-backend-block-proof/recursive-design/). The first three rows and the last two come from different processors.

| Final proof | Size | To make | To verify |
|-|--:|--:|--:|
| Cube-root bound | 107 kB | 1.1 s | 10 ms |
| Johnson bound | 66 kB | 1.7 s | 9 ms |
| Polynomial multipliers | 60 kB | 0.6 s | 9 ms |
| Projected quotients | 29 kB | 3.0 s | 13 ms |
| Three layers | 15 kB | 7.7 s | 51 ms |

Each of these proofs vouches for a whole tree of earlier merges, and we [assume that this recursion is sound](07-recursion.md). The first three use the recursion's own proof system. The last two put a different one on top, and [our argument for joining them](notes/short-proofs/seal-completeness.md) needs further heuristics. Throughout, our theorems cover classical attackers.

## What lattices offer

Lattice commitments add, and published lattice proofs come out near our 60 kB, for other statements. [Beullens and Seiler](https://eprint.iacr.org/2022/1341)'s LaBRADOR proves a million constraints in 58 kB, and [Dao et al.](https://eprint.iacr.org/2026/1983)'s Akita opens a committed polynomial in 61–70 kB.

For a whole block, we get under 7 kB only by giving up a proof that everyone can check. With lattice encryption, a server can [convince one validator interactively](notes/short-proofs/designated-verifier-argument.md) by sending 6.1 kB, at 64 bits of statistical soundness. But the validator must send 53 kB back, on top of 6.4 MB of keys.

## How short can it get?

Our layered proofs reach the length of Tachyon's final proof, at a cost in time and assumptions. They do not reach the 6.2 kB of its wallet's proof, but no lower bound that we know rules that out.

[Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) bound the length of a broad class of hash-based proofs, asymptotically and under a complexity assumption. [Our bounds for opening a commitment](notes/signing/opening-signature-floors.md) are concrete, but reach only about 150 bytes in the cases that we compute. For one class of Merkle openings, at its own parameters, [note 000001](../000001-threshold-ml-dsa/proofs/merkle-openings.md) finds a floor of 20.9 kB.

For two narrow classes of layered proofs, made with limited work, we [prove a bound](notes/short-proofs/short-hash-proofs.md) that comes to 6.5 to 7.5 kB. Our own layers lie outside both classes, and a cheaper hash lowers the bound. Whether a hash-based proof of a block can reach 6.2 kB is open.

How much the length matters depends on how many payments share the proof. In a block of ten, going from 107 kB to 29 saves nearly 8 kB per payment. In a busy block of 500, even the 107 kB proof costs each payment only about 215 bytes.

---

[Contents](README.md#contents) · Next: [Merging proofs](07-recursion.md)
