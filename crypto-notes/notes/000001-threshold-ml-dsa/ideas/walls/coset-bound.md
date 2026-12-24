# Reductions for the game of two coset samples

The adaptive game of two coset samples is the game behind the one-round ML-DSA signer with two nonces of [one round with two nonces](../test-hidden/two-nonces.md). This page shows that one natural class of reductions cannot prove it, and that at the widths that FIPS 204 allows the published algebraic one-more theorem does not help. The central observation concerns a reduction that can answer one query of the game under two different challenges. Subtracting its two answers wins the game outright, without any help from the adversary that the reduction hopes to exploit.

## Motivation

The signer of [one round with two nonces](../test-hidden/two-nonces.md) is a sketch in which ML-DSA signs in one online round with FROST's two nonces. The signer's second nonce must be *smooth*, so wide that many short vectors share its commitment. Its proof forks, and forking can mean having to answer for one pair of nonces twice. The proof assumes a game defined in this note, *two coset samples*. [Frazil on two nonces](../test-hidden/one-round-on-seeds.md#two-nonces), another sketch, is built on the same game.

## The game

Set $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$, ML-DSA's public matrix with an identity appended. The public key $`\mathbf{t}`$ is the product of $`\bar{\mathbf{A}}`$ and the short key $`\mathbf{s}`$. Three objects make up the game, and each models a part of the signer.

- A **token**, the counterpart of one signer's pair of nonce commitments, is a pair of uniform targets $`\mathbf{w}^{(0)}`$ and $`\mathbf{w}^{(1)}`$.
- A **factor** $`d`$ is a hashed value that weights the second nonce, the role it has in FROST. The factor folds the token into one target, $`\mathbf{w}^{(0)} + d\mathbf{w}^{(1)}`$.
- A **challenge** $`c`$ is ML-DSA's challenge, a polynomial whose coefficients are each $`-1`$, $`0`$ or $`1`$.

A query by the adversary names a token, a factor and a challenge. The reply is a fresh Gaussian preimage $`\bar{\mathbf{e}}`$ of $`\mathbf{w}^{(0)} + d\mathbf{w}^{(1)} + c\mathbf{t}`$, a short vector for which $`\bar{\mathbf{A}}\bar{\mathbf{e}}`$ equals that target. A token may be queried twice, under two different factors, with challenges of the adversary's choice. To win, the adversary outputs a short preimage of $`(c - c')\mathbf{t}`$, where $`c`$ and $`c'`$ may be any two different challenges.

In the *selective* form, the adversary declares its queries before it is shown the targets. In rough terms, this form reduces to the MLWE instance on which ML-DSA-65 is built, and to MSIS at the bounds that a forking proof gives. That places it on rung 3 of [the ordering of assumptions](../ground/assumptions.md), the rung for a standard problem taken at other sizes. The simulator first draws both answers of a token and then solves two linear equations for the two targets, so it never touches the key. The answers are wide enough to make their images under $`\bar{\mathbf{A}}`$ nearly uniform, and the targets likewise. After an MLWE step has made $`\mathbf{t}`$ uniform, a win solves MSIS with $`\mathbf{t}`$ appended as a column. When the two factors differ by a non-unit modulo $`q`$, the two folded targets are equal at the roots where that difference is zero. At those roots the first answer and the two challenges fix the image of the second answer, and the second answer has to be drawn subject to these equations. All of this is a sketch. We have no reduction for the *adaptive* form, and the remainder of this page shows why one natural class of reductions cannot deliver one.

## The class of reductions

A reduction in the class has the four properties listed here, and later text refers to each property by its name.

1. **Classical and black-box.** It treats the adversary purely as an oracle.
2. **Adaptive game.** It covers the adaptive form of the game, which means it has to answer the game's oracle queries itself.
3. **Standard target.** Its target problem is MLWE, MSIS or SelfTargetMSIS, and it takes $`\mathbf{A}`$ from that problem's instance. The vector $`\mathbf{t}`$ comes either from the instance or from a key $`\mathbf{s}`$ that the reduction samples itself.
4. **Answers twice.** Starting from a single state, it can answer the same token and factor under two different challenges.

Any such reduction solves its own problem unaided, or MSIS with one more column, or MLWE. The result limits what proofs can show and attacks no signer. The argument is given only as a sketch.

## A meta-reduction for simulators that answer twice

Consider a simulator with the property **answers twice**. After rewinding it, one can ask for the same token and factor under $`c`$ in one branch and under $`c'`$ in the other. Since each branch asks only once, both queries are legal. The answers $`\bar{\mathbf{e}}`$ and $`\bar{\mathbf{e}}'`$ have the term $`\mathbf{w}^{(0)} + d\mathbf{w}^{(1)}`$ in common, and it cancels when one is subtracted from the other:

```math
\bar{\mathbf{A}}(\bar{\mathbf{e}} - \bar{\mathbf{e}}') = (c - c')\mathbf{t} .
```

Their difference is a short preimage of $`(c - c')\mathbf{t}`$, and computing it requires no adversary at all ([proof](../../proofs/lower-bounds/coset-samples.md#3-lemma-1-two-answers-from-one-state)). At the widths the game uses, such a preimage counts as a win of the game ([computed](../../code/calc/bounds/coset-samples.py)).

When the reduction takes $`\mathbf{t}`$ from its instance, it has to work for every adversary. One of these adversaries queries under a fresh challenge, halts if the answer is not a short preimage of the correct target, and otherwise searches for a win by brute force. Whether this adversary helps depends on how often the reduction answers correctly.

- If correct answers are rare, this adversary rarely helps the reduction.
- If correct answers are frequent, the reduction can be rewound as described above. Placing $`\bar{\mathbf{e}} - \bar{\mathbf{e}}'`$ on top of $`-(c - c')`$ yields a short vector in the kernel of $`[\mathbf{A} \mid \mathbf{I} \mid \mathbf{t}]`$, which is an MSIS solution for $`\mathbf{A}`$ with $`\mathbf{t}`$ appended as one extra column.

In both cases the reduction ends up solving its own problem unaided, MSIS with one more column, or MLWE ([sketch](../../proofs/lower-bounds/coset-samples.md#3-lemma-1-two-answers-from-one-state)).

When the reduction instead samples the key $`\mathbf{s}`$ itself, the preimage may be of no use to it, since it can be nothing more than $`(c - c')\mathbf{s}`$. The adversary can exploit the same fact. Challenges that differ only in the sign of their constant coefficient differ by 2, which makes $`2\mathbf{s}`$ a winning output. Because in FIPS 204 each $`\mathbf{t}`$ has a unique key, an adversary that outputs $`2\mathbf{s}`$ tells the reduction nothing new, and the reduction once more works unaided ([sketch](../../proofs/lower-bounds/coset-samples.md#3-lemma-1-two-answers-from-one-state)).

An argument of this kind, which runs a reduction against itself, is known as a [meta-reduction](walls.md#classes-and-types-of-bound). The one here is the standard argument against reductions for one-more problems ([Pass, 2011](../../references.md#pass11); [Zhang, Zhang, Chen, Guo and Zhang, 2014](../../references.md#zzcgz14); [Drijvers et al., 2019](https://eprint.iacr.org/2018/417), section 3.1). A related separation that does not rewind the reduction is due to [Bresson, Monnerat and Vergnaud, 2008](../../references.md#bmv08). The same step appears in the lower bound on [two votes](../../proofs/lower-bounds/two-votes.md).

## Simulation with planted secrets

A reduction might also answer the oracle by embedding secrets $`\mathbf{r}_0`$ and $`\mathbf{r}_1`$ behind a token's two targets and returning exact combinations such as $`\mathbf{r}_0 + d\mathbf{r}_1 + c\mathbf{s}`$. Two exact answers on the same token, under factors $`d_1`$ and $`d_2`$, differ by $`(d_1 - d_2)\mathbf{r}_1`$ plus a short multiple of the key. At the roots of $`X^{256} + 1`$ where $`d_1 - d_2`$ is small, this difference is small too, while the difference of two fresh samples is wide at every root. It follows that [one pair of answers](../../proofs/lower-bounds/coset-samples.md#4-a-simulator-that-holds-the-key) distinguishes such a simulator from the game. Whether a simulator whose answers follow the distribution of the game's fresh samples must hold a full trapdoor for $`\bar{\mathbf{A}}`$ is [open](../../proofs/lower-bounds/coset-samples.md#7-what-this-rules-in-and-out).

## The algebraic one-more theorem under the unmodified verifier

An *algebraic* one-more problem is one whose oracle returns exact combinations, like those above, rather than fresh samples. The reduction of [Zhu and Tessaro, 2025](https://eprint.iacr.org/2025/436) from such a problem to MSIS and MLWE plants one kernel vector and makes the key ambiguous along it. Their problem is adapted from the one in [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496). With exact answers and a Gaussian key among its hypotheses, the theorem does not apply to our game. We ask instead what it can do for a signer with exact answers under the unmodified FIPS 204 verifier.

A norm condition is part of the theorem. The adversary must name a vector $`\mathbf{u}`$ orthogonal to its queries but not to its win, with entries in one-to-one correspondence with the secrets. Dividing each entry by the width of its secret must leave a vector whose norm is at most a fixed bound. This favours wide secrets. The FIPS 204 verifier, though, puts a ceiling on the widths, and below that ceiling the width rule as Zhu and Tessaro formulate it [leaves no room](../../proofs/room-for-two-rounds.md#3-zhu-and-tessaros-rule).

With two nonces comes a second obstacle. A token may be opened in both runs of a fork. When a token is answered under $`(d_1, c_1)`$ in one run and under $`(d_2, c_2)`$ in the other, orthogonality of $`\mathbf{u}`$ to both queries forces $`d_1 - d_2`$ to divide $`(c_2 - c_1)u_{\rm key}`$, where $`u_{\rm key}`$ denotes the entry of $`\mathbf{u}`$ at the key. This is a divisibility over the integers, because at the widths the verifier allows, entries within the bound are too short for the products to wrap modulo $`q`$. For typical factors, this implies a lower bound on the norm of $`u_{\rm key}`$, and through it on the width of the key, on which the FIPS 204 verifier imposes an upper bound ([section 5 of the proof](../../proofs/lower-bounds/coset-samples.md#5-the-algebraic-route-at-ml-dsa-65s-widths); [computed](../../code/calc/bounds/coset-samples.py)). Each token imposes one such condition on $`u_{\rm key}`$, and so every additional token with a factor of its own multiplies the lower bound by about six. With more than three tokens, the lower bound is larger than the upper bound.

## Scope

The bound concerns the game as stated, in which the adversary chooses its challenges at will. The forking argument for the signer binds each challenge to its factor. In that weaker game a rewinding reduction cannot request the same token and factor under two challenges. That rules out the property **answers twice**, and the bound has nothing to say there. Even so, three answers in that game combine into an MSIS solution at about 3.5 times the win's bound on the first part, at four deviations ([computed](../../code/calc/bounds/coset-samples.py)).

Other cases outside the bound's scope:

- proofs of the protocol that bypass the game (no **adaptive game**);
- reductions that generate $`\mathbf{A}`$, or that generate $`\mathbf{t}`$ without its key in hand (no **standard target**);
- reductions to a problem equipped with a preimage oracle (no **standard target**);
- reductions that are quantum, take exponential time or are not black-box (no **classical and black-box**).

Planted gadget trapdoors, of the kind used in [MuSig-L](https://eprint.iacr.org/2022/1036) and [Ringtail](https://eprint.iacr.org/2024/1113), are another approach, one in which no one-more game arises. That approach appears in this note as the [gadget token](../test-split/one-round.md).
