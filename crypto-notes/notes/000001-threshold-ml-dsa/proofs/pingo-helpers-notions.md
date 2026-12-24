# Pingo with helpers: adaptive corruption, strong unforgeability and levels

Three results for [Pingo with helpers](glaze-helpers-whole.md#4-the-theorems) are proved in this file, in the online forms on seeds and on dealt masks, against classical queries:

- a bound under adaptive corruption;
- a bound on the number of signatures on one message;
- the [level](../specs/definitions.md#forgery) at which approvals count.

The proofs lean on Theorems 2 and 4 of that file, named the static theorems below, and on [the rules for helpers](pingo-wider-check.md#21-helpers). Letters, lemmas and games are taken over from [Pingo's proof](pingo.md#6-the-theorem). Nothing in the steps of the parties is changed.

A helper binds a block when asked to. The keys with which a holder outside the signer set approves name no block. Because of this, all three results depend on which parties must have approved before a block can sign, and Section 1 settles the question for each set of corrupt parties.

Guessing this set gives adaptive security. For a signature with too few approvals, the guess costs 3.3 bits at 3 of 5 and 22.3 bits at 13 of 25. The win of the static theorems brings these costs to 4.0 and 24 bits. A reduction of the usual kind cannot avoid losing about 1 to 3 of these bits.

Helpers do not change what the strong form costs. At the threshold $`T_0`$, a key that shuts out approvals from outside has level 2, in the strong form as well. A key that accepts them has level 1, and in the strong form level 0 at best.

## 1. Who has approved

Take the protocol, a parameter set and a threshold $`T_0`$ of a static theorem, with gates from all idle signers, as [both](../specs/glaze-helped.md#6-the-session) [specifications](../specs/glaze-helped-dealt.md#9-the-session) have it. An approval *for a signer set* names did, kid, $`S`$, the party, context and message, and one *from outside* names the same without $`S`$. A key is *closed* if $`N = T`$ or its description bars approvals from outside, and *open* otherwise. On a closed key holders refuse Approve, the step of (H5), as (A5) has it. At $`N = T`$ this is a rule of the game, which removes only keys that no keeper reads. All keys on dealt masks and 17 of the 20 specified parameter sets on seeds have $`N = T`$. Put $`T_1 = T_0`$ on a closed key and $`T_1 = T_0 - N + T`$ on an open one. Tests have their names in the specification on seeds: (A2) is (H1) with the bar, and (A3), (A6) and (C14) are rows of [Table D](pingo-wider-check.md#34-the-relation-the-rows-and-the-folding). Premises and caps are those of the static theorems, and $`\mathsf{B}_j`$ is their bound at $`j`$ corrupt parties, with $`R = R_0`$.

Let $`D`$ be a set of at most $`f`$ parties. A content under kid, with its $`S`$, $`V`$, $`\mu`$ and keepers, is *complete for* $`D`$ once each member of $`S \setminus D`$ has bound it, and each member of $`V \setminus (S \cup D)`$ has sent its approval key on kid and $`\mu`$ for each keeper outside $`D`$. At $`D = C`$ this is *complete* in the static theorems. A content *holds* a pair of context and message, and the string $`M'`$ of this pair, if its $`\mu`$ is theirs. Let $`E_D`$ be the event that two inputs give one digest among the calls for kid, pid, lst, tr, tr′, ct and $`\mu`$ by parties outside $`D`$, and the calls of Verify for $`\mu`$. In the static game on $`D`$, Game 1 and step 1 of the lemma on keys stop at $`E_D`$, within $`\mathsf{B}_{\lvert D\rvert}`$.

**Lemma 1 (approvers).** Outside $`E_D`$, let a content under kid be complete for $`D`$. Then $`V`$ has $`T_0`$ holders, $`T_1`$ or more of them in $`S`$, and on a closed key $`V \subseteq S`$. All members of $`V \setminus D`$ have approved one pair under kid, which the content holds: for the set $`S`$ if $`S`$ holds the member, and from outside if not. The content holds no other pair on which Verify is called.<sup>proof</sup>

*Proof.* The set $`S \setminus D`$ has $`f + 1`$ members or more. Each hashed its own $`V`$, $`\mu`$ and tr or tr′ into ct, and tr fixes lst, pid, kid and $`S`$ in turn. So they hold the same values, and each tested the size of $`V`$ and the bar by (A2). Only $`N - T`$ holders lie outside $`S`$. A member of $`V`$ in $`S \setminus D`$ read its role from this $`V`$, so it bound on an approval that passed (C14) for this kid and $`S`$, on a $`\mu`$ that it formed. One of the $`f + 1`$ keepers lies outside $`D`$, so a member of $`V \setminus (S \cup D)`$ has sent a key on kid and $`\mu`$. It does so only on an approval that passed (A6), on a $`\mu`$ that it formed. These calls for $`\mu`$, and each call of Verify that gives it, hold one string $`M'`$. This has one pair, since both steps and Verify refuse a context of more than 255 bytes. $`\square`$

## 2. Adaptive corruption

**The game** is that of the static theorems with [the query Corrupt](pingo-adaptive.md#2-the-game) between two steps of any party, in key generation too. It shows the history of the party. At most $`f`$ parties are corrupted in all, $`C`$ is the set at the end, and the counts cover the steps of parties while they are honest. A corruption can complete a content in three ways: it takes a signer that has not bound, an approver outside that has not sent its keys, or a keeper for which a key is missing. A content that is complete for a set stays so for each larger set of at most $`f`$ parties, so a content is complete for $`C`$ at the end exactly if it was complete for the corrupt set of some moment. The adversary outputs a valid signature under a certified key.
- It wins *on contents* if no content under this key that holds the pair is complete for $`C`$.
- It wins *on approvals* if $`\lvert\mathsf{Ap} \cup C\rvert \lt T_0`$, for the set $`\mathsf{Ap}`$ of parties that approved the pair under this kid, in either way.

**Theorem 2 (guess).** A win on contents has chance at most $`\sum_{j \le f}\binom{N}{j}\mathsf{B}_j`$, and a win on approvals at most $`\binom{N}{f}\mathsf{B}_f`$.<sup>proof</sup>

*Proof.* For a set $`D`$ let $`\mathcal{B}_D`$ be the static adversary of [Lemma G](adaptive-tools.md#3-guessing-the-set). It draws the long-term keys of $`D`$, runs their code until the adversary asks for them, and halts at a corruption outside $`D`$. It shows the real game while $`C \subseteq D`$, makes the same calls of the oracles and leaves no more honest steps. A certificate is a public test, so the key counts in each static game. On contents, split the win by $`D = C`$, where it is the static win. On approvals, fill $`C`$ up to a set $`D`$ of $`f`$ parties, first from $`\mathsf{Ap}`$, and split by $`D`$. Then $`\mathsf{Ap} \cup D`$ is $`\mathsf{Ap} \cup C`$ or $`D`$, and has fewer than $`T_0`$ members. By Lemma 1 a content on the pair that is complete for $`D`$ has $`V \subseteq \mathsf{Ap} \cup D`$. So outside $`E_D`$ there is none. $`\square`$

| $`f + 1`$ of $`N`$ | guess: sets of $`f`$; all sets | lower bound on a ramp ($`T'`$) or on teams | on a triangle | terms free of calls |
|-|-|-|-|-|
| 3 of 5 | 3.3; 4.0 | 2.3 (3) | 2.0 | $`2^{-89}`$ |
| 4 of 7 | 5.1; 6.0 | 2.8 (4) | 2.3 | $`2^{-86}`$ |
| 5 of 9 | 7.0; 8.0 | 3.2 (5), 2.1 (7), 0.8 (9) | 2.6 | $`2^{-83}`$ |
| 6 of 11 | 8.9; 10.0 | 2.0 (9) | 2.8 | $`2^{-81}`$ |
| 7 of 13 | 10.7; 12.0 | 0.9 (13) | 3.0 | $`2^{-79}`$ |
| 9 of 17 | 14.6; 16.0 | 0.9 (17) | | $`2^{-74}`$ |
| 5 of 25, 6 teams | 13.6; 13.9 | 1.6 | | $`2^{-78}`$ |
| 7 of 19, 9 teams | 14.7; 15.4 | 1.6 | | $`2^{-76}`$ |
| 9 of 25, 12 teams | 20.0; 20.8 | 1.6 | | $`2^{-70}`$ |
| 13 of 25, dealt | 22.3; 24.0 | 0.9 (25) | | $`2^{-66}`$ |

**Table 1.** Bits lost by the guess and bits that Theorem 3 forces, on the 22 specified parameter sets. Sets of one size share a row, and the script prints each set. The last column bounds the terms of one key that read no call of a hash function, at the caps and times the larger factor.<sup>[computed](../code/calc/variants/helped_notions.py)</sup>

Every term of the bound is multiplied by the guessing factor. For the specified forms [the theorem beside other descriptions](pingo-helpers-committees.md#1-the-game-and-the-theorems) keeps it off the terms that are paid once, under its rules of hosts. The last column of Table 1 is paid up to $`R_0`$ times, so it runs from $`2^{-69}`$ to $`2^{-46}`$ at $`2^{20}`$ runs of key generation, and from $`2^{-25}`$ to $`2^{-2}`$ at $`2^{64}`$. In the last column of Table 1, the terms grow with the numbers of blocks, attempts and pools. At $`2^{40}`$ blocks, $`2^{48}`$ attempts and $`2^{38}`$ pools they are smaller by 24 bits.<sup>[computed](../code/calc/variants/helped_notions.py)</sup>

**What is forced.** [Theorem 1 on adaptive corruption](pingo-adaptive.md#3-what-pins-a-party) bounds from below what a reduction loses if it embeds its instance in $`\mathbf{A}`$ and $`\mathbf{t}`$, as those of [the lemma on keys](glaze-helpers-whole.md#2-the-lemma-on-keys) do. It rests on cells that open one by one, which they do here too. Let $`w`$ be the width of a cell, and $`\sigma_1^2, \sigma_2^2`$ the variances of one nonce. On one piece each and on teams put $`P' = T'/(T' - f)`$, and on pairs and a triangle $`P' = f + 2`$. In both cases this is the number of pieces over the number of hidden pieces, and $`a = f`$. On a ramp with $`T' \lt N`$ let $`1/P'`$ be the least, over weights on sets of $`f`$ parties, of the largest weight inside a set that holds none of the $`N`$ turns, and put $`a = \max(1, f + T' - N)`$.

**Theorem 3 (lower bound).** On each of the 22 parameter sets and for each $`T_0`$, that theorem holds with this $`P'`$ and with MSIS at the bound

```math
\beta' = \max\big(7\sigma_1(\sqrt{T' - a} + T' - a) + 2^{18},\; T'(7\sigma_2 + w) + 2^{19} + 2^{14}\big) .
```

Its adversary forges on a pair that nobody approved, so the theorem binds both wins.<sup>proof; figures [computed](../code/calc/variants/helped_notions.py)</sup>

*Proof.* In the proof there read $`w`$ for 8,184, and Gaussian pieces for a ramp. In step (2) the adversary names any admissible $`V`$, gives its approvals on other messages, and runs only the active sets named below. In step (3) it draws $`K`$ by weights, and $`\mathcal{M}`$ tries only the sets of positive weight. A store gives share and pair keys, and a release has shown the locks, so step (3) runs unchanged. It remains to bound the weight inside a set $`\mathcal{O}`$ that holds no set of step (2), and else to find such a set $`A \subseteq \mathcal{O}`$ and a passing $`K_1`$ with $`\lvert A \cap K_1\rvert \ge a`$.
- *Teams, and one piece each.* Fix one member of each team, run this set $`A`$ alone, and draw $`K`$ uniformly among its subsets of $`f`$ members. A set that lacks a member of $`A`$ holds the weight $`\binom{T'-1}{f}/\binom{T'}{f} = 1/P'`$ at most, and each $`K_1`$ lies in $`A`$.
- *Pairs and a triangle.* Fix one member of each pair, and run the three sets of these members and two corners. Give the weight $`1/(f + 2)`$ to each set of all fixed members and one corner, and to one set of two corners and all fixed members but $`r`$, for each $`r`$. A set that lacks $`r`$ holds the set for $`r`$ at most, and a set with no second corner the set for its corner. In each other $`\mathcal{O}`$ a passing $`K_1`$ grows to a set of step (2) by $`r`$ or by a second corner.
- *Other ramps.* A turn $`A \subseteq \mathcal{O}`$ meets some passing set, and it lacks only $`N - T'`$ parties of each.

The two parts of $`\beta'`$ bound the two parts of the kernel vector, since $`c`$ times a vector of $`\mathcal{X}`$ stays under $`2^{18}`$ and $`2^{14}`$. $`\square`$

The bound $`\beta'`$ lies between 0.94 and 3.05 million. At these values the published core-SVP method gives 179 to 150 bits, and 176 for ML-DSA-65 at its own bound.<sup>[estimated](../code/calc/variants/helped_notions.py)</sup> The check on keys passes [98% or more](glaze-helpers-whole.md#3-the-rows) of the time, a test rejects honest values with probability below $`10^{-6}`$, and $`\varepsilon_u \lt 2^{-1370}`$.<sup>[computed](../code/calc/variants/helped_notions.py)</sup>

With this method, weights cannot be chosen to force more. Any $`f`$ parties miss $`T' - f`$ teams or one of the $`f + 2`$ pieces, so there is a piece that is missed with probability at least $`1/P'`$, and the parties that lack it hold no active set.

We know of no gain except [that of several guesses in one hash call](pingo-adaptive.md#9-limits). Such guesses number $`\lfloor T'/(T' - f)\rfloor \le 7`$, each at $`2^{-225}`$. The guess is 1 bit more than the lower bound at 3 of 5 and 21 bits more at 13 of 25. Whether a reduction for these forms can lose less than the guess is an open question.

## 3. Strong unforgeability

Points, marks, the wins by marks and by count, MSIS and $`\varepsilon_4`$ are those of [the strong form with no helper](pingo-strong.md#1-what-is-counted) ("the strong file"), under static corruption. So are its four readings: an attempt excuses its pick if it is opened (O), in reach of the window (R), in reach with its total shown (S) or released (A), and the factor $`\mathsf{L}`$ is 1, 1, $`1 + e_{\rm s}2^{n_E}`$ and $`2.72\,e_{\rm s}^{2Q_a}(Q_s + 1)`$. An attempt is *opened* on $`M'`$ if its block has a complete content that holds $`M'`$, the completion is sound and the attempt is not void. So a content excuses nothing until each honest member of its $`V`$ has approved, however many helpers bind its $`\mu`$. On seeds all other words stand. On dealt masks let $`H_0`$ be the first $`f + 1`$ honest signers, and read three of them as follows.
- The bits of a cheater's mask $`\rho_j`$ are the values at 0 of the polynomials through the points of $`H_0`$ in $`\mathbb{B}`$. An attempt at which such a value is no bit is not in reach.
- Its entries are the values that [Lemma W6 (c)](pingo-wider-check.md#35-lemmas) reads at the opening, on the points of $`H_0`$. Its extreme scores are formed as in Game 4 of [the proof for dealt masks](pingo-wider-check.md#4-the-theorem), on $`\mu_0`$ and $`\mathbf{k}`$ of Lemma W4 (b). As in the strong file, $`\hat{m}^\pm`$ take $`\mathbf{O}`$ for $`\mathbf{O}^\ast`$ and one unit more for each cheater. They are $`\mp\infty`$ where the scores are so there or the name is not live.
- A *release* is a closing at which the honest points of $`\Delta`$ lie on one polynomial of degree $`f`$ with the value 0 at 0, and the polynomial through the points of $`\Delta'`$ at $`H_0`$ has this value too.

**Theorem 4 (marks).** In each reading the bound of the static theorem holds for a win by marks, with $`\mathsf{Adv}_{\rm MSIS}`$ added to $`\varepsilon_{\rm run}`$, $`Q_a^22^{-373}`$ added to $`\varepsilon_{\rm mid}`$, and $`2^{-219} + \mathsf{L}\,(\mathsf{Adv}_{\rm ST} + \varepsilon_4)`$ in place of $`\mathsf{Adv}_{\rm ST}`$. Under adaptive corruption read all words at the last corrupt set. Then the bound takes the factors $`\binom{N}{j}`$ of a win on contents.<sup>proof</sup>

The calls by which the game reads picks, rotations and the entries of cheaters count in $`Q_h`$, and the reductions work as in the strong file.

*Proof.* We follow [section 3 of the strong file](pingo-strong.md#3-proof-for-classical-queries) through the games of the static theorems, and check what each step reads.

*Games 1 to 3.* The win reads messages, the log, masks, entries, due scores and, in reading A, check values. A complete content was bound by all honest signers, so all have passed the engine and hold one tr or tr′. By Lemma 5 (b) or W6 (b) the name is live and a sound completion is true. On seeds the reads are those of the strong file. On dealt masks the win takes own bits and points from honest signers after their pass, which is what [Theorem C′](pingo-wider-check.md#32-the-coin-on-dealt-bits) hands to its environment. From Game 3 on these points give $`\Delta'(0)`$ and the bits that the adversary named, by (D6), and $`E`$ is the coin. A point of a cheater's deal is a draft less a part (Lemma W3 (a)). The log gives the part, and a step of the receiver whose reply nobody sees gives the draft. It reads keys that the dealer holds, under no label of the engine or of key generation, so it meets no stop. The lemma on keys embeds $`\mathbf{A}`$ in its step 2, and there a shared point splits off.

*Games 4 to 7.* Lemma W2 gives one complete content and one closing for a block, and no honest score before the completion. A completion may come with an approval key, and one step may complete many blocks. Each has states of its own, the game takes them in order, and it draws the image of $`l_\ast`$ after $`\mu`$, the padded sum and all other pads. On dealt masks the last change of Game 4 holds given all latents, and from there on the game decides a release from the cheaters' values (Lemma W5), which is exact short of its aborts on honest entries and sums. Lemma W9 (c) stands for Lemma F. The abort at the exception of [Glaze's Lemma R](glaze.md#fixed-point) is priced in both forms by $`Q_af2^{-169.9}`$. Let $`x^\dagger`$ be an input of the attempt $`j^\dagger`$. Its content is complete and has the $`\mu`$ of $`M'`$, so it holds $`M'`$. A release is hot by Lemma 9 (c) and the abort at a false release. A hot attempt is in reach, since $`\nu_j \le 1 + 2^{-10}`$ and $`B \lt 0.12`$ keep the move of an extreme score under 0.008.

*Games 8 to 10.* The tilt stands at the opening of a live name. Where contents are split, which helpers allow with no approval, all pads may open and a total may show, but no completion comes, nothing is written, and the attempt is compared with the plain part alone. In the plain part strings, pick and $`v_H`$ are independent, since $`\mathbf{R}^{\rm L}`$ is not tilted and Game 4 has made parities and $`\chi`$ uniform (Lemma W6 (e)). So Lemma 10 holds with kinds. Lemma 1 of the strong file reads a good matrix, K4, the 64 inputs of the steering and cells that are uniform on $`\mathcal{G}_0`$. These hold on all parameter sets, also for cells of 11 bits, where a round holds a given string with chance under $`e_{\rm s}2^{-6000}`$ too. The steps for S and A read only that nothing shows $`\mathsf{v}`$ before the last score or $`\bar{\mathbf{z}}`$ before a release, and that at most $`Q_s`$ blocks release.

*Adaptive corruption.* Split the win by $`D = C`$, as in Theorem 2. Each word reads $`D`$, the log and the states of parties outside $`D`$, so it has one value in both games. $`\square`$

**Corollary 5 (counts).** Let $`n_{\rm b}`$ blocks under the key have a complete content on $`M'`$, each of at most $`K_{\max}`$ attempts. More than $`K_{\max}n_{\rm b}`$ signatures on $`M'`$ win in reading O, and more than $`n_{\rm b}`$ in reading A. Let honest signers bind a block on the $`\mu`$ of $`M'`$ $`n_{\rm s}`$ times in all, and $`n_{\rm a}`$ times as approvers. Outside $`E_C`$ we have $`n_{\rm b} \le n_{\rm s}/(T - \lvert C\rvert)`$, and $`n_{\rm b} \le n_{\rm a}/(T_1 - \lvert C\rvert)`$ if $`T_1 \gt \lvert C\rvert`$, as on each closed key. At $`N = T`$ each honest holder binds all $`n_{\rm b}`$ blocks, so its count alone caps them.<sup>proof</sup>

*Proof.* A block has at most one complete content and one release. All honest signers of its set have bound it, and by Lemma 1 $`T_1 - \lvert C\rvert`$ or more of them as approvers. $`\square`$

| Key; $`f + 1`$ of $`N`$; $`T'`$ | passes with no cheater | $`p_{\rm r}`$ | $`K_b`$ | $`p_{\rm r}K_b`$ | best of $`2^{20}`$; of $`2^{60}`$ blocks | bits of S |
|-|-|-|-|-|-|-|
| ramp; 3 of 5; 3 | 0.341 | 0.366 | 3 | 1.10 | 1.40; 1.72 | 12 |
| ramp; 5 of 9; 7 | 0.243 | 0.275 | 4 | 1.10 | 1.39; 1.71 | 13 |
| stock triangle; 5 of 9; 5 | 0.114 | 0.138 | 12 | 1.66 | 2.09; 2.57 | 15 |
| stock triangle; 7 of 13; 7 | 0.052 | 0.072 | 30 | 2.16 | 2.62; 3.14 | 17 |
| ramp; 9 of 17; 17 | 0.170 | 0.210 | 7 | 1.47 | 1.76; 2.06 | 14 |
| teams; 5 of 25; 6 | 0.286 | 0.321 | 4 | 1.29 | 1.61; 1.96 | 13 |
| teams; 9 of 25; 12 | 0.165 | 0.208 | 7 | 1.46 | 1.82; 2.22 | 14 |
| dealt, 10 bits; 13 of 25; 25 | 0.108 | 0.150 | 13 | 1.95 | 2.28; 2.60 | 15 |
| dealt, 11 bits; 13 of 25; 25 | 0.127 | 0.173 | 10 | 1.73 | 2.04; 2.36 | 15 |

**Table 2.** The share of attempts in reach under static corruption, at the sizes of blocks in the benchmarks [on seeds](../benchmarks/designs/pingo-wider-check.md) and [on dealt masks](../benchmarks/designs/glaze-dealt-check.md).<sup>[computed](../code/calc/variants/helped_notions.py)</sup>

The columns are those of [Table 2 of the strong file](pingo-strong.md#5-numbers-and-a-lower-bound-for-releases), computed by its two arguments. They apply Lemma 8 (b), which the proof for dealt masks carries over at its own $`\mu_0`$. On all 22 parameter sets, $`p_{\rm r}`$ is 1.07 to 1.38 times the rate with no cheater. The terms in which no advantage appears grow by less than $`2^{-215}`$ per key, at the orders $`\alpha_1`$ and $`\alpha'`$ of the strong file.

In gates, at [the prices of the margins](../security/margins.md#five-cost-models), and with key generation run once, readings O and R stay within 0.15 bit of the strong form for one stock key. Reading S trails it by 2.5 to 7.3 bits. Reading A trails it by about 22 bits at $`Q_s = 2^{30}`$ and 56 bits at $`2^{64}`$.<sup>[estimated](../code/calc/variants/helped_notions.py)</sup>

These figures are for static corruption. The guess of a win on contents lowers each of them by 4.0 to 24 bits. Reading A at $`Q_s = 2^{64}`$ then stands at about 141.5 bits in gates at 3 of 5, 124.6 on twelve teams and 121.7 at 13 of 25. There [the solver's own calls](../security/margins.md#the-work-of-the-reductions) leave a plateau of $`2^{-26}`$ at 3 of 5 and $`2^{-6}`$ at 13 of 25 for one run of key generation, so at the caps this bound is void from $`R_0 = 2^{27}`$ and $`2^7`$ on.<sup>estimated; [computed](../code/calc/terms/pingo_dealt.py)</sup>

Under static corruption and with one run of key generation, the bounds for O and R do not reach 1 until the number of calls passes the cap of $`2^{180}`$. With the guess they reach 1 at about $`2^{179}`$ calls at 3 of 5 and $`2^{159}`$ at 13 of 25.<sup>estimated; [computed](../code/calc/terms/pingo_dealt.py)</sup> [The file on this cap](hash-query-cap.md#4-pingo) drops the cap for the following results and adds $`Q_h^82^{-1807}`$ on dealt masks:<sup>proof</sup>

- the static theorems;
- Theorems 2, 4 and 6;
- Corollaries 5 and 7.

Proposition 4 of the strong file needs no change for an adversary that also names approvers and supplies their approvals. The only fact its proof uses is that the steering has called the pick before the request for Prove. On that basis, straight-line solvers that end in ST alone lose at least 16.8 bits at $`2^{17}`$ releases (reading A loses 18.4), and at least 18.6 bits at $`2^{20}`$ releases (reading A loses 21.4).

In these figures all sums, the remainders of cells among them, are treated as normal. With the remainders at their worst, as in the strong file, the figures for the dealt set with 10-bit cells become 16.0 and 16.4, and all other figures stay as they are.<sup>proof; figures [estimated](../code/calc/variants/helped_notions.py)</sup>

## 4. Levels

The levels follow via [the bridge](levels.md#1-the-bridge) to the game of the definitions.

*Reading.* An identity is a pair of long-term keys, and the key is the ML-DSA public key, which a party announces when Load passes. A committee is the list of all $`N`$ holders, with the description as its label, the bound $`f`$ and **the threshold** $`T_0`$. A request for a signer set names $`S`$, context and message, with kid as further data. A request from outside names the word *outside* in place of a set. This is reading (S). In reading (P) the application approves $`V`$ too, which is then the signer set of the request, $`S`$ joins the further data, and the host refuses a Reveal on another $`V`$ before the step takes the block. A command to sign sends nothing. A Reveal at an approver and the later steps of this block run under it, and so does Approve. Answer at an approver announces a release toward the $`\tilde{c}`$ that its view hashes, and Approve one toward a fixed value that is the mark of no signature. Only equal signatures count as one. Pools and all steps of a helper are other work. The game has one description, its parameter set, $`T_0`$, lists and machines are parameters, and the caps are rules.

| Key | at approval | at release | per mark | strong form |
|-|-|-|-|-|
| closed, $`T_0 \lt T`$, reading (S) | 2, and not 3 or 4 | the same | the same | the same |
| closed, with $`T_0 = T`$ or reading (P) | 4 | 4 | 4 | 4 |
| open | 1, and not 2 | the same | 0, and not 1 | 0 and not 1 if $`T_1 \gt f`$, and else none |
| bound, static | the static theorem | Theorem 4, reading A | the same | the same |

**Table 3.** Levels at the threshold $`T_0`$, each with all lower ones.<sup>proof; [computed](../code/calc/variants/helped_notions.py) on small groups</sup>

**Theorem 6 (levels).** The levels of Table 3 hold, and an open key has level 2 in all columns if a rule bars commands from outside at honest parties. Let $`T_1 \gt f`$, let hosts call Reveal once for each command, and let $`n_{\rm c}`$ count the commands to sign the message for a signer set at honest holders. Then the one-more form holds for the budget $`\lfloor n_{\rm c}/(T_1 - \lvert C\rvert)\rfloor`$ at the bound of reading A, and for $`K_{\max}`$ times it at the bound of reading O if a rule refuses each Name with larger blocks. Under adaptive corruption the factor is $`\binom{N}{f}`$, on the bound at $`f`$ corrupt parties, for levels 0 and 1, for each level at $`N = T`$ in reading (S) and for the budget. Else the factors are those of a win on contents.<sup>proof</sup>

*Proof.* (M) $`\mathcal{B}`$ passes a Reveal at an approver or an Approve on, with the pair of the command, if key, description, kid, kind, party and sets match. Else it refuses as (C14), (A6) or the host does, which changes nothing. It passes each request to a helper on, and stops at a corruption past $`f`$. A history fixes the state. (K) A protected holding is fit, and the load that announced its key tested a record on this description and its certificate. Take its kid.

(X) Let a content on the pair be complete for $`C`$. By Lemma 1 each party of $`V`$ is corrupt or took a command for this message, so [Lemma 2 (a) on excuses](levels.md#2-patterns) gives level 1 with $`V`$ as its set. On a closed key, or under the rule, the honest ones lie in $`S`$ and took one request, which is level 2. At $`T_0 = T`$ on a closed key $`V = S`$, and in reading (P) the request names $`V`$, so $`V`$ holds each honest signer of the request, which is level 4. A request names no token, so level 3 asks the same.

Let the mark of a signature be the pick of a released attempt. All honest signers have answered under one view, which hashes the content and this $`\tilde{c}`$ (Lemma W2 (c)). So the honest approvers in $`S`$ released toward the mark, and those outside toward the fixed value. By (C14) and (A3) nobody releases for a request whose set lacks it, and Lemma 2 (c) applies. On an open key $`V`$ holds an honest party, which gives level 0 per mark, and so does $`V \cap S`$ if $`T_1 \gt f`$, which gives it in the strong form. Here $`E_C`$ also reads the calls under view, sum and commit, at which Game 1 stops. Two signatures with one mark win by marks, and Corollary 5 gives the budget.

*The smaller factor.* A forgery at level 1 has a set $`\mathsf{Ap}`$ of parties that took part, in the sense at hand, with $`\lvert\mathsf{Ap} \cup C\rvert \lt T_0`$. At $`N = T`$ in reading (S) steps run under one request alone on this kid and pair, and a forgery at a level of the table has such a set for this request and mark. Fill $`C`$ up to $`D`$ as in Theorem 2. A content that is complete for $`D`$, or an attempt that is released for $`D`$ toward the mark, has $`V \subseteq \mathsf{Ap} \cup D`$ by (X). So the forgery wins the static game on $`D`$, and so do two signatures with one mark. At level 0 each $`D`$ serves, since the set that (X) reads has more than $`f`$ members.

For the budget put $`c = \lvert C\rvert`$, and draw $`D \supseteq C`$ uniformly among the sets of $`f`$ parties. A collision has two callers at most and $`N \ge f + 2`$, so $`E_C`$ gives $`E_D`$ for some $`D`$. Outside $`E_C`$, take a content on the pair that is complete for some $`D`$, and let $`j`$ members of $`V \cap S`$ outside $`C`$ lack a binding. As in Lemma 1 the others have bound it as approvers, $`T_1 - c - j`$ or more, each on a command of its own. It is complete only if $`D`$ holds these $`j`$ members, which has the chance $`\prod_{i \lt j}(f - c - i)/(N - c - i)`$. Since $`f \lt T_1 \le N`$, each factor is at most $`(T_1 - c - i - 1)/(T_1 - c - i)`$, and the product at most $`(T_1 - c - j)/(T_1 - c)`$. So the mean number of complete contents is at most $`n_{\rm c}/(T_1 - c)`$. For some $`D`$ the count $`n_{\rm b}`$ lies within the budget, and the signatures win by count in the static game on $`D`$.

*What fails.* Corrupt nobody and coordinate honestly. At $`T_0 \lt T`$ a signature comes while a signer helps with no command, which levels 3 and 4 do not excuse. On an open key take $`V`$ with members in $`S`$ and outside. Then no request has $`T_0`$ parties, and fewer than $`T_0`$ release toward each of the two values. At $`T_1 \le f`$ take $`V`$ among the holders outside $`S`$ and $`f`$ corrupt signers that run honest code. Then no honest approver releases toward the mark, and the strong form fails at level 0. $`\square`$

The first two cases of *What fails* appear in [the vectors](../code/glaze/helped/vectors/runs.txt) of the crate:

- a signature at 3 of 5 with two helpers;
- a signature on six teams among 25 parties at $`T_0 = 5`$, with two approvals for the signer set and three from outside.<sup>[measured](../code/glaze/helped/tests/vectors.rs)</sup>

On the same teams, a test obtains a signature in the third case, with four keepers corrupt and one approval from outside.<sup>[measured](../code/glaze/helped/tests/plays.rs)</sup>

At $`N = T`$, the only commands on which levels 1 and 2 differ are ones under which no step runs. On a closed key with $`N \gt T`$, level 2 does not follow from filling $`C`$. In one example, each party has one signer set in which it is the one party to withhold its approval, and each added party then completes a content.

## 5. The specified forms, and limits

**Corollary 7 (the specified forms).** Take the games and the bounds of Theorem 1 for the specified form [on seeds](pingo-helpers-as-specified.md#1-the-theorem) and [on dealt masks](pingo-dealt-as-specified.md#1-the-theorem) in place of the static theorems. Let a step that ends early count as run to its end in each word of this file, so that a binding, a key, a score and a release count from the call on. Then Theorems 2, 4 and 6 and Corollary 5 hold, with traces in view.<sup>proof</sup>

*Proof.* Lemma 1 reads tests that the specifications print, and $`\mathcal{B}_D`$ runs the processes of $`D`$, so it forms their traces. This gives all that rests on the bound for a win on contents. For Theorem 4, the changes that these proofs make before Game 1 are exact or are stops, and they keep contents, views, picks and the values of honest signers. The hop on layouts keeps a win by marks [as with no helper](pingo-code-forms.md#1-layouts), where a due score takes its latent from the words of the printed calls and the solver for MSIS runs a game before the hop. From Game 6 on, tallies are independent of the results of their loops, by [Lemma 1 (b) on counts](pingo-counts.md#2-loops), and each other value of a trace is a function of the view or a draw of its own. So no trace reads $`\mathsf{v}`$ before the last score or $`\bar{\mathbf{z}}`$ before a release. $`\square`$

**Gates from approvers only.** Under (H3) and (H4), let *complete* omit the idle helpers. The tests of Lemma 1 are made by an active signer outside $`D`$, so that lemma and Theorem 2 stand, and Theorem 3 reads no gate. In the readings O and A, Theorem 4 stands, as do the count by $`n_{\rm a}`$ and Theorem 6. These two wins read no coin, entry or due score, and they read check values only at a closing, by which point all honest signers have passed and hold one tr. In Game 7 and the games after it, only [true completions](pingo-wider-check.md#21-helpers) are written. Excusing just their picks does no more than widen the win, and the others are treated like split contents.<sup>proof</sup> This does not cover the readings R and S, which read coins and entries under a tr that an idle helper may lack.

**Limits.**

1. *Approvals from outside cannot be counted or revoked.* The keys of such an approval hold good for every later block on the same message whose keepers they name, in every signer set that lacks the sender. With the keys of the first block, a test opens a second.<sup>[measured](../code/glaze/helped/tests/plays.rs)</sup> An open key with $`T_1 \le f`$ allows $`T_0`$ up to $`f + N - T`$, which is 20, 12 and 16 on the three parameter sets on teams. On such a key, nobody but the hosts of signers can cap the number of signatures on a message, and they do it through the count $`n_{\rm s}`$ of Corollary 5. A helper binds any $`\mu`$, so this cap can be used up, before any approval, by anyone who can send requests. For a group that needs the strong form of the definitions above level 0, the key must be closed.
2. *Matching is the host's duty.* Each level asks that the host take did, kid and set from the application's own record. The host carries three more duties that no step tests: the refusal of reading (P), the two counts, and the single Reveal per command.
3. *The bound $`f`$ counts every party corrupted at any time.* Both [the limits on stores and on state reset](glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits) and [those of the strong file](pingo-strong.md#6-limits) still apply.
4. *Queries are classical, and the game has one description.* Two kinds of result are extended, for the specified forms, in separate files.
    - The guess and three readings of the strong form are extended to quantum queries, [on seeds](pingo-helpers-quantum.md#1-the-game-and-the-theorems) and [on dealt masks](pingo-dealt-quantum.md#1-the-theorem).
    - The guess and the levels at approval are extended to [several descriptions on one seed](pingo-helpers-committees.md#1-the-game-and-the-theorems).
