# Pingo's default form: quantum queries and adaptive corruption

This file contains proofs of two forgery bounds for Pingo's default form (form 3 of [the specification](../specs/pingo.md)). The adversary queries the oracles in superposition and may corrupt parties whenever it chooses. The proof never guesses the corrupt set, and no dealer takes part in key generation. Both bounds hold when no process is cloned, and also when clones run alongside good parties that are never corrupted. No solver in Theorem 2 holds a quantum database.

Both proofs borrow the games, steps and prices of [the quantum proof](pingo-quantum.md) ("the quantum file", whose letters, prices and steps 0 to 15 are kept) and of [sections 1 and 2 of the lifts](resets-lift-glaze.md) ("the lifts"). The second proof also borrows [the factor in place of the tilt](pingo-quantum-database.md) ("the database file"). A primed lemma is one from [the adaptive proof](pingo-adaptive.md#5-lemmas), and Lemmas 5 to 11, where no other source is given, are from [the static proof](pingo.md#5-lemmas).

When no process is cloned, a pool can put only one of its tosses to use. The ripple of the coin accordingly counts releases and the attempts still alive at a corruption, as it does in the classical proof. Clones make it possible for several tosses to be open when a signer is corrupted. They share its direction and radii, and the ratios that replace the tilt are therefore not independent. Even so, no attempt ever has more than one of its tosses released, so summing over an attempt's tosses bounds the ratio, and a sum needs each toss only in the mean (Lemma 4). Section 2 establishes three uses of [the rules on oracles](quantum-lift.md#4-the-rules) that all quantum bounds for Pingo are grounded in.

## 1. Games and theorems

The form is [the default form](glaze-bound-late.md#1-three-forms) with masked sums and padded rounds, on a parameter set of [the adaptive theorem](pingo-adaptive.md#6-the-theorem). The adversary has $`Q`$ queries in $`D`$ layers, and $`n \le 2^{104}`$ counts calls and tests as in section 1.1 of the lifts. *Honest* means honest at the time in question. Time shows the values that [the file on counts](pingo-counts.md) lists, and $`\mathsf{Adv}_{\rm EUF}`$ is read as there.

- *Game C* (clones) is [the game of Theorems 4 and 5 of the lifts](resets-lift-glaze.md#21-the-game-and-the-theorems), with its counts and its covered keys.
- *Game N* (no clone) is the same game, except that no process is cloned, no two draws of step 1 by one party under one key take equal bytes, and no two runs of key generation by one party do. The bytes may be known or chosen, and any number of processes may start on a store. All certified keys count. $`Q_a`$ counts each name pid once, as in [the static proof](pingo.md#6-the-theorem), and $`Q_s`$ also holds blocks in which only idle signers run step 8. *Unspent*, *alive* and $`Q_o \le 2^{60}`$ are those of [the adaptive game](pingo-adaptive.md#2-the-game), over all processes: an attempt is unspent while a living process of an honest signer holds its pool and has not used up its block. Game N holds [the classical game of the default form](glaze-bound-late.md#3-the-full-form-under-falls), whose bytes are uniform in 48 places or more, up to a repeat, which has chance under $`(Q_n^2 + NR_0^2)2^{-385}`$.

In both games a long-term seed serves one description, also for a process on an old store. [Corollary 3.4 (ii) on second committees](second-committees-pingo-glaze.md#traces-in-view-and-the-default-form-without-a-database) carries both theorems to several descriptions under one seed, for keys on a ramp, at larger counts and two further terms, under three rules for hosts. One of them binds an approval to its description, as test (C14) of [the specification](../specs/pingo.md#9-the-session) does.

| Letter | Game N | Game C |
|-|-|-|
| $`R`$; $`m`$; $`\eta`$ | $`R_0`$; 1; $`\eta_{\rm chk}`$ | $`\min(R_1, NR_0)`$; $`m`$; $`\eta_{\rm chk}n_{\rm E}`$ |
| $`Q_{\rm u}`$, first uses | $`Q_s + fQ_o`$ | $`Q_a`$ |
| $`Q_{\rm d}`$, due scores | $`Q_sT' + fQ_o`$ | $`fQ_a`$ |
| $`\Lambda_{\rm fix}`$ | $`Q_aT'2^{-81.6}`$ | $`Q_aT'2^{-85.6} + Q_l2^{-81.77}`$ |
| $`n_{\rm t}`$, targets of a point | $`R_0`$ | $`\max(R_0, m, Q_l)`$ |
| $`e_2`$ | $`Q_n2^{-236}`$ | $`RQ_a2^{-236} + RQ_l^22^{-385}`$ |
| decapsulations; calls of the signer | $`R_0(N - 1)`$; $`R_0`$ | $`R_1(N - 1)`$; $`R_1`$ |

**Table 1.** The counts of the two games.

Let $`16u \lt 1`$. Take $`n_{\rm ct}`$, $`\mathrm{Kem}`$, $`E`$ and $`x_K`$ from [Theorem 2 of the quantum file](pingo-quantum.md#2-the-theorems), the other prices from its section 1, $`Z'`$ and $`c'_0`$ from the adaptive theorem, and $`\Lambda_{\rm s}`$ from [Game 6](pingo.md#game-6-lazy-and-exact-draws) with $`\Lambda_{\rm K} \le 2^{-60}`$. For a price $`x`$, a term $`e`$ and a core $`\varepsilon_{\rm core}`$ put

```math
\begin{aligned}
\mathsf{Bd}(x, e, \varepsilon_{\rm core}) &= \big(\sqrt{\Omega} + \sqrt{6\varepsilon_{\rm seed}}\big)^2, \qquad \Omega = \varepsilon'_0 + \mathrm{Kem} + E + \big(\sqrt{e'_1 + e + R\eta Y} + x_K + x_1 + x_2 + x\big)^2, \\
Y &= \big(\sqrt{V + \varepsilon_{\rm bind} + x_{\rm set}^2} + x_{\rm ext} + x_{\rm set}\big)^2, \qquad V = \varepsilon_{\rm luck} + \varepsilon^\circ_{\rm chk} + e^{\alpha_1c'_0 + 2^{-9}}\big(e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\big)^{1 - 1/\alpha_1}, \\
\varepsilon'_0 &= N\mathsf{Adv}_{\rm EUF} + n_{\rm ct}2^{-174} + \varepsilon_{\rm col} + n_{\rm ct}^22^{-256}, \qquad x_2 = 2\sqrt{mDQ/P}, \\
x_{\rm set} &= (1 + \sqrt{f})\sqrt{s2^{-256}} + (1 + \sqrt{2} + \sqrt{Q_a})\sqrt{s\delta_0}, \\
e'_1 &= (2R_0 + 2R + 3m + 2)n2^{-256} + n_{\rm t}\big(\sqrt{n} + 2\sqrt{DQ}\big)^2\delta_0 + n^22^{-509} + n2^{-247} + R_0^22^{-233} + Q_n^22^{-257} + RQ_s2^{-227} + e_2, \\
\varepsilon^\circ_{\rm chk} &= 2^{-219} + Q_sT'2^{-159} + Q_s2^{-226} + Q_af2^{-169.9} + n2^{-256} + R2^{-235} + N^2\delta_0 + 2\sqrt{9sQ_sT'2^{-508}}, \\
\varepsilon' &= 2^{-2800} + Q_a2^{-350} + Q_{\rm d}e_{\rm s}2^{-159} + 2^{-9000}, \qquad y = \big(\sqrt{\eta_{\rm K}(\mathsf{Adv}_{\rm K} + \mathsf{Adv}_{\rm ST})} + x_{\rm ext}\big)^2 .
\end{aligned}
```

Both theorems hold for all orders $`2 \le \alpha_1 \le 2^{12}`$ and $`2 \le \alpha' \le 2^{28}`$. Each solver runs the adversary once, with its $`Q`$ and $`D`$ on the oracles of the problem, beside private random functions. It does [the work on keys](pingo-adaptive-keys.md#2-the-lemma), draws coins at corruptions in expected time, and in Game C draws at most $`3Q_l`$ more exact nonces on average. The solver for ST makes $`2^{25}Q_a`$ more classical calls. By [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem) the solvers for $`\mathsf{Adv}_{\rm K}`$ and ST hold the $`n_{\rm ct}`$ ciphertexts with their secrets, and test each layer against the unexposed ones.

**Theorem 1** (with a database). In Game N the chance of a win is at most $`\mathsf{Bd}(x_{\rm pad}, 0, \varepsilon_{\rm core})`$ for

```math
\varepsilon_{\rm core} = \varepsilon' + Z'^{Q_a}e_{\rm c}^{T'Q_a}e_{\rm s}^{(2T' + 2)Q_a}e^{0.51Q_{\rm u}\alpha'\varepsilon^2}\big(Q_a2^{-368} + 2^{-376} + y\big)^{1 - 1/\alpha'} .
```

The solvers for $`\mathsf{Adv}_{\rm K}`$ and ST hold the database of the labels coin, node and leaf, and measure it at most $`f + 17f(64 + Q_{\rm u})`$ times.<sup>[proof](#3-proof-of-theorem-1)</sup>

At the counts of Game C this is Theorem 5 of the lifts with traces in view, by [Theorem 2 on counts](pingo-counts.md#1-the-model-and-the-theorems). Section 3 derives its term $`R2^{-235}`$.

**Theorem 2** (no database). Take tables of far totals, $`X \ge 1`$ and $`\beta \gt 0`$, and from the database file [<i>e</i><sub>∗</sub>](pingo-quantum-database.md#2-a-factor-in-place-of-the-tilt), [<i>x</i><sub>sr</sub>](pingo-quantum-database.md#3-static-corruption), and [ε′<sub><i>X</i></sub> and ε′<sub>far</sub>](pingo-quantum-database.md#4-under-falls). In Game N and in Game C the chance of a win is at most $`\mathsf{Bd}(x_{\rm sr}, 2^{-1000}, \varepsilon_{\rm core})`$ for

```math
\varepsilon_{\rm core} = \varepsilon' + \varepsilon'_X + \varepsilon'_{\rm far} + e_\ast e^{0.51Q_{\rm u}\alpha'\varepsilon^2}\Big(Xe_{\rm s}^{(T' + 8)Q_a}\big(Q_a2^{-368} + y\big)\Big)^{1 - 1/\alpha'} .
```

No solver holds a database. Those for $`\mathsf{Adv}_{\rm K}`$ and ST answer pointwise, beside the test of each layer. The theorem holds at each level and chain with $`n_E \le 21`$ at which the window keeps the room of 7.3 nats that Lemma 9 (c) asks, and Corollary 6 of the lifts holds for it.<sup>[proof](#4-proof-of-theorem-2)</sup>

## 2. Three lemmas on the rules

Letters are those of [the lift to quantum adversaries](quantum-lift.md#5-proofs).

**Lemma 1** (slots of unequal length). Give each slot and each classical query a *length* $`c \ge 1`$, an integer that the classical history fixes, and let the lengths sum to at most $`Q`$ and $`n`$ on each branch. Take the games of [Theorem 3](quantum-lift.md#52-hide-and-search). Suppose that in game 0, given all that a classical program has seen, an input that fits a register of length $`c`$ lies in the present $`S`$ with chance at most $`c\varepsilon`$. Then the bound of Theorem 3 holds.<sup>proof</sup>

*Proof.* The proof there uses the premise for $`\sum_tw_t`$ and for $`\Lambda`$ only. Run the shadow in game 0 and end no branch, which only adds weight. At a layer, the weight of $`\psi^0`$ with a given slot in $`S`$ is the chance that the input of this slot in a sampled basis state lies in $`S`$. The shadow's view fixes the vector and the length $`c`$ of the slot, so given this view the chance is at most $`c\varepsilon`$. On each branch these bounds sum to at most $`Q\varepsilon`$, so $`\sum_tw_t \le Q\varepsilon`$. In the same way $`\Lambda \le n\varepsilon`$. $`\square`$

A slot of at most $`64c`$ bytes has the length $`c`$. An input under root, toss or veil of key generation, or under seal, holds at most $`2c`$ fields of 32 bytes or $`c`$ of 64, and any other input holds one field of its level. Listed strings are independent. In the second game of a level an unexposed one stands in addresses as a symbol, and in messages only under a pad, veil, cover, seal or piece that serves one value. A change of the string with this entry keeps the view and all other strings, as in steps 3 and 4 of the quantum file and level 4 of the lifts, so it is uniform given the view. The gates of level 3 of the quantum file have their chance from [Lemma 1 for Gyre](adaptive-quantum-gyre.md#step-4-keys-of-32-bytes). Hence each level of Table 4 of the quantum file and of Table 3 of the lifts meets the premise at the chance that its proof takes.

**Lemma 2** (two codes). Theorem 3 and Lemma 1 hold if the two games answer messages by two codes, provided that on each classical history these give the same answers, states, stops and verdict on the event up to the first classical query in $`S`$. The premise is read for game 0 with its own code.<sup>proof</sup>

*Proof.* The proof runs both games along one history and ends a branch at its first classical query in $`S`$. Up to there the codes agree, so $`S`$ is one set, and only layers move the distance of the two vectors. Let $`a_b`$ be the weight of the other leaves in the event and $`\Lambda_b`$ that of the ended branches. Then $`p_1 \le a_1 + \Lambda_1 \le (\sqrt{a_0 + \Lambda_0} + \Delta_D)^2`$ and $`p_0 \le a_0 + \Lambda_0 \le (\sqrt{a_1} + \Delta_D)^2 + \Lambda_0`$, and $`\Delta_D`$ and $`\Lambda_0`$ are weights in game 0. $`\square`$

This carries a stop or halt that compares the cells of two honest calls, such as a test that passes on a cell which the other end has not sent, through a level that hides strings in their addresses. In the first game of the level it compares the cells that the calls read, so each field that holds a listed string of its class counts as its symbol. In the second game it compares the addresses as honest code holds them, with exposed strings read as their symbols. The two verdicts differ only if a plain field of one call holds an unexposed string. That call is a classical query in $`S`$, and it comes no later than the comparison. The second comparison reads no unexposed string.

Equal strings of one class need no stop in either code. Let a field that holds several listed strings count as the symbol of the least number. Then the first game only renames inputs, until honest code takes a string that equals one of a lower number. A string is uniform given the past when it is first taken, so this costs the size of its class less one, times the chance of one string, for each such call. It is paid before the level, and $`e'_1`$ holds it, with $`(R - 1)n2^{-256}`$ for the seeds of groups.

**Lemma 3** (moves beside extractions that are read). Let a player hold the database of [Theorem 12](quantum-lift.md#59-online-extraction), with at most $`\ell`$ marks. Each mark is named at an *early* place, by the classical history or by the answer for the mark above it in a tree. Its answer is read at a *late* place, which may be the early one or may never come, together with the answers above it. The history that the player has read fixes all places. Run E measures each mark at its early place, and run L at its late place. Then each probability and its root differ by at most $`8s\sqrt{\ell\delta}`$ in the two runs.<sup>proof</sup>

*Proof.* Index the branches of L by the history $`h`$ that the player has read, with vectors $`\psi_h`$, and those of E by $`h`$ and the answers $`g`$ that are measured and unread, with vectors $`a_{h,g}`$. Let $`P_g`$ project on the databases on which a walk over the unread marks gives $`g`$, where a mark under an answer that has been read is taken from $`h`$. Put $`\Delta^2 = \sum_{h,g}\lVert a_{h,g} - P_g\psi_h\rVert^2`$.

At an early place $`g`$ is refined by a diagonal projection, which keeps $`\Delta`$. At a late place let $`g_1`$ be the part of $`g = (g_1, g')`$ that is read. It holds all unread answers above its own, so L measures by the projections $`P_{g_1}`$ of the walk down this path. On their range a mark under $`g_1`$ is the same in the database and in the new history, so $`P_g = P_{g'}P_{g_1}`$, and each term stands again as $`a_{hg_1,g'} - P_{g'}\psi_{hg_1}`$. Both runs take the same further steps on a history. A query adds the norm of its commutator with $`V = \sum_g\lvert g\rangle P_g`$, which the proof of Gentle bounds by $`8\sqrt{\ell\delta}`$, since the rest of the database fixes the at most $`\ell`$ marks of a walk with the queried cell empty. All other steps commute with $`V`$. At the end both lists are unit vectors at distance $`\Delta`$, and events read $`h`$ only. $`\square`$

Step 14 of the quantum file is this lemma. Coins and the paths of heavy draws are read at their early places, the paths that tell hot from cold at a corruption, and all other marks never.

## 3. Proof of Theorem 1

We follow [the proof of Theorem 5](resets-lift-glaze.md#24-proof-quantum-queries), on the games of sections 2.2 and 2.3 of the lifts, with traces as in [the file on counts](pingo-counts.md#4-quantum-queries), and list what the lack of clones changes.

*Cover.* Steps 0 to 6 read no cover. They carry the event of a win under a certified key, a halt counts as a win until it is paid, and (H3) and (H4) stay as stops from then on. Short of (H4) no two runs of a party hold one cm, so each party is good for each name sid, and the $`N - f`$ parties that are never corrupted are steady. Hence after step 5 the list of each certified key is counted, and short of (H3) no two pools of a signer under this key hold one string of step 1. So the key is covered, and a signer has one pool on a name pid.

*Counts.* A run string has one holder, which takes rounds 2 and 5 once each, so $`R_1 \le R_0`$. A party has one state on a name, which gives $`m = n_{\rm E} = 1`$. A signer commits once for each block, so a class under commit has one string, a point under this label has one target, and $`n_3 = n_5 = Q_aT'`$ in the price of exact draws. Each run of step 1 sends one point of a toss, so at most $`Q_n`$ toss values are made uniform. This gives the first column of Table 1, but for its second and third row.

*One toss.* A signer sends one point under pid. So [Lemma 5′ (b)](pingo-adaptive.md#5-lemmas) holds with no change: a signer that becomes ready holds the true tr of the label that opened first. Let only this label have triples, and leave the others plain. An attempt then has one triple at most. Steps 7 and 10 act at first openings, which number at most $`Q_a`$, so $`\ell`$ and $`x_{\rm set}`$ stand.

*Alive.* Read the *first use* as the adaptive proof does: after a sound completion, at the release of the attempt or at the corruption of an honest active signer while the attempt is alive. An attempt that is not alive is never released, by [section 2 there](pingo-adaptive.md#2-the-game), whose argument reads that a signer has one pool on pid, answers a block once, and answers only before it uses the block up. At a corruption Game 8 serves such an attempt from its pool, or from $`\mathcal{Q}^+`$ if it had its first use, as in the adaptive proof. Lemma 7 of the lifts takes the moment of $`\Xi`$ once for each first use. At most $`Q_s`$ of them lie at attempts that a pending view calls, and each corruption makes at most $`Q_o`$ others. For the tolerance of a due score, the paragraph on Game 7 in [the classical proof](glaze-bound-late.md#32-signing) gives $`(Q_sT' + fQ_o)e_{\rm s}2^{-159}`$.

*Fresh seeds.* In step 8 a group with a corrupt member gets a fresh seed, at the closing or at a corruption before its first read. Stop if this seed equals a string of its class that is exposed by then, also by this corruption, since the oracle would then show another table than the list $`\Sigma`$ of step 9 names. The stop is for the groups whose seeds signing reads, those of 1, 2 and $`T - f`$ parties, which are under $`2^{21}`$ for a key. A class holds at most $`R`$ strings, which gives $`R2^{-235}`$, in Game C too.

*Step 14.* The kind of a plain triple is read at the first corruption after its completion at which it is alive, on at most $`f`$ paths of 17 marks. A release with no earlier read counts as a first use and reads nothing, which drops an abort. So at most $`64 + Q_{\rm u}`$ attempts are read, each once, and Lemma 3 gives $`x_{\rm ext}`$. $`\square`$

## 4. Proof of Theorem 2

We treat Game C. Steps and games that are not listed stand as in the proof of Theorem 5, with traces and the stop at fresh seeds as in section 3. Game N is the case with the cover, the counts, the triples and the first uses of section 3. By [Lemma 1 (d) on counts](pingo-counts.md#2-loops), tallies and tails drop out of each ratio and moment below. Letters are those of [section 4 of the database file](pingo-quantum-database.md#4-under-falls), read for each triple $`\lambda`$ with its own set $`H_0`$, bound $`k^\ast`$, extremes $`m^\pm`$ and hidden $`\tilde{c}`$.

*Coins and contributions.* Take step 6 of [Theorem 1 there](pingo-quantum-database.md#3-static-corruption) after level 4 and step 5, for inputs under toss in which all but at most $`f`$ fields hold symbols of exposed coins. A numbered name is full, so each honest place lists the cm of an own run string, and its coin is exposed at the numbering. If the cm at a corrupt place is that of a listed coin of this place, the coin is exposed and step 5 lets no other string pass, and else its value $`g`$ lies in $`\Pi`$. So the list behind sid fixes the address of the toss, which holds a symbol that is exposed only now. At the closing each place but those of honest parties outside the set $`F`$ of failed checks (section 2.2 of the lifts) holds a com whose opening the game computes, or a digest whose pad lies in $`\Pi`$. So the game knows the record, case (a) of [K4](pingo-adaptive-keys.md#2-the-lemma) holds, and the solver for ST plants $`\mathbf{t}`$. This costs $`x_{\rm sr}`$ and $`2^{-1000}`$, and the database holds nodes and leaves only.

*The stops.* In Game 7 list the due scores of a released attempt by the corruptions before the release and then by places. This gives its tuple and the values $`u_i`$. Stop at a release after $`k`$ corruptions in $`H_0`$ if some $`u_i`$ with $`i \le k`$ is far (S1), or if the product $`\Phi`$ over releases of $`\max_{i \le k}\mathsf{r}^{(i)}`$ passes $`X`$ (S2).

*Game P* prices them. It is Game 8 of section 2.3 of the lifts with all triples plain, $`Z' = 1`$ and all attempts cold, but for releases. So it draws strings and $`\tilde{c}`$ at each opening, serves a corruption before a sound completion as Game 7 does, draws $`e`$, the due scores of corrupted members of $`H_0`$ and a pool for the others at a sound completion, and serves later corruptions from the pool. At a release it gives out the rest of the pool by places, draws the latents for these scores, and takes the remaining nonces and veils from their distribution in Game 7 given these and all that has shown. Later corruptions show the values drawn there.

The mass of a history splits into the part for latents, scores, veiled images and all that earlier corruptions showed, and the part for the remaining nonces and veils given these, which both games share. The proof of Lemma 7 of the lifts, with the case of no first use in [Lemma 10′](pingo-adaptive.md#6-the-theorem), bounds the first part, where Lemma 7 (d) bounds the veiled image of each signer that is honest at the release, given all veils. So each history of Game 7 with no abort has at most $`e_\ast`$ times its mass in Game P. At a sound completion on $`\lambda`$ Game P fixes the whole tuple, with the due scores in the order of the corruptions and then the pool. Put

```math
G = \sum_{i \le k^\ast}\big((\mathsf{r}^{(i)})^\beta - 1\big)\,\mathbb{1}^{(i)}\,[u_i \text{ not far}], \qquad G_{\rm far} = \sum_{i \le k^\ast}\mathbb{1}^{(i)}\,[u_i \text{ far}],
```

and put both to 0 for an attempt with no sound completion, a void pick or a void rotation.

**Lemma 4** (several tosses). In Game P, $`\mathbb{E}\prod(1 + G) \le (1 + \mathsf{m}'_\beta)^{Q_a}`$ and $`e_\ast\,\mathbb{E}\sum G_{\rm far} \le \varepsilon'_{\rm far}`$, with product and sum over all attempts.<sup>proof, [checked on a toy](../code/calc/variants/pingo_default_quantum.py)</sup>

*Proof.* Let the *past* hold all that the adversary and the game have drawn, apart from the values $`\tilde{c}`$ of blocks with no completion. Nothing reads these, so they are independent draws from $`\pi`$ given the past. Take a triple $`\lambda`$ of such a block, with $`j`$ members of its $`H_0`$ corrupted. Let $`\mathsf{g}_\lambda`$ be $`e_{\rm c}^{k^\ast - j}`$ times the mean of $`G`$ if the block had a sound completion on $`\lambda`$ now, over $`\tilde{c}`$, $`e`$, the $`j`$ due scores and the pool. Put $`\mathsf{g}_\lambda = 0`$ on a label at which the game extracts nothing, since it is never echoed. Give each attempt the value $`\Psi = 1 + \sum_\lambda\mathsf{g}_\lambda`$ over its triples before a completion, $`1 + G`$ after a sound one and 1 after another. We show that $`\prod\Psi`$ over $`(1 + \mathsf{m}'_\beta)^\nu`$, for the number $`\nu \le Q_a`$ of triples so far, does not grow in the mean. In each step below the draws for different attempts are independent given the past, so it suffices to bound the mean of one $`\Psi`$. A corruption that also opens labels or completes a block draws the values of its party first, and labels that open together have independent strings.

- *A label opens.* Each attempt of the pool gains one triple. The entries of its early cheaters are fixed, and their strings are fresh with $`p \le (1 + 2^{-21.5})p^\ast`$ each. No member of $`H_0`$ is corrupted, so the tuple comes from the coin and $`\pi_1`$. Each $`\mathbb{1}^{(i)}`$ is a sum of two parts that are monotone in one extreme, so Lemma 8 (b) passes to $`\bar{m}^\pm`$, off the exception of [Glaze's Lemma R](glaze.md#fixed-point), where all games abort. Corrupt parties outside the active set lower $`k^\ast`$, which drops terms and narrows $`\mathbb{1}^{(i)}`$. The factor $`1 + 10^{-5}`$ covers $`((1 + 2^{-21.5})e_{\rm c})^8`$. Hence $`\mathbb{E}\mathsf{g}_\lambda \le \mathsf{m}'_\beta`$, and $`\mathbb{E}\Psi`$ grows by the factor $`1 + \mathsf{m}'_\beta`$ at most, since $`\Psi \ge 1`$.
- *A signer $`j'`$ is corrupted.* Its values of the key come first, and no $`\mathsf{g}_\lambda`$ reads them yet. Then draw direction, $`u`$ and the sixteen radii of each attempt. If $`j'`$ lies in some $`H_0`$, they have their exact forms and are independent of the past, tallies included. Fix one such $`\lambda`$, its strings and a value of $`\tilde{c}`$. By Lemma 7 (a) and (b), read for a shifted $`\kappa`$ as [before Lemma 9′](pingo-adaptive.md#5-lemmas), the latent under $`\lambda`$ has at most $`e_{\rm c}`$ times the normal density, and the due score at most $`e_{\rm c}`$ times the masses $`\pi_1`$, which it has exactly in the three cases where it comes from $`\pi_1`$ alone. It takes the place of the first score of the pool. So the mean of $`\mathsf{g}_\lambda`$ does not grow. The triples of one attempt share the values drawn, and $`\Psi`$ is linear in their $`\mathsf{g}_\lambda`$. At most $`k^\ast`$ members of $`H_0`$ are corrupted, since $`T' \gt f`$.
- *A block completes.* A sound completion lies on the echoed label, which has triples. The game makes the draws in the definition of $`\mathsf{g}_\lambda`$, so $`\mathbb{E}(1 + G) \le 1 + \mathsf{g}_\lambda \le \Psi`$.

No other step moves $`\Psi`$, and at the end $`\Psi \ge 1 + G`$. For the second claim take $`G_{\rm far}`$ for $`G`$ and the sum of all $`\Psi - 1`$, which grows in the mean at openings only. $`\square`$

A product over the triples of one attempt would not serve, since shared radii can raise all its factors together. A release in Game 7 is hot, so $`\mathbb{1}^{(i)} = 1`$ for all $`i`$. Thus (S1) asks for $`G_{\rm far} \ge 1`$, and short of it $`\max_{i \le k}(\mathsf{r}^{(i)})^\beta \le 1 + G`$, so (S2) asks for $`\prod(1 + G) \gt X^\beta`$. Both are events of the history, and Markov's inequality gives $`\varepsilon'_{\rm far}`$ and $`\varepsilon'_X`$. The lemma reads extracted leaves, which are messages of the adversary with its database, and draws of the game, so it holds against [the shadow](quantum-lift.md#2-the-shadow).

*Game 8a.* Keep the stops. At a sound completion call an attempt *warm* if $`K \lt n_E`$ and neither its pick nor a rotation under the echoed tr is void. This reads no leaf. Game 8a is Game P but for warm attempts from their first use on, where it forgets the pool, keeps the total $`v'`$ and draws the values of $`H'`$ from $`\mathcal{R}^\circ`$. It aborts at the release of any other attempt. A release in Game 7 is warm. In the proof of Lemma 7 of the lifts each other triple of an attempt gives $`p`$ in both games, signers that are corrupted before the completion have equal masses, and the two cases of Lemma 10′ treat the triple that serves, with the true coin for $`E_\infty`$. Given veiled images and $`v'`$ the mass $`\mathcal{R}`$ is then $`\mathcal{R}^\circ`$ times a factor within $`1 \pm \varepsilon_1`$, normalised, so $`\Xi`$ has the moments of Lemma 9 (e). The stops read $`v'`$ and the scores of corrupted signers only. So a win with no stop has chance at most $`e_\ast e^{0.51Q_{\rm u}\alpha'\varepsilon^2}`$ times the power $`1 - 1/\alpha'`$ of its chance in Game 8a.

*Game 8b* differs from the first use on, as in section 4 of the database file. A member of $`H'`$ has one state that has opened. [Lemma 2 there](pingo-quantum-database.md#4-under-falls) compares the masses of nonce, latent and score of these states, with $`k_0`$ counting the corruptions before the completion too. All else that a corruption shows (direction, rank and the other radii, veils, other states, proofs under other seals, coins) comes from one program in both games, given these values, the rest and the total of the veils. So the lemma holds for each attempt, and on histories with no stop the ratios multiply to at most $`Xe_{\rm s}^{6Q_a}`$.

*The end.* Game 9 has no mixture. Its pick loop draws $`\mathbf{Z}`$ for each attempt at a sound completion, at $`e_{\rm s}^{(T' + 2)Q_a}`$ and $`Q_a2^{-368}`$ by Lemma 11. The sum $`\mathbf{Z}`$ serves a warm attempt from its first use on, while it is not spoiled. Corruptions before the completion go as in Game 7, other attempts take the pool, and spoiled ones the free distribution. The coins and weights of Game 8b read the parameter set, $`v'`$ and shown scores, and each is one exact sample. Drop (S1), (S2), the aborts of Game 10 and each stop that reads an extracted point, that of step 7 among them. At a closing $`\Delta`$ reads sent proofs and exposed seeds, and a due score reads a listed masked $`\kappa`$, so no step reads an answer. Gentle leads back to the true tables at $`x_{\rm ext}`$, and step 15 ends the proof.

Level and chain enter through Theorem C′ and Lemma 9′ (b) only, since no draw is heavy and the tail at 7.3 nats reads neither. Corollary 6 changes key generation after the closing, where it sets hidden cells under mask and reads no extracted point. $`\square`$

## 5. Numbers

Near its void point at $`D = 2^{32}`$, the bound of Theorem 2 in Game N stays under 1 up to $`Q = 2^{210.8}`$ at 17 of 25, and up to $`2^{203.4}`$ to $`2^{212.9}`$ on the ten parameter sets, against $`2^{212.6}`$ or more for Theorem 1 and at the raised pairs.<sup>[computed](../code/calc/variants/pingo_default_quantum.py)</sup> These figures are at the orders of Table 2 below, with $`n = 2^{104}`$, $`R_0 = 1`$, $`\eta_{\rm chk} = 1.05`$ and the advantages at zero. Near this point the term $`x_{\rm ext}^2`$ leads, and the factor $`X`$ meets it. [The search among challenges](quantum-lift.md#7-what-does-not-lift) inside $`\mathsf{Adv}_{\rm ST}`$ voids the full bounds sooner: that of Theorem 1 once $`DQ`$ approaches $`2^{225}`$, from roughly $`Q = 2^{193}`$ at this depth, and that of Theorem 2 once $`XDQ`$ does.<sup>estimated</sup>

The script takes far totals and $`X`$ as the database file does, with $`\varepsilon'_X`$ and $`\varepsilon'_{\rm far}`$ at $`e_\ast2^{-94}`$. The factor $`X`$ is the same in both games, at the count $`Q_a`$ of each.

| $`T`$ of $`N`$; $`T'`$ | with a database | $`\log_2X`$ | with none | raised pair | with none, there | terms with no call, $`\log_2`$ |
|-|-|-|-|-|-|-|
| 5 of 5; 3 | 0.64; 0.85 | 19.8 | 19.93; 20.13 | 1.48, 13 | 1.04; 1.26 | −91.5; −85.8 |
| 5 of 7; 3 | 0.39; 0.61 | 18.0 | 18.15; 18.36 | 1.56, 14 | 1.10; 1.31 | −91.5; −85.8 |
| 5 of 7; 5 | 0.44; 0.65 | 2.8 | 2.90; 3.11 | 0.96, 12 | 1.14; 1.36 | −91.0; −85.8 |
| 5 of 9; 3 | 0.45; 0.66 | 18.3 | 18.37; 18.57 | 1.61, 14 | 1.05; 1.27 | −91.5; −85.8 |
| 7 of 10; 4 | 0.50; 0.71 | 23.2 | 23.36; 23.56 | 2.21, 15 | 1.14; 1.36 | −91.2; −85.2 |
| 7 of 10; 7 | 0.52; 0.74 | 3.0 | 3.16; 3.37 | 1.21, 13 | 1.18; 1.39 | −90.6; −85.2 |
| 9 of 13; 7 | 0.86; 1.08 | 10.2 | 10.36; 10.57 | 1.83, 14 | 1.22; 1.44 | −90.6; −84.8 |
| 9 of 13; 9 | 0.55; 0.76 | 3.2 | 3.46; 3.67 | 1.42, 13 | 1.19; 1.40 | −90.3; −84.8 |
| 13 of 19; 13 | 0.72; 0.93 | 5.1 | 5.33; 5.54 | 1.81, 14 | 1.23; 1.45 | −89.9; −84.1 |
| 17 of 25; 17 | 0.76; 0.97 | 6.1 | 6.41; 6.62 | 2.18, 15 | 1.30; 1.51 | −89.5; −83.7 |

**Table 2.** Bits that the core loses on ramp keys at an advantage of $`2^{-192}`$, beside $`\log_2R\eta`$, at the caps and the best orders. A cell with a semicolon gives Game N and then Game C, the second with $`Q_l \le 2^{72}T'`$. A raised pair is a level and a chain, and the column after it gives the loss at this pair. The last column is for Theorem 2 at the specified pair of level and chain, beside $`R\eta`$.<sup>[computed](../code/calc/variants/pingo_default_quantum.py)</sup>

With a database Game N loses what the classical bound with no clone loses. In each column it loses 0.20 to 0.22 bit less than Game C. At $`Q_l = 2^{80}`$ Game C loses [up to 0.42 bit more](pingo-counts.md#1-the-model-and-the-theorems). Take $`n = 2^{104}`$, $`R_0 = 1`$ and $`\eta_{\rm chk} = 1.05`$, which is above [its bound](pingo-check-factor.md#1-the-theorem), and set the advantages to zero. At $`Q = 2^{128}`$ the terms in queries of Game N stay under $`2^{-87.0}`$ at $`D = 2^{32}`$ and $`2^{-55.0}`$ at $`D = 2^{64}`$ on all ten parameter sets, in both theorems. In Game C with $`R = N`$, $`m = 1`$ and $`e_{\rm K} = 0`$ they stay under $`2^{-53.7}`$ to $`2^{-51.9}`$ at $`D = 2^{64}`$. Theorem 2 keeps the sums and the priced sums of [Table 4 of the lifts](resets-lift-glaze.md#21-the-game-and-the-theorems), and its void points at $`D = 2^{64}`$.<sup>[computed](../code/calc/variants/pingo_default_quantum.py)</sup> [The signer's tries](pingo-counts.md#1-the-model-and-the-theorems) have their price inside $`\mathsf{Adv}_{\rm EUF}`$.

At $`R_0 = 1`$ the core of Theorem 2 in Game N is that of late binding alone. So [Table 1 of the database file](pingo-quantum-database.md) gives its margins at 17 of 25. With $`\eta_{\rm chk}`$ at its bound of 1.004 they are −4.8 and −6.1 bits at the depths $`2^{40}`$ and $`2^{64}`$, or +0.2 and −1.0 at the raised pair.<sup>[estimated](../code/calc/security/pingo-quantum-database.py)</sup>

## 6. Limits

1. The factor $`X`$ is a loss incurred by the proof: 3 to 6 bits on the parameter sets with $`T' = T`$, and 10 to 23 bits where signers take turns. It is not exploited by any attack we are aware of. The figures for $`X`$ are double-precision sums, with their scores shifted outward by the largest dither.
2. The counts are premises: none of $`Q_o`$, $`Q_a`$, $`Q_l`$, $`m`$ and $`e_{\rm K}`$ is counted anywhere in the code. Game N ends for all keys of the description at the first repeat of bytes or the first clone, after which Game C applies to the covered keys.
3. Raised pairs of level and chain are left unspecified, and test (G0) rejects them. An implementation that adopts such pairs must give them a form byte of their own, and must read level, chain and window by the rules in the first row and in the row on steps 2, 8 and 9 of [Table A of the database file](pingo-quantum-database.md#inputs-of-the-forms-on-paper).
4. After corruptions, the streams and draws of all past pools of the corrupted parties are in a solver's hands, and each query searches this list, which is the arrangement of [section 7 of the quantum file](pingo-quantum.md#7-what-the-solvers-cost).
5. Neither theorem covers open images or a bare commitment in key generation. The problem ST includes the two hash calls of FIPS 204.
