# Pingo against quantum queries, with little or no database

This file proves Pingo's bounds against quantum queries to the random oracle while making the solvers' quantum database rare or removing it. Theorem 1 is for static corruption, Theorem 2 for adaptive corruption in the late-binding form. In both, the random oracle can be accessed quantumly and keys come from key generation with no dealer; both reduce to the key problem $`\mathsf{Adv}_{\rm K}`$ and to ST. In the padded form of Theorem 1 the solvers are pointwise outside a branch of weight at most $`2^{-39}`$. That branch keeps a database of leaves and can also be removed. The solvers of Theorem 2 keep no database. The bound acquires a factor $`X`$, worth two to three bits when all signers are active, three to six under adaptive corruption, and about twenty when only $`f + 1`$ are active.

The solvers in [Pingo's quantum theorems](pingo-quantum.md#2-the-theorems) record the oracle's calls in a quantum database. We find the steps that need it, make it rare or remove it, and bound the cost of what survives. We build on that file (below, *the quantum file*), keeping its counts and its steps 0 to 15, and we use [the static proof](pingo.md) and [the adaptive proof](pingo-adaptive.md) besides. Letters defined in this file override those of the same name there.

In the quantum file the simulator tilts a draw: at the toss it puts a small extra mass on attempts where the cheaters' rotations favour them. To place that mass it must know the cheaters' directions behind their leaves, and for those it needs the database. A simulator adding no mass reads nothing. At a release, its error is a ratio that depends only on the total of coin and honest scores. The ratio is near 1 unless luck strongly favoured the cheaters. With the cheaters' leaves bound before the toss, the product of all ratios exceeds a factor $`X`$ only with small probability. A bound on the product's moments, used with Markov's inequality, makes this precise. The database enters the proof of that moment bound, but not the solver.

| | protocol | who holds a database | margin at depth $`2^{40}`$; $`2^{64}`$ | evidence |
|-|-|-|-|-|
| Theorem 1 of the quantum file | the plain form | both solvers of the core | +1.0; −0.2 if it is free, and −34; −59 [as a circuit](quantum-database.md#7-what-a-solver-pays), at the rate of the margins | proof |
| Theorem 1 (a) | the plain form | a branch of weight $`2^{-39}`$ or $`2^{-63}`$ | +0.8; −1.1 | proof |
| the same | the plain form | nobody | −1.5; −2.7, or +0.3; −0.9 at a level that takes 16% more attempts | proof |
| Theorem 2, under adaptive corruption | late binding alone, and by [a further theorem](pingo-default-quantum.md#1-games-and-theorems) the default form with no clone | nobody | −4.8; −6.1, or +0.2; −1.0 at a level that takes 17% more attempts | proof |
| Theorem 1 (c), with rewinding | a bare commitment in place of the pad | the rare branch | −0.5; −15.1, or −0.4; −3.6 with a time-out of an hour, on a clock that the game lacks | proof; attackers that are circuits in round 5 |

**Table 1.** The results on a ramp key at 17 of 25, for one run of key generation. Margins are in bits relative to a stock key, and section 5 gives their premises and the other rows. [Corollary 3 of the quantum file](pingo-quantum.md#6-with-no-database) takes 3 times the attempts on this row.<sup>[estimated](../code/calc/security/pingo-quantum-database.py)</sup>

*Words.* A party *falls* when it is corrupted adaptively.

## 1. What reads the database

| Points | Read by | Here |
|-|-|-|
| corrupt coins | the address of the toss | Small range, at $`f`$ cells for a query |
| corrupt contributions, behind a bare commitment | the fresh name kid (step 8) | taken back before the end |
| | the solver for $`\mathsf{Adv}_{\rm K}`$ | the honest part of the key serves |
| | the solver for ST | open images: nothing to read; else a database, or rewinding |
| leaves | stops that later steps drop | the analysis only |
| | heavy draws | rare, or none (Lemma 1) |
| | hot and cold attempts at a fall | not needed (Lemma 2) |

**Table 2.** Each use of an extracted point in the quantum file. Contributions travel under a pad, which the game reads with no database, so their three rows are for [a bare commitment](pingo-quantum.md#6-with-no-database).

## 2. A factor in place of the tilt

Other letters are those of [Lemmas 8 to 11 of the static proof](pingo.md#5-lemmas). Let $`\Upsilon_{\rm m}`$ be the part of $`\Upsilon`$ with $`K \lt n_E`$, so that $`\Upsilon_\infty = \Upsilon_{\rm m} + \Upsilon_1 + \Upsilon_2`$, and put $`\mathsf{r}(v) = \Upsilon_\infty(v)/\Upsilon_{\rm m}(v) \ge 1`$. It reads the row, $`h`$ and $`v`$ only. Fix a table of totals for each $`h`$, and call these totals *far*. (We take those at which a computed bound on $`\mathsf{r}`$ passes a cap.) Let $`v_{1/2} = \lfloor (v_0 + v_1)/2 \rfloor`$, and let $`\mathbb{1}_{\mathcal{W}}(v)`$ be 1 if $`v_0 - m^+ \le v \le v_{1/2}`$ or $`v_{1/2} \lt v \lt v_1 - m^-`$. It is 1 on $`\mathcal{W}`$, and each of its parts is monotone in one extreme. With $`\bar{m}^\pm`$ for $`m^\pm`$ and the worst $`h`$, put

```math
\begin{aligned}
\mathsf{m}_\beta &= (1 + 10^{-5})\,\mathbb{E}\sum_{v \text{ not far}} \Upsilon_{\rm m}(v)\,\big(\mathsf{r}(v)^\beta - 1\big)\,\mathbb{1}_{\mathcal{W}}(v), \qquad \varepsilon_X = e_\ast\,(1 + \mathsf{m}_\beta)^{Q_a}X^{-\beta}, \qquad e_\ast = (e_{\rm c}e_{\rm s})^{T'Q_a}, \\
\mathsf{w} &= (1 + 10^{-5})\,Q_a\,\mathbb{E}\sum_{v \text{ far}} (\Upsilon_1 + \Upsilon_2)(v)\,\mathbb{1}_{\mathcal{W}}(v), \qquad \varepsilon_{\rm far} = (1 + 10^{-5})\,e_\ast Q_a\,\mathbb{E}\sum_{v \text{ far}} \Upsilon_{\rm m}(v)\,\mathbb{1}_{\mathcal{W}}(v) .
\end{aligned}
```

*Game 8\** is Game 8 with $`Z^\ast = 1 + \mathsf{w}/Q_a`$ for $`Z`$, and with the *far lack* for the lack, which is $`(\Upsilon_1 + \Upsilon_2)\mathbb{1}_{\mathcal{W}}`$ on far totals and zero elsewhere. *Game 8°* is Game 8 with no lack and $`Z = 1`$.

**Lemma 1 (the factor).** For all $`X \ge 1`$, $`\beta \gt 0`$ and $`2 \le \alpha' \le 2^{28}`$, with $`F_1 = X e_\ast e^{0.51Q_s\alpha'\varepsilon^2}`$,

```math
\Pr\nolimits_7 \le \varepsilon_X + e^{\mathsf{w}}F_1\Pr\nolimits_{8^\ast}^{1 - 1/\alpha'}, \qquad \Pr\nolimits_7 \le \varepsilon_X + \varepsilon_{\rm far} + F_1\Pr\nolimits_{8^\circ}^{1 - 1/\alpha'} .
```

Lemma 11 holds for both games, with $`Z^\ast`$ in the mixture of the first and no heavy draw in the second.<sup>proof; figures [computed](../code/calc/variants/pingo_quantum_cut.py)</sup>

*Proof. The stops.* In Game 7 let $`\Phi`$ be the product of $`\mathsf{r}(v_H)`$ over the releases so far whose total is not far, and stop when $`\Phi \gt X`$. For the second bound stop also at a release with a far total. To price these stops, take a game that draws $`\tilde{c}`$, strings, images, values and $`v_H`$ as Game 8° does, with the case of $`K`$, and draws each release from its distribution in Game 7 given these. By the proof of Lemma 10 with no lack, a history of Game 7 has at most $`e_\ast`$ times its mass in this game. A release of Game 7 has $`K \lt n_E`$ and $`v_H \in \mathcal{W}`$. So $`\Phi`$ is at most the product over all attempts of $`\mathsf{r}(v_H)`$, taken where $`K \lt n_E`$, $`\mathbb{1}_{\mathcal{W}} = 1`$ and $`v_H`$ is not far, and of 1 elsewhere. Each such factor is fixed at the first opening, by draws that are fresh given the entries. By Lemma 8 (b), and $`p \le (1 + 2^{-21.5})p^\ast`$ for each cheater, its power $`\beta`$ has mean at most $`1 + \mathsf{m}_\beta`$ given the past. Markov's inequality gives $`\varepsilon_X`$, and a union over attempts gives $`\varepsilon_{\rm far}`$.

*The ratio.* Follow the proof of Lemma 10 on histories with no stop. The far lack has mean mass at most $`Z^\ast - 1`$. With no release nothing changes. At a release Lemma 9 (e) bounds Game 7 by $`\Upsilon_\infty(v_H)\,\mathcal{Q}\,\Xi`$, beside the factors for images. If $`v_H`$ is far, Game 8\* gives it at least $`\Upsilon_{\rm m}`$ plus the far lack, which is $`\Upsilon_\infty`$. Otherwise it gives at least $`\Upsilon_{\rm m} = \Upsilon_\infty/\mathsf{r}`$. So the ratio is at most $`Z^{\ast Q_a}e_\ast\,\Phi\prod\Xi`$ with $`\Phi \le X`$, and the composition lemma treats $`\Xi`$ as before.

*The programs.* A heavy draw takes tuples of a sign, values $`m_j`$, scores and a value $`e`$ outside $`[0, 256n_E)`$, with $`v_H`$ far, on the side of $`v_{1/2}`$ of its sign and inside the end of its sign. It first draws the pair of $`v_H`$ and $`\sum m_j`$ from convolutions, and then their parts. Steps 3 and 4 and the proof of Lemma 11 stay, and tuples with a score beyond $`30B`$ weigh no more than there. $`\square`$

When all totals are far, $`\Phi = 1`$ needs no stop. In this case the first bound is Lemma 10, with $`\mathsf{w}`$ close to $`Q_a(Z - 1)`$. With a higher cap, $`X`$ is traded against $`\mathsf{w}`$ or $`\varepsilon_{\rm far}`$ (Table 3). Being a comparison of draws of the game, the lemma holds against the shadow too.

## 3. Static corruption

Put $`x_{\rm sr} = 2\pi\sqrt{6fs\delta_0}\,(2\sqrt{fDQ} + fn)`$, $`x_{\rm id} = 2\sqrt{s\delta_0}`$ and

```math
\mathsf{ST}^+ = \Big(\sqrt{\mathsf{Adv}_{\rm ST} + \big(\pi\sqrt{2DQ} + 2\sqrt{2}\,n\big)^2(s + f)\delta_0} + 8s\sqrt{f\delta_0}\Big)^2 .
```

Both theorems below also hold at a higher level and a longer chain, if the coin is as [Theorem C](pingo-coin.md#6-the-theorem) asks ($`n_E \le 21`$ and a last case under $`2^{13}`$), the window keeps the room of 7.3 nats that Lemma 9 (c) asks, and $`\mathsf{w} \le 0.28`$. The script tests the first two for each level that we print, and $`\mathsf{w}`$ is at most 0.262 there. (V1) then also admits these printed levels, each on its row and with its chain, as [listed below](#inputs-of-the-forms-on-paper).

**Theorem 1.** For each table of far totals and all $`X`$ and $`\beta`$, Theorem 1 of the quantum file holds with $`x_{\rm sr}`$ for $`x_{\rm pad}`$, $`2^{-1000}`$ more in $`e_1`$, and

```math
\begin{aligned}
\varepsilon_{\rm core} &= Q_a2^{-350} + 2^{-2800} + \varepsilon_X + e^{\mathsf{w}}F_1\,e_{\rm s}^{(T'+2)Q_a}\big(\varepsilon_{\rm post} + P^\circ + \mathsf{w}P^\bullet\big)^{1 - 1/\alpha'}, \\
P^\circ &= \Big(\sqrt{\eta_{\rm K}(\mathsf{Adv}_{\rm K} + \mathsf{ST}^\diamond) + 2s\delta_0} + x_{\rm ext} + x_{\rm id}\Big)^2, \qquad P^\bullet = \Big(\sqrt{\eta_{\rm K}(\mathsf{Adv}^\bullet_{\rm K} + \mathsf{Adv}^\bullet_{\rm ST})} + x_{\rm ext}\Big)^2 .
\end{aligned}
```

It also holds with $`\varepsilon_{\rm far}`$ added to $`\varepsilon_X`$ and $`\mathsf{w}`$ read as 0. The solvers in $`P^\bullet`$ are those of the quantum file, with a database of the labels node and leaf, and of commit of key generation in cases (b) and (c). The solver for $`\mathsf{Adv}_{\rm K}`$ in $`P^\circ`$ is pointwise, and $`\mathsf{ST}^\diamond`$ is
- (a) $`\mathsf{Adv}_{\rm ST}`$ for a pointwise solver, with padded contributions as specified, and with open images also behind a bare commitment;
- (b) on masked sums behind a bare commitment, $`\mathsf{ST}^+`$, for a solver with a database of the label commit of key generation, which it measures $`f`$ times;
- (c) on the same form, $`\mathsf{ST}^\circ`$ of [the rewinding theorem](rime-wider-quantum.md), for solvers with no database that run round 5 again, against ST at the bound 762,000 (rung 3), with the counts, the premise and the limits of that file.<sup>proof</sup>

With all totals far and $`P^\bullet \le 1`$, case (a) is Corollary 3 of the quantum file without rule (W1).

Since case (c) rewinds round 5, it applies to attackers that run round 5 as a unitary circuit. Table 4 additionally gives the margins of case (c) under a time-out of one hour on each party's local clock, a rule that Table A states.

*Proof.* Steps 0 to 5 and 9 to 12 stand, with one addition for a bare commitment. Step 1 also logs the honest calls under commit of key generation at corrupt places, which Collide prices inside its term. So all honest runs read one opening behind each corrupt commitment. The others change as follows.

*Step 6, coins.* Add to each digest under coin a value $`g`$ of 2,048 bits that only the game reads. Take an input under toss in which all but at most $`f`$ fields hold a listed coin of their place. Read its private entry at sid, the symbols and the values $`g(\mathsf{did}, l, c_l)`$ of the other fields, for the did that the adversary has named. Nothing reads $`g`$ before that. So this is exact unless $`g`$ has a collision at one of $`N`$ places, which has chance under $`2^{-1000}`$ for coins of 64 bytes. Now let the use of Small range cover this label too, as in [step 8 of the lift for Rime](resets-lift-rime.md#3-steps-on-the-oracles-taken-once). A query reads at most $`f`$ cells, which gives $`x_{\rm sr}`$. A corrupt coin that passes (V3) has the listed digest, so the list behind sid fixes the address of the toss. The same use covers com and its pad, as in step 6 there.

*Steps 7 and 8.* The database holds no coins. Form $`\mathbf{F}'`$ and $`\mathbf{I}'`$ in step 6 of Lemma K from honest openings alone, and call the result $`(\pmb{\phi}_h, \mathbf{t}_h)`$ the *honest part* of the key. With open images it is the image of $`\mathbf{s}^\ast`$. It gives the last opening of $`M`$, and K4 and K6 hold with $`\mathbf{t}_h`$ for $`\mathbf{t}`$. For each value of the corrupt openings the map from the honest part to $`(\pmb{\phi}, \mathbf{t})`$ is a bijection, which shifts $`\mathbf{t}_h`$ by a known vector for each $`\pmb{\phi}_h`$. So the record keeps its mass. The game reads the corrupt openings off the list and $`\Pi`$, and behind a bare commitment it forms the record from extracted ones. With open images each piece has an honest holder, whose test (V8) a win needs, so the game takes the images of the pieces as they are held. In case (a) the database holds no contributions.

*Step 13.* Lemma 1 takes the place of Lemma 10. Its proof reads the window off extracted leaves, which are messages of the adversary with its database.

*Step 14, the split.* Draw the coins for heavy draws ahead. They are independent of all else, and one of the first $`Q_a`$ is heavy with chance at most $`\mathsf{w}`$. So the win has chance at most its chance given no heavy coin, plus $`\mathsf{w}`$ times its chance given one. A program draws the coins under either condition. The second game ends as in the quantum file, which gives $`P^\bullet`$. In the first, drop the aborts of Game 10, all stops that read an extracted leaf, and the stop of step 7 under node and leaf. The stops of steps 1 and 5 stay, and so does the abort for one list (step 3 of Lemma K). Let step 8 write also where the test of K5 fails, and write nothing where a corrupt opening is missing or malformed.

*The name is taken back.* Undo the two writes of step 8 in reverse order, by [Reprogram lists](quantum-lift.md#53-reprogramming) on labels outside the database: first the cells under pool and sigma that hold kid, a uniform draw of the game, and then the cell of the record. Each has mass at most $`\delta_0`$, which gives $`x_{\rm id}`$ and $`2s\delta_0`$. Honest runs now hash the record that they form in line 17 of key generation, seeds of groups that meet $`C`$ are plain calls on it, and the others stay symbols. Drop the abort at a missing or malformed opening, and behind a bare commitment the stop of step 7 under commit. Nobody reads an extracted point, so Gentle leads back to the true oracle at $`x_{\rm ext}`$.

*Step 15.* K7 holds for the honest part, since its proof asks only that $`\mathbf{F}'`$ is fixed before the hidden draws. Its solver reads no corrupt opening before it shows. In the game of $`\Pr'`$ the vector $`\mathbf{t}_h`$ is uniform and independent of all else. In case (a) the solver knows all other openings at $`\tau_{\rm K}`$, draws $`\pmb{\phi}_h`$ and plants $`\mathbf{t}`$. If one of them is malformed, no run certifies, and it draws $`\mathbf{t}_h`$ itself. Case (b) is [the extraction for Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates), with (V7) for (V5). For (c) let the window run from $`\tau_{\rm K}`$ to the next request of round 5 to an honest run on the name, and let O say that it passes (V7). A run that gets this request before $`\tau_{\rm K}`$ fails, short of the stop of step 5, and a run that fails certifies nothing. The run that passes must certify, so its record holds the key. The marks are the digests at corrupt places in the one list of round 4. So Lemmas 1 to 3 there apply with $`r = \mathbf{t}_h`$. All honest calls in the window count among its kept calls. With one run of each party they are the $`N`$ calls of (V7), and no loop needs a cut. $`\square`$

## 4. Under falls

Whenever a signer is corrupted adaptively, the adaptive proof reads the window to decide which attempts may still be released and which may not. The proof here hands that decision to a coin instead. For the attempt the simulator holds one sum $`\mathbf{Z}`$ and uses it to explain each fallen signer. With probability slightly less than 1 it keeps this explanation. If not, it abandons the sum and draws the signer's values so that the mixture of the two cases is the true distribution.

Other letters are those of [sections 5 and 6 of the adaptive proof](pingo-adaptive.md#5-lemmas), but we write $`k^\ast`$ for its bound $`\ell`$ on the falls in $`H_0`$, and $`s_0`$ for its move $`s`$. Put $`\tilde{\pi}(n) = \pi_1(n)e^{\delta n}`$, which sums to 1. Let $`1/\mathsf{r}_h(u)`$ be the chance that $`h`$ draws from $`\tilde{\pi}`$ have a sum $`n`$ with $`0 \le u - n \lt 256n_E`$. This is the ratio of section 2 for a coin with exact geometric masses. For a tuple $`(e, n_{(1)}, \dots, n_{(h_0)})`$ with total $`v`$ put $`u_i = v - n_{(1)} - \dots - n_{(i)}`$ and $`\mathsf{r}^{(i)} = \mathsf{r}_{h_0 - i}(u_i)`$. Fix tables of far totals as before. Let $`\mathbb{1}^{(i)}`$ be 1 if $`K \lt n_E`$ and either $`u_i \le v_{1/2}`$ and $`v \ge v_0 - m^+ - k^\ast s_0`$, or $`u_i \gt v_{1/2}`$ and $`v \lt v_1 - m^- + k^\ast s_0`$. For tuples from the coin and $`\pi_1`$, with $`\bar{m}^\pm`$ and the worst $`f'`$, put

```math
\mathsf{m}'_\beta = (1 + 10^{-5})\sum_{i \le k^\ast}\mathbb{E}\big[\big((\mathsf{r}^{(i)})^\beta - 1\big)\mathbb{1}^{(i)};\ u_i \text{ not far}\big], \qquad \varepsilon'_{\rm far} = (1 + 10^{-5})\,e_\ast Q_a\sum_{i \le k^\ast}\Pr\big[\mathbb{1}^{(i)} = 1,\ u_i \text{ far}\big],
```

and let $`\varepsilon'_X`$ read $`\mathsf{m}'_\beta`$. With $`K \lt n_E`$ the value $`u_i`$ has mass at most $`(1 + \varepsilon)(1 - \rho_0)\rho_0^{u_i}/\mathsf{r}^{(i)}`$, independently of the first $`i`$ scores, which is what the script sums.

An attempt is *warm* if $`K \lt n_E`$ and neither its pick nor one of its rotations is void. This reads no leaf. Its *first use* is defined as for a hot attempt. Let it come after $`k_0`$ falls in $`H_0`$, with the set $`H'`$ and the total $`v'`$, and put $`b_i = \mathsf{r}^{(k_0)}/\mathsf{r}^{(k_0 + i)}`$ and $`a_i = \min(1, b_1, \dots, b_i)`$. The *free distribution* of nonce, latent and score of one signer is its factor in $`\mathcal{Q}^+`$, normalised over $`\mathbb{Z}^{2816}`$. Two games draw plain strings and the tuple from the coin and $`\pi_1`$, treat attempts that are not warm as cold ones, and differ from the first use on.
- *Game 8a* draws all values of $`H'`$ from $`\mathcal{R}^\circ`$, which is $`\mathcal{Q}^+`$ given $`0 \le v' - n_{H'} \lt 256n_E`$.
- *Game 8b* draws them from $`\mathcal{Q}^+`$. At fall number $`i`$ in $`H'`$ before a release, it keeps the values of the fallen signer with chance $`a_i/a_{i-1}`$. Otherwise the attempt is *spoiled*. At this and each later fall of a spoiled attempt it draws $`n`$ with weight $`\tilde{\pi}(n)(b_i - a_i)`$, and latent and nonce from the free distribution given $`n`$. It aborts at the release of a spoiled attempt.

**Lemma 2 (spoiling).** For one attempt, the mass of a history in Game 8a is at most $`e_{\rm s}^6`$ times its mass in Game 8b if it holds no release, and at most $`e_{\rm s}^2\max_{i \le k}\mathsf{r}^{(i)}`$ times if it holds a release after $`k`$ falls in $`H_0`$.<sup>proof; [computed on a toy](../code/calc/variants/pingo_quantum_cut.py) with no fall after a release</sup>

*Proof.* One member of $`H'`$ never falls. Sum over its nonce, given its latent and all other values. By Rime's Lemma 3 (a), as in Lemma 7 (d), this sum is constant within $`1 \pm 2^{-110}`$. So under $`\mathcal{Q}^+`$ the values of the others, with its latent and score, have masses within $`e_{\rm s}^{\pm 2}`$ of the product of free ones, in which each score has the masses $`\tilde{\pi}`$ up to $`2^{-1000}`$, by Poisson summation. Write $`\mathsf{f}_i`$ for the free mass of the first $`i`$ fallen signers. In Game 8a they have mass at most $`e_{\rm s}^4\mathsf{f}_ib_i`$. The mean of $`b_i`$ over $`n`$ from $`\tilde{\pi}`$ is $`b_{i-1}`$. In Game 8b the part that is not spoiled has the mass of $`\mathcal{Q}^+`$ times $`a_i`$, which is at least $`e_{\rm s}^{-2}\mathsf{f}_ia_i`$. Let the spoiled part have at least $`e_{\rm s}^{-2}\mathsf{f}_{i-1}(b_{i-1} - a_{i-1})`$ before fall $`i`$. The fall adds at least $`e_{\rm s}^{-2}\mathsf{f}_{i-1}\mathbb{E}(a_{i-1} - a_i)`$, and the sum is $`e_{\rm s}^{-2}\mathsf{f}_{i-1}\mathbb{E}(b_i - a_i)`$, where the mean is the normaliser of the spoiled draw. So this part has at least $`e_{\rm s}^{-2}\mathsf{f}_i(b_i - a_i)`$ after it, and the two parts add to $`e_{\rm s}^{-2}\mathsf{f}_ib_i`$.

With a release, all that shows, later falls included, has at most $`e_{\rm s}^2\mathsf{r}^{(k_0)}`$ times its mass under $`\mathcal{Q}^+`$ in Game 8a, and $`a_{k - k_0}`$ times this mass in Game 8b. The quotient $`\mathsf{r}^{(k_0)}/a_{k - k_0}`$ is the largest $`\mathsf{r}^{(i)}`$ for $`k_0 \le i \le k`$. Veils are uniform with the same totals in both games. $`\square`$

**Theorem 2.** Take the late-binding form, with padded contributions on masked sums. For all tables of far totals, $`X`$ and $`\beta`$, Theorem 2 of the quantum file holds with $`x_{\rm sr}`$ for $`x_{\rm pad}`$, $`2^{-1000}`$ more in $`e'_1`$, and

```math
\varepsilon_{\rm core} = \varepsilon' + \varepsilon'_X + \varepsilon'_{\rm far} + e_\ast e^{0.51(Q_s + fQ_o)\alpha'\varepsilon^2}\Big(Xe_{\rm s}^{(T'+8)Q_a}\big(Q_a2^{-368} + \big(\sqrt{\eta_{\rm K}(\mathsf{Adv}_{\rm K} + \mathsf{Adv}_{\rm ST})} + x_{\rm ext}\big)^2\big)\Big)^{1 - 1/\alpha'},
```

where $`\varepsilon'`$ sums $`2^{-2800}`$ and the terms of $`\varepsilon'_{\rm mid}`$ that read no call. No solver holds a database.<sup>proof, on the games of the adaptive file</sup>

*Proof. Coins and contributions.* A viable name has $`N - f`$ places or more with listed coins, so step 6 above fixes the address of the toss at the numbering. At the time $`\tau_2`$ of [the lemma on keys](pingo-adaptive-keys.md#3-proof-names-failed-checks-and-lists) a place outside $`L`$ holds the com of a fallen party, whose pad the game has set, or a digest whose pad lies in $`\Pi`$. So the record is known at $`\tau_2`$ and keeps its mass, in all three cases of K4, and the solver for ST plants $`\mathbf{t}`$ as there. The database holds nodes and leaves only.

*The stops.* In Game 7 list the due scores by the falls before the release, and then by places. Stop at a release after $`k`$ falls if some $`u_i`$ with $`i \le k`$ is far, or if the product over releases of $`\max_{i \le k}\mathsf{r}^{(i)}`$ passes $`X`$. Price these stops as in Lemma 1, in a game that draws the whole tuple at $`\tau_1`$, from the coin and $`\pi_1`$, and treats each fall before a release as Game 8 does for a cold attempt. At a release it gives out the remaining scores by places, draws their latents, and takes the remaining nonces and veils from their distribution in Game 7 given these and all that has shown. The case with no first use in the proof of Lemma 10′ gives the factor $`e_\ast`$. A release is hot, so each $`\mathbb{1}^{(i)}`$ is 1, and $`\max_i y_i^\beta - 1 \le \sum_i(y_i^\beta - 1)`$ for $`y_i \ge 1`$.

*The games.* Keep these stops. The proof of Lemma 10′, with warm for hot and the true coin for $`E_\infty`$, leads to Game 8a. Given veiled images and $`v'`$ the true mass is $`\mathcal{R}^\circ`$ times a factor within $`1 \pm \varepsilon_1`$, normalised, so $`\Xi`$ has the moments of Lemma 9 (e) under $`\mathcal{R}^\circ`$. A release in Game 7 is warm. Lemma 2 leads to Game 8b at $`Xe_{\rm s}^{6Q_a}`$. Game 9 of the adaptive proof, with no mixture, draws $`\mathcal{Q}^+`$ one corruption at a time from $`\mathbf{Z}`$. The coins and weights of Game 8b read the row, $`v'`$ and shown scores, and each is one exact sample. Then drop all stops that read an extracted leaf, that of step 7 among them. Nobody reads an extracted point, and Gentle leads back to the true tables at $`x_{\rm ext}`$. $`\square`$

The plain form is handled by multiplying Theorem 1 by [the guess of the corrupt set](pingo-adaptive.md#2-the-game).

## 5. Numbers

| Key; $`T`$ of $`N`$; $`T'`$ | tilt | $`\mathsf{w} = 2^{-39}`$; $`2^{-63}`$ | no database: static; under falls | one bit, static: level, chain, attempts, kB sent; received | printed row |
|-|-|-|-|-|-|
| ramp; 5 of 5; 3 | 0.35 | 5.3; 14.3 | 18.8; 19.8 | 1.48, 13, 4.5, 12.7; 17 | 1.07, 12, 3.0, 9.5; 14 |
| ramp; 5 of 7; 5 | 0.19 | 0.20; 0.55 | 2.3; 2.8 | 0.96, 12, 2.7, 14.6; 21 | 0.90, 12, 2.5, 14.1; 21 |
| ramp; 7 of 10; 4 | 0.27 | 10.0; 19.9 | 23.0; 23.2 | 2.21, 15, 9.5, 22.3; 31 | 1.60, 14, 5.2, 13.7; 22 |
| ramp; 7 of 10; 7 | 0.22 | 0.25; 0.56 | 2.1; 3.0 | 1.21, 13, 3.5, 17.3; 31 | 1.15, 12, 3.3, 16.6; 30 |
| ramp; 9 of 13; 7 | 0.32 | 1.2; 4.0 | 7.4; 10.2 | 1.83, 14, 6.5, 22.1; 39 | 1.54, 13, 4.9, 17.7; 35 |
| ramp; 9 of 13; 9 | 0.21 | 0.25; 0.63 | 2.0; 3.2 | 1.42, 13, 4.3, 20.4; 42 | 1.35, 13, 4.0, 19.4; 41 |
| ramp; 13 of 19; 13 | 0.28 | 0.35; 0.92 | 2.5; 5.1 | 1.80, 14, 6.4, 28.5; 66 | 1.69, 14, 5.7, 26.1; 64 |
| ramp; 17 of 25; 17 | 0.28 | 0.37; 1.04 | 2.8; 6.1 | 2.17, 15, 9.4, 40.6; 96 | 2.02, 15, 8.1, 35.7; 91 |
| stock; 5 of 5; 3 | 0.32 | 5.3; 14.5 | 18.8; 19.2 | 2.38, 16, 11.5, 28.3; 33 | 1.73, 14, 6.0, 16.4; 21 |
| four sets; 5 of 5; 3 | 0.35 | 5.4; 14.4 | 18.8; 19.5 | 1.84, 14, 6.6, 19.0; 23 | 1.34, 13, 4.0, 13.0; 16 |
| covering; 7 of 10; 7 | 0.28 | 0.31; 0.66 | 2.2; 3.3 | 2.24, 15, 10.2, 43.6; 63 | 2.12, 15, 9.1, 39.5; 56 |
| covering; 9 of 13; 9 | 0.38 | 0.43; 0.91 | 2.5; 4.0 | 3.03, 18, 24.1, 95.1; 134 | 2.86, 17, 20.3, 81.9; 120 |

**Table 3.** $`\log_2 X`$ at the printed level, rounded up, in place of the tilt's $`Q_a(Z - 1)/\ln 2`$, for $`\varepsilon_X = 2^{-94}`$ and, with no database, $`\varepsilon_{\rm far} = 2^{-94}`$, both up to the factor $`e_\ast \lt 1.002`$. The fifth column is the least level at which $`\log_2 X \le 1`$ with no database. Under falls this level is the same, or 0.01 higher at thirteen and seventeen signers, and the bytes leave out the added rules. The script prints all sixteen rows.<sup>[computed](../code/calc/variants/pingo_quantum_cut.py)</sup>

With all signers active, $`f + 1`$ honest scores face $`f`$ cheaters and the factor is small. When the active signers are only $`f + 1`$, the honest scores shrink to one. A deviation whose probability over all attempts is $`2^{-94}`$ then moves the window four to five standard deviations past that score. These rows need the higher level, at 1.5 to 2 times the attempts. On them Corollary 3 of the quantum file needs 1.9 to 3.0 times the attempts. The two stops add $`2^{-93}`$ to an online error near $`2^{-90}`$. Replacing this figure by $`2^{-64}`$ gives a factor of 0.9 bit at 17 of 25 and of 7.9 to 11.3 bits at $`T' = f + 1`$.<sup>[computed](../code/calc/variants/pingo_quantum_cut.py)</sup>

We now bound the cost of the database that remains. If the solvers of a branch of weight $`\mathsf{w}`$ are $`\mathsf{c}`$ times as expensive, the branch adds $`\log_2(1 + \mathsf{w}\mathsf{c})`$ bits. At the two depths $`\mathsf{c}`$ is $`2^{34.8}`$ and $`2^{58.8}`$, the gap between the two pairs of margins in the first row of Table 1, under the following conditions:

- [in circuits](rime-wider-quantum.md#5-what-the-database-costs);
- at the rate of the margins, a rate that [covers entries of up to 79,000 bits](quantum-database.md#7-what-a-solver-pays) (a leaf has about 4 kB of input);
- with sponge states kept.

With these values the two weights of Table 3 add 0.1 bit, counting the cost of the search among challenges.<sup>[computed](../code/calc/variants/pingo_quantum_cut.py)</sup> In a memory with quantum addresses, each heavy draw adds 17 passes over the memory, one at each level of a path. At both depths the weight $`2^{-39}`$ covers them. In case (b) the database has full weight and is accounted for in that section, with inputs of about the same length. For 17 of 25, $`Q = 2^{128}`$ and $`D \ge 2^{32}`$, the new query terms of cases (a) and (b) are 70 bits or more below the leading ones.<sup>[computed](../code/calc/variants/pingo_quantum_cut.py)</sup> If the classical queries of the window are counted in $`Q`$ and $`D`$, the terms of (c) are as small for up to 33 games, with the remainder $`9^{-L}`$ treated separately. With $`n = 2^{104}`$, with depths $`D = 2^{32}`$, $`2^{64}`$ and $`2^{96}`$, and with $`L = 23`$, 13 and 3, these terms are $`2^{-166}`$, $`2^{-158}`$ and $`2^{-143}`$. The leading terms there are $`2^{-88}`$, $`2^{-56}`$ and $`2^{-24}`$. At these settings the remainder is 14.5 to 15.1 bits above the leading terms and about ten bits below the search among challenges at [the price of the margins](counted-premises.md#5-searches-and-calls), $`4DQ2^{-225.3}`$, which passes 1 at $`D = 2^{96}`$. It is 7.9 to 8.5 bits below the estimate in Table 2 of the quantum file.<sup>[computed](../code/calc/terms/pingo_helpers.py)</sup> Choosing $`L = 31`$, 21 and 11 puts it at least 8 bits below the leading terms, and the gaps become 73.5, 90.0 and 105.8 bits. If $`2^{54}`$ kept layers are counted separately from $`D`$, the term at $`D = 2^{32}`$ is $`2^{-153}`$, 65 bits below the leading one.<sup>[computed](../code/calc/variants/pingo_quantum_rewind.py)</sup>

| $`\mathsf{ST}^\diamond`$, and how it is priced | rare database for leaves | none |
|-|-|-|
| (a), as specified | +0.8; −1.1 | −1.5; −2.7 |
| (b), quantum addresses, kept sponge states | −0.2; −1.2 | −2.5; −2.9 |
| the same, with ST alone at the lower exponent | −5.0; −3.9 | −7.4; −5.6 |
| (b), in [a circuit](quantum-database.md#7-what-a-solver-pays): whole inputs, kept states | −16.5; −39.0 and −28.1; −50.8 | −18.9; −40.7 and −30.5; −52.5 |
| (c), all queries priced | −0.5; −15.1 | −2.9; −16.8 |
| (c), each party takes round 5 only within an hour after it opens, on a clock of its own that the adversary cannot move (Table A; not specified) | −0.4; −3.6 | −2.7; −5.3 |

**Table 4.** Margins of Theorem 1 on a ramp key at 17 of 25 and the printed level, at the depths $`2^{40}`$ and $`2^{64}`$, rounded to nearest, by the programs and prices of [the margins](../security/margins.md#quantum-queries). Cases (b) and (c) are priced as in [Table 2 for the ramp](rime-wider-quantum.md#6-margins), for one run of each party. Stock pieces at 5 of 5 give −5.5; −14.6 with the rare database, and −1.1; −1.1 with none at the level 2.38. Theorem 2 gives −0.2; −1.5 and +0.5; −0.7 at levels 0.1 and 0.2 above the printed one, with a chain of 16.<sup>[estimated](../code/calc/security/pingo-quantum-database.py)</sup>

## Inputs of the forms on paper

The proofs above change games but leave the protocol steps alone, apart from two rules that appear in no specification: raised pairs of level and chain, and the hour of case (c). Raised pairs fail test (G0) of [the specification](../specs/pingo.md). Table A is drawn up under [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). Its rows are the differences from [Tables A and B on keys](pingo-keys.md#2-key-generation), from steps 1 to 9 of the static proof and, under falls, from [the tables of the late-binding form](pingo-adaptive.md#4-the-rules). The other lines are kept with their tests, those of a bare commitment among them.

*Listed pairs.* Each line of [Table 3 on keys](pingo-keys.md#6-the-rows) has one list of pairs $`(\Lambda, n_E)`$ for both forms. It holds the pair of Table 5 of the static proof, the raised pair of Table 3 of the adaptive proof, the pair of Corollary 3 of the quantum file, and the pair in the fifth column of Table 3 above. On the four lines that this column omits the pair is 1.56, 14 and 1.61, 14 (ramp with $`T' = 3`$, at 5 of 7 and 5 of 9), 2.09, 15 (Fano plane) and 2.53, 16 (affine plane). On the lines that Table 5 of the quantum file omits the pair of its Corollary 3 is 1.81, 14 and 1.40, 13 (5 of 7, $`T' = 3`$ and 5), 1.86, 14 (5 of 9), 2.39, 16 (9 of 13, $`T' = 7`$), 2.75, 17 (stock pieces), 2.42, 16 and 2.92, 17 (the two planes), and none on the covering at 9 of 13. The list also holds 1.81, 14 at 13 of 19, and 2.12, 16; 2.18, 15; 2.22, 16 at 17 of 25. These are 56 pairs, and each meets the three premises of section 3 with no tie in the rounding for the last case of $`K`$. Eleven raised pairs keep the printed chain. The proofs read the three premises alone, and the third holds for each table of far totals.<sup>[computed](../code/calc/variants/quantum_pingo_inputs.py)</sup>

**Table A.** Raised pairs, and the hour of case (c). A restart drops a run with its time.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| round 1 | level and chain | picked | in (V1), as one pair from the list of this line; that both are higher than printed is no test; did hashes them, so a raised pair takes no new version; the list serves the plain form and version 16, and a key under the bytes 2 or 3 of the specification keeps (G0) |
| | opening | as the base | but the late-binding form takes masked sums with each pair that this list adds, since Theorem 2 is for masked sums ([rule A5](pingo-adaptive.md#4-the-rules)) |
| | leave to start a run | trusted | the caller, which counts runs on disk; the rows of Table 4 count one run of each party, and for (c) the host takes no step of another run or under another key from its opening until its run ends |
| | none | formed | the form of rounds 3 to 5 (padded, bare, or bare with the hour), by the party's code as in the base; no request names it or waives the hour |
| step 19, each start, a verifier | description | tested | (V1) with this list, but for the own keys |
| steps 2, 8, 9 of signing | none | formed | $`v_0`$, $`v_1`$, $`n_E`$ and the last case of $`K`$, all from the pair in the store of kid, and none from a table of the line or a request; the coordinator takes the window from the description, and a false one only spends blocks |
| round 4, with the hour | the time | trusted | the host's clock, read in one act with the opening and before it leaves; the run keeps it in memory, and no later message sets it again |
| round 5, with the hour | the time | trusted; tested | the same clock, read once the whole request is in and in the act that takes the run; at most an hour after the first reading, or the run ends; so all openings and their relay must fit into this hour |
| round 5, case (c) | $`N`$ openings | as the base | (V7), at the own place too; each refusal ends the run, also for a field or a length |
| both readings | the clock | trusted | at one party or more that runs the form with the hour and stays honest, it runs at the true rate, also while the host sleeps, and no message sets it; bare rounds send the same bytes with and without the hour, so no test shows the form of another party |

*Free and picked fields.* Line, form and pair are fixed before the game, as the row is in Game 0 on keys. If the adversary may pick among listed pairs, or among the versions of a build, their bounds add. Of the steps, only the engine and the window read the pair. With the hour, let O also fail if no request has come an hour after $`\tau_{\rm K}`$, or once an honest run on the name ends with no request (a timeout, a restart), since it then certifies nothing. This second end holds for the bare form with no hour too. A win needs each honest run to take round 5 after $`\tau_{\rm K}`$, and each has first read its clock by then. So one clock as in Table A caps the window at an hour.<sup>proof, on the premise of Table A</sup>

[A toy](../code/calc/variants/quantum_pingo_inputs.py) tests the rules of Table A by running the moves of Table 5 at real sizes. Each move succeeded when its rule was dropped, and no move succeeded with all the rules in place. Within the toy, ML-KEM, ML-DSA-87 and the engine are ideal, its integer programs run in floating point, and a counter keeps time. Its plain form uses the relation of the late-binding form, all queries are classical, and no key has more than ten parties.

**Table 5.** Moves beside at most $`f`$ cheaters. Each play worked with the rule of its row dropped.<sup>[measured](../code/calc/variants/quantum_pingo_inputs.py)</sup>

| Rule dropped | What showed or passed |
|-|-|
| a pair of the own line; one pair (a raised level on the printed chain); both (a higher level with a longer chain) | a certified key with a computed lack of $`2^{-59}`$ to $`2^{-16}`$ per attempt, where printed pairs keep about $`2^{-74}`$ |
| the list in round 1; at a start; at a verifier | honest parties made no key; loaded none; the verifier refused it |
| the window from the pair | the locks opened on a total under the window |
| the hour; no form and no time in a request; a true clock, and the hour at its party (premises) | a key was certified after round 5 had waited two hours |
| the first reading at the opening; set once; the second on the whole request | the same |
| a refusal ends the run | a key was certified after a refused request of round 5 |

Taken from the printed pair, the last case of $`K`$ leaves under 7.3 nats at 20 of the 40 raised pairs.<sup>[computed](../code/calc/variants/quantum_pingo_inputs.py)</sup>

## 6. Limits and credit

1. *Savings from the pad.* On masked sums, the corrupt contributions must be known to the solver for ST before the last honest one is revealed. Behind a bare commitment we are not aware of any solver that runs the adversary once and keeps no database at full weight, and [a floor for one class of simulators](extraction-cost.md#3-many-steps) is proved (Theorem 1 there). Rewinding asks that round 5 runs as a unitary circuit.
2. *No rare branch under falls.* The scores of signers falling before the completion can be fixed by a heavy draw. Later scores must agree with the sum $`\mathbf{Z}`$. Drawing them conditioned on a rare event would move the distribution of $`\mathbf{Z}`$ by an amount depending on the key. Theorem 2 stops at far totals for this reason. Each fall can then spoil an attempt, multiplying the mean cost by at most $`k^\ast + 1`$.
3. *Forms on paper.* The late-binding form has been built only [in combination with the rules for copies](glaze-bound-late.md), and [a further file](pingo-default-quantum.md) proves Theorem 2 in that setting, both with clones and without. Rule (W1) is not needed.
4. *The factor as a loss of the proof.* No attack that exploits it has come to our attention. Its figures are sums computed in double precision, each score pushed outward by the largest dither.
5. *Other designs.* [The quantum sketch for Robust Pingo](pingo-quantum.md#8-robust-pingo-and-glaze) tilts a draw in the same way, and whether a factor can replace the tilt there is open. In [the joined form of Glaze](glaze-joined-quantum.md#7-a-factor-in-place-of-the-tilt), which has rows of its own, the lemma is proved with two changes and the factor is computed.

All other limits of the quantum file remain.

None of this file is formalised in Lean.

Rényi divergence is converted to approximate privacy by bounding a product of likelihood ratios by its moments and truncating at a small probability, as in the moments accountant of [Abadi et al., 2016](../references.md#abadi16) (Theorem 2). [Mironov, 2017](https://arxiv.org/abs/1702.07476) states the conversion for Rényi divergence (Proposition 3). The two cases of Game 8b correspond to the two cases of a maximal coupling, applied one fall at a time. The honest part of the key and $`\mathsf{ST}^+`$ come from [the quantum proof for the ramp](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates).
