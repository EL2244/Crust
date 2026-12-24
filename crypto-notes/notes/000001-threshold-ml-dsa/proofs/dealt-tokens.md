# Dealt tokens beside cheaters

[The lower bound on dealt tokens](../ideas/walls/dealt-tokens.md) and [the list of lower bounds](lower-bounds/README.md) rest on the model, Lemma 0 and Theorems 1 to 5 given in this file. Readers should first know [local nonces](../ideas/walls/local-nonces.md) and [its proof](lower-bounds/reject-gauss.md), since what follows builds on both.

## The problem and the answer

With local rejection, every signer tests its response with a private coin, and the overall pass rate is the product of the individual rates. A dealer can correlate the coins of different signers. For most joint outcomes of the coins, many signers have to be in a rare state together, and a dealer that excludes those outcomes saves attempts. In honest play, the holder of one secret *token* may keep the tail that a plain test cuts. At $`T = 9`$, 13 and 17 this reduces the attempts needed from 75, 1,900 and 84,000 to 47, 620 and 11,600. Dealing thresholds in fine bands gets them to 31, 220 and 1,700.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> These counts assume shifts of a single length and take the error of one response conditioned on the states and tokens of the remaining $`T - 1`$ parties. [The bound's file](lower-bounds/reject-gauss.md) gets 49, 660 and 12,600 by taking the worst of 200 real challenges and using the exact error. The question here is what such tokens are worth when some signers cheat.

The results are the following.

- Theorem 1: if every signer but one is corrupt, the bound for local tests is no lower with tokens. The theorem covers all tokens whose distribution reads no signer's state, since a cheater can keep each time its token says drop.
- Theorem 2: tokens visible to their holders gain little if several signers are honest. The strategy of a cheater that reads its token is to keep exactly when the rule says drop. For 17 signers, eight of them cheating, the bound stays within a factor of about 1.4 of own coins. If only a masked sum of responses is shown (Theorem 4), the gain from tokens over the tables of the ramp's rows is capped at a factor of 1.2 to 1.7.
- Theorem 3: a token hidden inside a secure computation helps only to a limited degree. Among $`T`$ signers with $`f`$ cheaters and $`h = T - f`$ honest ones, every test on free inputs still costs what $`f + \sqrt{h}`$ signers cost. For checked inputs, [the bound for checked inputs](lower-bounds/reject-checked.md) keeps its $`\sqrt{T}`$ under every dealing (section 1).
- Theorem 5: tokens can gain when every signer proves its bit. With proved bits and only one honest signer, the bound is 10, 32 and 101 attempts at $`T = 9`$, 13 and 17, much lower than the dealt bands above.

Static corruption is assumed, with responses distributed as in the Gaussian model of [the bound for local tests](lower-bounds/reject-gauss.md). The dealer may be anyone, and a dealt list of tokens may have any joint distribution that reads public data but no state. The proofs repeat the steps of that bound and of [the bound for checked inputs](lower-bounds/reject-checked.md), and reduce to those two files.

The table lists approximate logarithms of the number of attempts, for a shift of $`\nu`$ deviations and a slope $`L`$.

| What joins the tests | $`\ln`$ attempts | At $`T = 17`$, $`f = 8`$, open responses: at least; enough |
|-|-|-|
| nothing: own coins | $`L\nu T`$ | 60,000; 121,000 |
| tokens that holders see, any dealing that reads no state | $`\ln\sum_{i \le f+1}\binom{T}{i}(e^{L\nu} - 1)^i`$ | 43,000; 121,000 |
| a coin that nobody sees, on inputs that are only capped | $`L\nu(f + \sqrt{h})`$ | 1,360; 2,120 |
| the same coin on checked inputs (Glaze's test) | $`L\nu\sqrt{T}`$ | 15; 18 |

*The figures come from the Gaussian model of the bound at the reference widths, with an error of $`2^{-64}`$. Every one of the 17 signers is assumed to hold a hard key part, which is the heuristic of section 1. The four rows take their lower bounds, in order, from [the bound for local tests](lower-bounds/reject-gauss.md#local-tests-need-no-free-inputs), Theorems 2 and 3 of this file (proof), and [the bound for checked inputs](lower-bounds/reject-checked.md). The second figures give our best rules, [computed](../code/calc/bounds/dealt-tokens.py) for shifts of one length. The first three rows bear the error of nine responses.*

At $`f = T - 1`$ the first three rows meet at 66, 1,500 and 60,000.

## 1. The model

Keep conditions 1, 2, 3 and 7 of [the bound](lower-bounds/reject-gauss.md#the-model), with its $`K`$, $`L`$, $`x`$, $`\Gamma`$, $`\kappa`$ and $`U_j`$.

- **Tokens.** A list $`d = (d_1, \dots, d_T)`$ has any joint distribution, which may read the public data and no state. Party $`j`$ keeps with chance $`a_j(\mathsf{pub}, \mathsf{st}_j, d_j)`$, on coins of its own. An attempt passes if all keep, and a pass shows each response.
- **Cheaters.** A corrupt party sees its state and token and sends any bit. It needs no other power: states may be bound before the challenge.
- **Key-free proof beside $`f`$ cheaters.** For each set $`C`$ of $`f`$ parties and each play of $`C`$, a simulation of the responses of the other $`h`$ parties reads the data and the states and tokens of $`C`$. Against the real density at given key parts of these $`h`$ parties, and in the mean as in condition 6, it errs by at most $`\varepsilon\max(p, p')`$ in squared Hellinger distance, for pass chances $`p`$ in honest play and $`p'`$ in the play at hand.

If the simulation is divided by the true densities of all honest pieces but one and then averaged over the tokens of $`C`$, the outcome is a simulation of that party's response that reads the data and all other states, and its error is no larger. From this, at every $`f`$, the bound for checked inputs holds under every dealing, and the bound for local tests holds for own coins, where no token is dealt.

**Hard key parts.** The theorems apply to every $`b_0`$ that satisfies condition 7. At the reference widths the counts use $`b_0 = 0.02028`$ at every party, so that each of the $`T`$ key parts is a hard key even without the others. The hardness of each part taken singly is a heuristic.<sup>estimated</sup> [The bound's file](lower-bounds/reject-gauss.md#from-hard-key-parts-to-b_0) makes the case for $`T - 1`$ corrupt parties. With fewer corrupt parties, the heuristic is apt for a signer that opens each party's commitment along with its response, when all $`T`$ parts are meant to count. The image of the part can be read off those two values, and a part that is not hard can then be recovered for less than an attack on a stock key costs.

Because other keys need fewer attempts, for $`f \lt T - 1`$ the counts bound tests on one kind of key but no signer on another. As an example, nine of 17 signers might hold hard parts and the nonce's variance while the other eight hold nothing. Whichever eight signers cheat, at least one hard part stays out of their hands, and at the error of nine responses own coins need 87 attempts. When the commitments are shown only through their sum, the nine honest parts just have to add up to a hard key, and own coins then need 43.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup>

Write $`m_j(d_j)`$ for the mean of $`a_j`$ over states, at fixed data.

**Lemma 0 (one party).** Take a play in which $`j`$ is honest, and let $`M(\mathsf{pub})`$ bound the chance of a pass given $`j`$'s state. For $`0 \lt y \lt 1`$, $`p' \le U_j\mathbb{E}M/(1 - y) + x^2\max(p, p')/y`$.<sup>proof</sup>

*Proof.* Integrate the simulation over the other honest responses, and average the real density over the other states and all tokens. Squared Hellinger distance is jointly convex, so the error does not rise, and the simulation still does not read $`\mathbf{u}^{(j)}`$. Steps 2 to 4 of the bound use only $`F_\mathbf{u} \le M\varphi(\mathbf{z} - \mathbf{v})`$, and step 5 squares with $`y`$ in place of $`x`$. $`\square`$

## 2. All but one corrupt: the door is shut

The argument goes as in [the bound's file](lower-bounds/reject-gauss.md#local-tests-need-no-free-inputs).

**Theorem 1.** Let $`f = T - 1`$. For every dealing, $`p \le (e^{-\kappa}/(1 - x)^2)^T`$. So on hard key parts a pass takes at least 66, 1,500 and 60,000 attempts at $`T = 9`$, 13 and 17.<sup>proof</sup>

*Proof.* In play $`j`$ the parties $`1, \dots, j - 1`$ always keep, and the rest follow the rule. Its pass chance $`p_j = \mathbb{E}\prod_{i \ge j}m_i(d_i)`$ is at least $`p = p_1`$, and $`p_{T+1} = 1`$. Given $`j`$'s state the chance is $`\mathbb{E}_d[a_j\prod_{i \gt j}m_i] \le \mathbb{E}_d\prod_{i \gt j}m_i`$, whose mean is $`p_{j+1}`$. Lemma 0 at $`y = x`$ gives $`p_j \le U_jp_{j+1}/(1 - x)^2`$. Multiply, and use step 6. $`\square`$

None of the $`T`$ plays used in the proof reads a token. The theorem is thus unaffected if holders cannot see their tokens, so long as a party can make its part of the test pass.

When a secure computation hides the token and accepts the party's score unchecked, the theorem for free inputs applies as stated, with an average taken over the dealt material.

Whether the tokens come from a trusted dealer, from helpers or from a small MPC makes no difference, as long as their source reads no state. If the source reads the bound states and the challenge, it can hand out the verdict of the joint cut as the token. The honest signer then stays key-free next to $`T - 1`$ parties who always keep, and the number of attempts is that of the joint cut given in section 4.

Why tokens fail here is clear from the rule with one token. The token allows its holder to keep the tail that a plain test cuts, and a corrupt holder may keep whenever it likes. The honest party is then in the position of a plain party whose cut was set for an error that a second rare event should have covered, and the error grows from $`2^{-64}`$ to $`2^{-38}`$.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup>

## 3. Several honest signers, tokens in view

When $`h \ge 2`$, the chain of Theorem 1 is $`f + 1`$ steps long. A cheater also has a second strategy, one that reads its token and keeps exactly when the rule says drop. Define $`\omega(A)`$ as the probability that, in honest play, the parties in $`A`$ drop while the rest keep. Then $`\omega(\emptyset) = p`$ and $`\sum_A\omega(A) = 1`$.

**Theorem 2 (open responses).** Let the pieces be equal, $`U = e^{-\kappa}`$, $`r_0 = 1`$ and $`r_{i+1} = r_i\big((1 - y_i)^2/U - 1\big)_+`$ with $`y_i = x\max(1, r_i^{-1/2})`$, or 0 if $`y_i \ge 1`$, where $`K`$ may change with $`i`$. For every dealing, $`1/p \ge \sum_{i \le f+1}\binom{T}{i}r_i`$.<sup>proof</sup>

*Proof.* Take $`\lvert A\rvert \le f`$ and $`j \notin A`$. Let the parties of $`A`$ send the opposite of their bits, and all others follow the rule. This play passes with chance $`\omega(A)`$. Given $`j`$'s state its chance is at most $`\mathbb{E}_d\prod_A(1 - m_i)\prod_{i \notin A \cup j}m_i`$, of mean $`\omega(A) + \omega(A \cup j)`$. Lemma 0 gives $`\omega(A \cup j) \ge \frac{1 - y}{U}\big(\omega(A) - \frac{x^2}{y}\max(p, \omega(A))\big) - \omega(A)`$. Where $`(1 - y)^2 \gt U`$ and $`y \ge x`$ the right side rises with $`\omega(A)`$. So $`\omega(A) \ge r_{\lvert A\rvert}p`$ for $`\lvert A\rvert \le f + 1`$, by induction. $`\square`$

At the best $`K`$, let $`\bar U = U/(1 - x)^2`$. Up to the slack $`y_i - x`$, Theorem 2's bound lies below Theorem 1's bound $`\bar U^{-T}`$ by the factor $`1/\Pr[\mathrm{Bin}(T, 1 - \bar U) \le f + 1]`$. At $`T = 17`$ and $`f = 8`$ this factor is 1.33, or 1.4 with the slack counted in. [The bound for local tests](lower-bounds/reject-gauss.md) binds own coins at every $`f`$, and at $`T = 17`$ it comes within 1.4% of $`\bar U^{-T}`$. No rule of ours on own coins attains it, and there the bound on tokens and our rules are a factor of 2.8 apart, a gap that stays open.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> The matching rule hands out at most $`f + k`$ tokens, so that room for $`k`$ is left to the honest parties whatever the cheaters hold. Against this rule, and to leading order in the error, the cheaters do best by keeping on the token lists that leave the largest error, until their play passes as often as honest play does.

| $`T = 17`$, $`f`$ | 0 | 1 | 2 | 4 | 8 | 16 |
|-|-|-|-|-|-|-|
| tokens in view, at least | 16 (33) | 129 | 640 | 6,000 | 43,000 | 60,000 |
| best rule with two levels | 8,800 | 23,500 | 46,200 | 95,500 | 121,000 | 84,000 |
| own coins | 135,000 | 133,000 | 132,000 | 129,000 | 121,000 | 84,000 |
| any test on free inputs, at least | 16 | 29 | 51 | 157 | 1,360 | 60,000 |
| hidden coin on capped inputs | 18 | 34 | 63 | 210 | 2,120 | 84,000 |

**Table 1.** Attempts with open responses, on hard key parts.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> The first row ends in Theorem 1. Rules take one length of shift, the leading terms of the error of all $`h`$ responses and the cheaters' worst play. The 33 is the last bound of section 4, under its conditions. From $`f = 8`$ on, our rules with two levels gain under half a percent on own coins. From $`f = 1`$ to 8 the hidden coin lies under the bound on tokens.

**Masked sums.** On the ramp only the sum of the honest responses shows, and each test reads a padded score. Take the continuous model of [the masked-sum theorem](moment-matching.md#3-the-masked-sum). Let a test also read its token, and let the proof simulate by the centred Gaussian. That theorem covers all shifts that the key check admits, so we take them orthogonal and of full length, $`\lvert\mathbf{a}_j\rvert^2 = \gamma`$, for shifts in units of $`B`$ and the $`\gamma = 1 - V_0/V`$ of [the ramp's key check](rime-wider.md#43-signing). The letters $`W`$, $`R`$, $`T_\varrho`$, $`u_j`$ and $`\mathbf{Y}`$ are those of the theorem's file. Put $`\varrho^2 = \gamma/h`$, and let $`\mathsf{M}(e)`$ be the least $`1/\mathbb{E}W`$ over rules $`0 \le W \le 1`$ with $`\lVert T_\varrho(R - 1)\rVert_2^2 \le e`$.

**Theorem 4.** (a) If the sum has $`\chi^2 \le \varepsilon`$ on a pass in each play, then $`1/p \ge \sum_{i \le f+1}\binom{T}{i}(\mathsf{M}(\varepsilon/h) - 1)^i`$ for every dealing. On these shifts own coins reach $`\mathsf{M}(\varepsilon/h)^T`$ at $`\chi^2 = (1 + \varepsilon/h)^h - 1`$. (b) If the error may be $`\varepsilon\max(1, p/p')`$ and the rule is symmetric in the signers, the terms are $`r_0 = 1`$ and $`r_{i+1} = r_i(\mathsf{M}(\varepsilon\max(1, 1/r_i)/h) - 1)`$.<sup>proof</sup>

*Proof.* Take the play of Theorem 2, with $`A \subseteq C`$ and $`H`$ the complement of $`C`$. For $`j \in H`$ let $`W_j(\theta)`$ be the chance of a pass given $`j`$'s score, over $`\omega(A) + \omega(A \cup j)`$. It lies in $`[0, 1]`$ and has mean $`\omega(A)/(\omega(A) + \omega(A \cup j))`$. The projection $`S_j = \langle\mathbf{a}_j, \mathbf{Y}\rangle`$ is $`\gamma u_j/\sqrt{h}`$ plus normal noise that is independent of all scores, so its density ratio is $`T_\varrho R_j`$. Under the Gaussian the $`S_j`$ are independent, so their $`\chi^2`$ values $`e_j`$ sum to at most that of $`\mathbf{Y}`$. Hence $`\omega(A \cup j) \ge (\mathsf{M}(e_j) - 1)\omega(A)`$. A mixture of two ratios $`R`$ meets the mixed bounds, so $`\mathsf{M}`$ is convex and falling in $`\sqrt{e}`$, and so convex in $`e`$. Sum over $`j \in H`$, average over $`H`$ and sum over $`A`$. With own coins the scores are independent given $`\mathbf{Y}`$ on these shifts, so the ratio of $`\mathbf{Y}`$ is the product of $`h`$ ratios $`T_\varrho R`$, which gives the last $`\chi^2`$ of (a). In (b) symmetry makes the terms equal, and the step rises with $`\omega(A)/p`$ since $`\mathsf{M}`$ falls, so $`\omega(A) \ge r_{\lvert A\rvert}p`$ for $`\lvert A\rvert \le f + 1`$, by induction. $`\square`$

A polynomial $`\mathsf{q}`$ gives $`\mathsf{M}(e) \ge (\mathbb{E}\mathsf{q}^2 - \sqrt{e}\lVert T_\varrho^{-1}(\mathsf{q}^2 - \mathbb{E}\mathsf{q}^2)\rVert)/\mathbb{E}\mathsf{q}(Z + B)^2`$, as in [section 4 of that file](moment-matching.md#4-what-matching-cannot-do).

| Row | signers, $`f`$ | table | own coins, at least: orthogonal shifts; all angles | tokens, at least: (a); (b) | table over (a); (b) | any test on free scores, at least |
|-|-|-|-|-|-|-|
| ramp, 7 of 10 | 7, 3 | 5.7 | 4.7; 4.8 | 4.7; 4.6 | 1.21; 1.24 | 3.0 |
| ramp, 13 of 19 | 13, 6 | 17.1 | 12.6; 13.3 | 12.6; 11.9 | 1.35; 1.43 | 5.4 |
| ramp, 17 of 25 | 17, 8 | 36.6 | 24.1; 27.2 | 24.1; 22.0 | 1.51; 1.66 | 7.8 |

**Table 2.** Attempts for the tests alone, at $`\chi^2 = 2^{-73}`$ and the rows' $`B`$ and $`\gamma`$.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> Own coins take one table for all signers. For all angles the masked-sum theorem charges $`h\mathsf{N}_1`$, so a table that it certifies needs $`e \le \varepsilon/h^2`$. At $`2^{-64}`$ the bounds fall by a tenth to a quarter.

On orthogonal shifts, (a) caps the gain of tokens over the best own coins at $`1/\Pr[\mathrm{Bin}(T, 1 - 1/\mathsf{M}) \le f + 1]`$, which increases with $`\mathsf{M}`$. Since each table meets the error $`\varepsilon/h`$, $`\mathsf{M}`$ is at most the $`T`$-th root of the third column, and the cap is below 1% on these rows. The cap grows as $`f`$ decreases. With one cheater among 17, at the $`B`$ and $`\gamma`$ of the third row, it lies between 2.03 and 2.06, by a bound on $`\mathsf{M}`$ below and a rule on seven bands above.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> A [ramp key designed for one cheater](../code/calc/variants/rime_wider_ramp.out) has rests about a third as long (0.335), and there the cap is 1.06, so tokens gain at most about 6%. This holds with the other parameters of the third row, for Gaussian pieces on a grid of $`2^{-11}`$ or finer and for orthogonal shifts of full length as in Theorem 4.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup>

Part (a) asks for its $`\chi^2`$ in every play, including plays that pass only rarely. Part (b) works with the error rule of section 1, which is more permissive in rare plays, and applies only to rules symmetric in the signers. Under (b), own coins and tokens have bounds 2% to 10% apart. That gap gives an estimate of the room for tokens without capping it. Over the existing tables, the proved caps are in the sixth column: 1.21 to 1.51 under (a) and 1.24 to 1.66 under (b). For each cap, the bulk is the gap between a table and the bound on own coins. No token rule known to us gains on these rows.

## 4. Tokens that a holder cannot see or cannot misuse

**Unseen tokens, free inputs.** If the token meets the score inside a secure computation, the test is joint. Allow any test, let $`f`$ cheaters have the free inputs of condition 5, and take $`L'`$ and $`\Gamma'`$ from [the bound for checked inputs](lower-bounds/reject-checked.md#the-theorem) with $`h`$ for $`T`$.

**Theorem 3.** Let $`2J\tau w_m \lt nh`$, and $`\kappa' \le \min(2J, L'\sqrt{\Gamma'hT}b_0)`$ at a cut-off $`K'`$ with $`x' = \sqrt{\varepsilon}(1 + \sqrt{V'}) \lt 1`$ (at $`J = 1`$, $`L'`$ is $`L`$ at $`K'`$). Then $`p \le e^{-f\kappa - \kappa'}(1 - x)^{-2f}(1 - x')^{-2}`$, for every split of the nonce.<sup>proof</sup>

*Proof.* Corrupt the parties of a set $`C`$ one after another, as in step 5, which gives $`f`$ factors $`U_j/(1 - x)^2`$ with $`U_j \le e^{-\kappa}a_j^{\kappa/2}`$ for the $`a_j`$ of step 6. In the last play the $`h`$ honest parties have one joint simulation, so steps 3 to 5 for checked inputs apply with no sum of errors, and give $`e^{-\kappa'}\prod_Ha_j^{\kappa'/2h}/(1 - x')^2`$. The mean over $`C`$ of the logarithm of all powers of the $`a_j`$ is a positive multiple of $`\sum_j\ln a_j \le 0`$, so some $`C`$ has a product of at most 1. $`\square`$

One test comes close to this bound. It cuts every weight at the one-party cap, and its only check is that each input is under the cap. After that it makes one joint cut that leaves room for $`f`$ inputs at the cap. When $`f = T - 1`$ it is the local test itself. Its cost is in the last row of Table 1. The column for any test in Table 2 comes from the same chain when that chain ends with the projection onto the mean of the honest scores.

**Proved bits.** Let each signer prove, for the attempt that is called, that its state and its coin are honest draws and pass under its token. Then cheaters follow the rule or drop, and they still see their tokens. By a sketch, bits in the clear need a padded score, since an honest pass rate beside high tokens shows the spread of the score. Let shifts have one length $`\nu`$, so that $`\Lambda = e^{\nu X - \nu^2/2}`$ with $`X`$ standard normal. Let the simulation of $`j`$ be $`\varphi(\mathbf{z})`$ times any function of the others' states and tokens, at error $`\varepsilon p`$. For $`k' \lt k`$ put $`\pi' = \bar\Phi(k')`$, $`\pi = \bar\Phi(k)`$, $`\psi' = \bar\Phi(k' - \nu)/\pi'`$ and $`\psi = \bar\Phi(k - \nu)/\pi`$.

**Theorem 5.** Let $`f = T - 1`$, $`s_0 = 1`$, $`s_i = \sqrt{\psi'}(s_{i-1} - \delta_{0,i-1}) - \delta_{0,i}`$, $`r_0 = (s_T)_+^2`$ and $`r_{i+1} = \big(\sqrt{\psi/\psi'}(\sqrt{r_i} - \delta_{i,T-i}) - \delta_{i+1,T-i-1}\big)_+^2 - r_i`$ while this is positive, with $`\delta_{a,b} = (\varepsilon\pi^{-a}\pi'^{-b})^{1/2}`$. Then $`1/p \ge \sum_i\binom{T}{i}r_i`$.<sup>proof</sup>

*Proof.* For a token let $`m`$ and $`t`$ be its pass rates given $`X \gt k'`$ and $`X \gt k`$, and put $`\omega'(A) = \mathbb{E}\prod_A(t - m)_+\prod_{A^c}m`$. These sum to $`\mathbb{E}\prod\max(m, t) \le 1`$. Weigh the view of $`j`$ by $`1[X_i \gt k]\,(1 - m_i/t_i)_+/\pi`$ for $`i \in A`$ and by $`1[X_i \gt k']/\pi'`$ for the others. With $`j`$ conditioned on $`X_j \gt k'`$ the weighted pass chance is $`\omega'(A)`$, and on $`X_j \gt k`$ it is at most $`\omega'(A) + \omega'(A \cup j)`$. The simulation has these in the ratio $`\psi' : \psi`$, and Minkowski's inequality moves each root by at most $`\delta\sqrt{p}`$, since the weights are bounded. The $`s_i`$ condition the parties on $`X \gt k'`$ one at a time. $`\square`$

Evaluated at the reference widths, Theorem 5 gives 10, 32 and 101 attempts for $`T = 9`$, 13 and 17. The dealt bands of the opening section require more than that; the joint cut requires 4.5, 9 and 18.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup> When many levels replace the two cuts $`k'`$ and $`k`$, the same inequalities and Abel summation lead to the volume of a down-closed set of thresholds, which is how bands pass, but how to control the error terms is unresolved.<sup>sketch</sup>

If no view holds a token, a weaker bound remains, for the simulation $`g\varphi`$ with a constant $`g`$, at a joint error of $`T\varepsilon p`$. Let $`m_i`$ be the pass rate under the tilt $`e^{cX - c^2/2}`$, and $`t_i`$ that given $`X \gt k`$. Then $`\sum_jt_j\prod_{i \ne j}m_i - (T - 1)\prod_im_i \le 1`$, since with $`t_j = 1`$ it is the chance that at most one of $`T`$ independent events fails. Average over tokens, and compare each term with $`g\prod\Lambda`$ by the Cauchy-Schwarz inequality. For the last term, cut the weight at a level, which adds $`T - 1`$ times its tail to the right side. This gives 7.8, 16 and 33.<sup>[computed](../code/calc/bounds/dealt-tokens.py)</sup>

These are bounds on proofs. Besides the model of section 1, Theorem 2 assumes that the pieces are equal. Theorem 4 assumes that the simulation is the centred Gaussian and that the shifts are orthogonal. In part (a) it takes one error for all plays, however rare, and in part (b) a rule that is symmetric in the signers. Theorem 5 assumes that only one signer is honest ($`f = T - 1`$) and that all shifts have the same length. For small $`f`$, our rules are well above the bound on seen tokens. With one cheater among 17, the bound is 129 and our rules are at 23,500 (Table 1).

## Neighbours and credit

Mixtures of rectangles arise from shared coins with local aborts. These mixtures are the local models with lossy detectors that [Buhrman, Høyer, Massar and Röhrig, 2003](https://arxiv.org/abs/quant-ph/0209052) studied in sections II and III. For two parties, [Laplante, Lerays and Roland, 2012](https://eccc.weizmann.ac.il/report/2012/023) show that, among pass rates equal on all inputs, the best is the inverse of the partition bound (section 3.2, Theorem 4). Neither work considers cheating parties. Distributed sampling has [earlier sources](../ideas/test-split/stretching-local-rejection.md#a-joint-rejection-test) for a single test over local parts.
