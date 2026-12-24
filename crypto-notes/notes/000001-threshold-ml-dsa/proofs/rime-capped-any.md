# Rime under two counts for any $`T`$ of $`N`$: the proof

This file specifies and proves [Rime under two counts for any signer set](../ideas/test-split/rime-capped-any.md), in which any $`T`$ of $`N`$ parties may sign with Rime's split test. The protocol is in section 1. Each signer runs the rejection test on one share of the key, its rest, and answers with a second, its answering share. The proof is made up of Theorem 1 and Corollary 1, Lemmas 1 to 4, Games 1 to 12 with Game 9′, and the rows of section 5. [The proof with levers](rime-capped-levers.md), [the proof for earned responses](rime-earned.md) and [the specification](../specs/rime-capped-any.md) build on these results. Theorem 1 bounds forgery under static corruption, for key generation that has no dealer and for classical oracles. On grid pieces the bound ends at MLWE with continuous errors, rung 3 (MLWE at other distributions or sizes). On stock pieces, distributed as in unmodified FIPS 204, it ends at ML-DSA-65's own instance, rung 2 (ML-DSA-65's own lattice problems). Corollary 1 carries the bound on approvals to adaptive corruption with no erasure, summed over the $`\binom{N}{T-1}`$ sets of $`T - 1`$ parties. The file is laid out as a list of changes to [the proof for one signer set](rime-capped.md), called the *first file* below, and takes over that file's notation, steps and games. Key generation and its lemmas are those of [the ramp](rime-wider.md#42-key-generation-in-steps), with the seven changes of section 1. The bytes are in the specification.

The counts in the theorem belong to one party, and the bound multiplies them by $`g = N - T + 1`$. The corrupt parties can sign with each holder of the hidden piece in succession, and two signer sets need have no honest party in common. For signers with no secret test and short responses, [a bound](../ideas/walls/leaks-and-counts.md#a-budget-shared-by-all-quorums) makes this division unavoidable. For the untested share alone it is a guide. A single group-wide count needs all $`N`$ parties to act, as [beside a dealt term](../ideas/test-split/joint-term.md#a-term-dealt-by-absent-parties), or a log. The caps of section 5 suppose that one signer set makes all signatures. If sets rotate evenly and no opened session expires unused, the same counts stretch to $`N/T`$ times as many.

## 1. What changes in the protocol

Let $`N \gt T`$ and $`g = N - T + 1`$. Any set $`S`$ of exactly $`T`$ parties signs. A row also fixes a variance $`\gamma`$ for pieces, a list of group sizes $`k \le N - T`$ with a variance $`v_k`$ each, and weights $`\mathsf{a}(k, k')`$ in steps of $`2^{-16}`$. These meet

```math
\frac{1}{\gamma} + \sum_k\binom{g}{k}\frac{1}{v_k} \le 1 .
```

**Key.** Key generation is [the ramp's](../specs/rime-wider.md#6-key-generation), with one piece for each set $`U`$ of $`T - 1`$ parties, held by the $`g`$ parties outside $`U`$, and with all groups of the listed sizes. Seven things change.

1. The description names this form and carries the row, the way of keeping counts and, for a clock, rates and dates, which (V1) tests as in the first file. By a clock, the amounts of a key accrue from the moment when the process takes it up (item 7), and not from an earlier start.
2. A piece $`\mathbf{x}_U`$ is a grid Gaussian on $`2^{-10}\mathbb{Z}`$ of variances $`\gamma\sigma_1^2`$ and $`\gamma\sigma_2^2`$, and the key is $`\mathbf{s} = \sum_U\lfloor\mathbf{x}_U\rceil`$, where $`\lfloor x\rceil = \lfloor x + 1/2\rfloor`$. (Rounding down would move the sum off centre by half the number of pieces.) A party contributes the masked image of the sum of $`\lfloor\mathbf{x}_U\rceil`$ over the pieces that it dealt, under a [bare commitment](rime-wider.md#51-one-view-and-commitments-before-openings), and no fraction opens.
3. The parties of a group $`G`$ of size $`k`$ derive the *estimate* $`\mathbf{e}_G = \sum_{U \cap G = \emptyset}\mathbf{x}_U + \pmb{\xi}_G`$, with a grid Gaussian noise of variances $`v_k\sigma_1^2`$ and $`v_k\sigma_2^2`$ under the group's noise key, the salt and the group's place. Nobody sends an estimate.
4. The last round runs the check below. A failed check or draw ends the run.
5. After its check has passed, and before its certification leaves, a party stores the description, the record, the view of round 1 and a *box*, as in [Rime](../specs/rime.md#5-key-generation). The box holds a mac of 64 bytes, which hashes the party's *lasting seed* (the 64 bytes that give its identity and ML-KEM keys), its place, the hash of the description, $`\mathit{gid}`$, this view and the seeds of its pieces. It also holds these seeds, under a pad that hashes the lasting seed and the mac.
6. If counts are kept on disk, the party also writes them at zero at this point, unless an earlier run of this party with the same entry of round 1 has written any, as in [(S1) of the fixed set](../specs/rime-capped.md#7-counts). If one has, the run ends here: it stores nothing, certifies nothing and takes up no key. The party keeps a digest of each such entry on disk for good, and writes it before the counts.
7. A process takes up a key once, by storing it or by loading this store with the counts, and loads nothing else of this key. A load computes the identifiers again from description, record and view, opens the box and tests the mac. A process signs only after it has itself verified all $`N`$ certifications under the key's identifier, which anyone may keep and supply. It does not run the check again.

Signing uses 32-byte keys that hash seeds: $`\kappa_i = H(\mathsf{own}, \mathit{gid}, i, \text{the seeds of } i)`$, and $`\kappa_{il} = H(\mathsf{pair}, \mathit{gid}, \min(i, l), \max(i, l), \text{the seeds that both hold})`$, with seeds in the order of their places. These keys enter $`F`$ alone. Labels of this file carry a prefix of their own. On rung 2 pieces are stock, $`\gamma = 1`$, there are no groups and $`\upsilon = 0`$.

**Test on one share, answer with another.** For $`i \in S`$ the *rest* and the *answering share* are

```math
\mathbf{x}_{i,S} = \sum_{U \not\ni i}\frac{\mathbf{x}_U}{\lvert S \setminus U\rvert} - \sum_{G \ni i}\mathsf{a}(\lvert G\rvert, \lvert G \cap S\rvert)\,\mathbf{e}_G, \qquad \mathbf{s}^{(i)}_S = \sum_{U:\ i = \min(S \setminus U)}\lfloor\mathbf{x}_U\rceil .
```

The rest is an exact rational vector, with no rounding. All rests have one distribution, with variances $`m_0\sigma_1^2`$ and $`m_0\sigma_2^2`$, where $`m_0`$ is the exact sum that the row's variances and weights give. On grid pieces a row with a check has $`16\sigma_b^2 \ge 1 + 2\vartheta_bm_0\sigma_b^2`$, which [is enough](rime-earned-premises.md#means-over-keys), and a row with no check needs nothing of this kind. A rest takes the place of $`\mathbf{x}`$ in the tested shift $`\mathbf{v}`$, in $`\nu`$ and in the check, and $`\Omega`$ is taken over a real Gaussian of these variances. Party $`i`$ draws its $`n_{\rm c}`$ pairs $`(I, c)`$ once, from $`F`$ under $`\kappa_i`$ for a purpose of its own, and runs the check of the first file on them for each $`S`$ that holds $`i`$. It passes if each of these $`\binom{N-1}{T-1}`$ rests passes. Only this one result may show, and the pairs (section 6).

**A session.** Counts, ledger, slots, states, steps 1 and 7 and the checks (C2) to (C8) are those of the first file. Commit does not read the signer set. Tags and masks are read from $`F`$ under $`\kappa_{il}`$, each for a purpose of its own. $`F`$ takes a label of 64 bytes and a counter, and gives a block of 136 bytes.

- *Open.* The request also names $`S`$. (C1) $`S`$ holds $`T`$ distinct numbers among 1 to $`N`$ in rising order, $`i`$ among them, the list has one pair for each, and the own pair stands at the place of $`i`$. The view is $`\mathit{vw} = H(\mathsf{view}, \mathit{gid}, S, \text{list}, \mathbf{S})`$. All sums over $`l`$ run over $`S`$.
- *Refine.* Keep $`\mathit{vw}' = H(\mathsf{view2}, \mathit{vw}, (\mathit{sd}_l)_l, (e_j)_j)`$. The list $`(e_j)_j`$ has $`K`$ entries, and *none* is a value of its own. A hash of the named offsets alone would let two signers read one list for different attempts.
- *Reveal.* Keep $`\mathit{vw}'' = H(\mathsf{view3}, \mathit{vw}', \mu, \text{live set}, (\mathbf{S}'_j)_j)`$. Send $`\mathit{sd}'`$, and for each other $`l \in S`$ a *tag*, the first 32 bytes of block 0 on the label $`H(\mathsf{tag}, \mathit{vw}'', i, l)`$, as in [Rime's bound sessions](rime.md#69-bound-sessions).
- *Sign.* The request also holds one tag from each other signer. (C7) stays, since no view hashes the seeds $`\mathit{sd}'_l`$. A further check joins it: (C9) the tag from $`l`$ is the value on $`H(\mathsf{tag}, \mathit{vw}'', l, i)`$. The test reads $`\mathbf{v} = ((1 - \upsilon_1)c\mathbf{x}_{i,S,1}, (1 - \upsilon_2)c\mathbf{x}_{i,S,2})`$.
- *Respond.* Send $`\mathbf{y} + c\mathbf{s}^{(i)}_{S,1} + \sum_{l \ne i}\pm\mathbf{m}_{il} \bmod 2^{20}`$, where $`\mathbf{m}_{il}`$ holds 1,280 values of 20 bits, the first 3,200 bytes of the blocks 0 to 23 joined in order, on the label $`H(\mathsf{mask}, \mathit{vw}'', j, \tilde{c}_j)`$, with the sign $`+`$ if $`i \lt l`$. A response has 3,200 bytes.

The coordinator adds the responses modulo $`2^{20}`$, centres the sum, adds $`\mathbf{u}_{e_j}`$ and runs Combine. It cannot test one response, so no cheater is named. Section 7 lists the inputs of the forms that this section allows beyond the specification.

## 2. Model and theorem

The game is [the ramp's](rime-wider.md#44-the-game) with $`f \le T - 1`$, this key generation and this session. The row and the way of keeping counts are fixed at set-up. The rules on fresh bytes, states, steps, processes and clocks are those of the first file, and a process of an honest party loads that party's own store, which nobody else reads or changes. Fix a set $`C^\ast \supseteq C`$ of $`T - 1`$ parties. The $`g`$ parties outside it are the *holders* of the hidden piece $`\mathbf{x}_\ast = \mathbf{x}_{C^\ast}`$. $`Q_{\rm run}`$ bounds the runs of each holder, over all its processes, and $`Q_g \le Q_{\rm run}`$ bounds the number of views of round 1 on which all holders open their coins (the ramp's $`R_0`$, and its $`R`$ at $`C^\ast`$). For a signer set put $`S^\circ = S \setminus C^\ast`$ and $`h = \lvert S^\circ\rvert`$, so $`1 \le h \le h_{\max} = \min(T, g)`$.

- *Approval win at $`C^\ast`$.* No holder passed Reveal on the forged context and message under gid.
- *Released win at $`C^\ast`$.* The forged challenge input is that of no attempt whose flag all of $`S^\circ`$ sent set on one view $`\mathit{vw}''`$.

**Premise on counts.** Each holder meets the premise of the first file, with $`Q_a`$, $`Q`$, $`\Pi_1`$ and $`\Pi_2`$, and makes at most $`Q_c`$ Commits under one key.

**Constants.** Take $`N \le 2^{16}`$, $`\zeta_1 \le \min(1 - \eta, 1/2)`$ and $`\epsilon_1 \le 2^{-30}`$. Let $`2^{\ell_{\rm c}} \ge g\binom{N-1}{T-1}`$, and choose $`p_z`$ and $`p_Z`$ as in the first file with $`130 + \ell_{\rm c}`$ for 130. Let $`n_V`$ count all pieces and groups, and put $`\Lambda_1 = 2^{24}gQ_a(e_1 - 1)`$,

```math
\psi_h(\nu) = \big(1 - M^{-h}\big)e^{hR\Gamma_{\rm flag}(\nu)} + M^{-h}e^{hR\Gamma_{\rm flag}(\nu) + hR(\Gamma_{\rm rel}(\nu) - \Gamma_0)^+} - 1 ,
```

```math
\Lambda = gQ\,\Gamma_0 + (1 + 2^{-74})\,gQ_aJp_{\rm ok}\max_{h \le h_{\max}}\frac{1}{hR}\Big(\psi_h(\nu_0) + \sum_{z \lt Z}p_z\big(\psi_h(\nu_{z+1}) - \psi_h(\nu_z)\big)\Big) + a\Lambda_1 .
```

**Theorem 1.** Let $`M \gt 1`$, $`a \ge 2`$ and $`a_0 \gt 1`$, let the clipped mass at $`\nu_Z`$ be at most $`1/2`$, and take the first file's premise on draws, also for pieces and noises. For each $`C^\ast`$ whose holders meet the premise on counts,

```math
\Pr[\text{win at } C^\ast] \le \varepsilon_{\rm once} + Q_g\Big(\varepsilon_{\rm run} + \varepsilon_A + \varepsilon_{\rm good} + \varepsilon_1 + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\Big), \qquad
\varepsilon_{\rm core} = \varepsilon_Z + \varepsilon_2 + e^{\Lambda/a}\Big(e^{\Lambda_0}\big(\mathsf{Adv}_{\rm MLWE} + \varepsilon_3 + Y\big)\Big)^{1 - 1/a_0} .
```

Here $`Y = \mathsf{Adv}_{\rm ST}`$ for the approval win, and $`Y = \varepsilon_A + (1 + e^{\Lambda_1}/(M - 1))(\mathsf{Adv}_{\rm ST} + \varepsilon_3)`$ for the released win. On grid pieces $`\mathsf{Adv}_{\rm MLWE}`$ is the advantage against [MLWE with continuous errors](rime-wider.md#54-embedding-mlwe) at the variances $`\hat\sigma_b^2 - 2^{-18}`$, where $`1/\hat\sigma^2 = 1/\sigma^2 + g\Pi`$ in each part (rung 3). On stock pieces it is ML-DSA-65's own instance (rung 2). Further $`\Lambda_0 = \Lambda_1 + 2^{-14} + 2816 \cdot 2^{-112.8}`$ and $`\Lambda_{\rm s} = (gQ_a2^{21} + 2816 \cdot 2^g)2^{-80} + 1536g^22^{-105}`$, and Table 1 gives the other terms. Each reduction runs the adversary once, and the solver for ST makes at most $`Q_h + 2gQ_a`$ queries.<sup>proof</sup>

At $`\upsilon = (1, 1)`$ and $`M = 1`$ each live attempt whose challenge passes gets the flag 1, and no key check is needed. The filters on challenges, (C1) to (C9), counts, ledger and slots stay ([Table C](#7-forms-beyond-the-specification)). The approval bound holds with $`\psi_h = 0`$, $`\Gamma_0 = 0`$ and $`\varepsilon_{\rm good} = \varepsilon_Z = 0`$, so $`\Lambda = a\Lambda_1`$, where a pair is admitted if its challenge passes, and the released win gives way to a forged input of no live attempt of a complete view (section 3), with $`Y = \mathsf{Adv}_{\rm ST}`$.<sup>[proof](#7-forms-beyond-the-specification)</sup> The rows have $`\varepsilon_{\rm good} + \varepsilon_Z \lt 2^{-123.9}`$, so with all advantages set to zero the bound is under $`2^{-95}`$ at $`Q_h = 2^{128}`$, $`Q_c = 2^{64}`$ and $`Q_{\rm run} = Q_g = 2^{24}`$, led by guesses of 32-byte secrets.<sup>[computed](../code/calc/variants/rime_capped_any.py)</sup> A [search among the $`2^{225.3}`$ challenges](../security/margins.md#conventions), at two calls a try, gives $`\mathsf{Adv}_{\rm ST}`$ about $`2^{-98}`$, so the bound with its factor $`Q_g`$ lies above $`2^{-75}`$.<sup>estimated</sup>

**Corollary 1.** A forgery on a message that no honest party approved has this bound. One on a message that fewer than $`T - f`$ honest parties approved has the sum of the bounds over the $`\binom{N-f}{T-1-f}`$ sets $`C^\ast \supseteq C`$, each at its own $`Q_g`$. Under adaptive corruption with no erasure, a forgery on a message for which fewer than $`T`$ parties approved or are corrupt at the end has the sum over all $`\binom{N}{T-1}`$ sets, if $`Q_g`$, $`Q_{\rm run}`$ and the premise on counts hold for each set, by the proof of [Rime's Theorem 3 (a)](rime.md#68-adaptive-corruption). A further file reads the released win at $`C`$, [for static <i>f</i> &lt; <i>T</i> − 1](rime-earned-properties.md#fewer-corrupt-parties-and-levels) and [under adaptive corruption](rime-earned-properties.md#3-adaptive-corruption).

**Table 1.** The games. An adversary that corrupts $`C`$ gives one that corrupts $`C^\ast`$ and runs the added parties with real code, so take $`C = C^\ast`$.

| Game | Change | Cost | Where |
|-|-|-|-|
| 1, 2 | Those of the ramp, which also cover the digests, views and labels of a session and the names of stored matrices. No abort reads $`\kappa_i`$ or $`\kappa_{il}`$ | $`\varepsilon_{\rm once}`$ of [its Table 1](rime-wider.md#5-unforgeability-on-a-ramp) at $`N - f = g`$, with $`gQ_c`$ commitments | the ramp's Lemmas 6, 7 |
| 3 | Guess the numbered view; plant $`\mathbf{A}`$; $`F`$ under hidden keys is random; checks move to one abort | $`Q_g`$; $`\varepsilon_{\rm run}`$ of that table | its Lemmas 7, 8 |
| 4 | Abort unless $`\mathbf{A}`$ is good, the table is balanced and each rest of a holder is good | $`\varepsilon_A`$; $`\varepsilon_{\rm good} = e^{2816n_V2^{-80}}((Z + 1)2^{-130})^{1 - 2^{-14}}`$ | Lemma 1 |
| 5 | As in the first file, for each holder; abort at a tag between holders that its sender did not send | $`\varepsilon_1 = gQ_cQ_h2^{-382} + 2TgQ_aQ_h2^{-512} + gQ_a2^{-256}`$ | section 4 |
| 6, 7 | Exact draws for nonces, the hidden piece and the noises of holders' groups; lazy reading; masks | $`e^{\Lambda_{\rm s}}`$, exponent $`1 - 2^{-14}`$ | section 4 |
| 8 | $`\tilde{c}`$ is drawn when a view is joined and set when it is complete; abort at an old input, or at a shift over $`\nu_Z`$ | $`\varepsilon_2 = gQ_a(Q_h + gQ_a)e_1^4\,16^{6m - 1536}`$; $`\varepsilon_Z = 2gQ_aJp_{\rm ok}p_Z`$ | section 4; Lemma 3 |
| 9 | Ideal images, refinements, flags and releases | $`e^{\Lambda/a}`$, exponent $`1 - 1/a_0`$ | Lemma 3 |
| 10, 11 | One summed response, drawn first, from one noisy copy of $`\mathbf{x}_\ast`$ | $`e^{\Lambda_1}`$; $`\varepsilon_3 = gQ_a2^{-300}`$ | Lemmas 2, 4 |
| 12 | Drop the aborts that read $`\mathbf{A}`$, the table or rests; $`\mathbf{t}`$ is uniform | in $`\Lambda_0`$; $`\mathsf{Adv}_{\rm MLWE}`$ | the ramp's Lemmas 1, 10 |
| end | Flip an unread coin; solve ST | $`Y`$ | section 4 |

## 3. Four lemmas

A view $`\mathit{vw}`$ is *joined* once each party of $`S^\circ`$ has passed Open on it, and $`l_\ast`$ is the last to do so. It is *open to extraction* if each corrupt $`\mathit{cm}_l`$ has a preimage at that moment. A view $`\mathit{vw}''`$ is *complete* once each party of $`S^\circ`$ has passed Reveal on it, $`l'`$ is the last, and it is *closed to change* if each corrupt $`\mathit{cm}'_l`$ then has a preimage. A state passes each step once, so the $`h`$ states of a joined view lie on no other, and they complete at most one $`\mathit{vw}''`$.

**Lemma 1 (the check on rests).** In Game 3 all holders pass their checks and some rest of a holder is not good with chance at most $`\varepsilon_{\rm good}`$.<sup>proof</sup>

*Proof.* All pieces and noises are read from oracle values at distinct inputs that hold the salt, which is fresh when the view gets its number. So they are independent draws, whoever chose the seeds, and the samples of a holder come from a random function. Take exact draws first. A coefficient of a rest is $`\langle\pmb{\alpha}, X\rangle`$ for a vector $`X`$ of independent centred grid Gaussians. The factor $`e^{-\vartheta\langle\pmb{\alpha}, X\rangle^2}`$ leaves a centred Gaussian on the same lattice. By the condition of section 1 each entry keeps a deviation of at least 256 grid steps given the others, so Poisson summation, one entry at a time, gives the ratio of normalisers of real Gaussians up to $`1 + 2^{-1000}`$. A shift lowers a Gaussian sum over a lattice, so the coefficient has $`\mathbb{E}e^{tx} \le e^{t^2\sigma'^2/2}`$ at its narrowed variance $`\sigma'^2`$. On stock pieces $`\vartheta = 0`$, and the bound for one coefficient passes to weighted sums. So the proof of the first file's Lemma 3 holds for each pair $`(i, S)`$, at $`(Z + 1)2^{-130 - \ell_{\rm c}}`$, and there are at most $`2^{\ell_{\rm c}}`$ pairs. The event reads only the draws and the samples, so Hölder's inequality carries the bound to the real samplers. ∎

The simulator rounds once for the sum of $`h`$ nonces. Fix $`h`$, $`\eta' \in \lbrace 0, \eta\rbrace`$, a real centre $`\mathbf{h} = (\mathbf{h}_1, \mathbf{h}_2)`$, a vector $`\mathbf{t}'`$ and coarse points $`\mathbf{g}_i`$ for $`i \in S^\circ`$ other than $`l_\ast`$. Put $`\hat\Sigma_h(I) = h\Sigma(I) - \eta'\mathrm{diag}(V_1, V_B)`$, $`\hat{V} = hV_A - \eta'V_B`$ and $`\mathbf{t}'' = \mathbf{t}' + \sum_{i \ne l_\ast}\mathbf{g}_i`$. The *joint process* runs the draws of step 1 exactly on $`\mathbf{A}\mathbf{z} - \mathbf{t}''`$, at the variances $`(h - \eta')V_1`$ and $`\hat{V}`$, centred at $`\mathbf{h}`$ and with the bound of the first file's section 5 at $`\hat{V}`$. This gives $`(\mathbf{z}, \mathbf{n})`$ and the point $`\mathbf{g}_{l_\ast}`$. Given a set $`I`$, *all keep* with refinements $`(\mathbf{r}_i)_{i \in S^\circ}`$ at the mass

```math
\prod_{\iota \in I}\frac{\varphi_{(h - \eta')V_B}\big(n_\iota + \sum_ir_{i,\iota} - h_{2,\iota}\big)\prod_i\varphi_{V'}(r_{i,\iota})}{\varphi_{\hat{V}}(n_\iota - h_{2,\iota})\,N_B^{\,h}} ,
```

on the integer vectors with each $`\mathbf{g}_i + \mathbf{r}_i`$ on the fine grid. With the rest of the mass, the outcome is that of $`h`$ ideal refinements given that some party drops. Put $`\bar{\mathbf{z}} = (\mathbf{z}, \mathbf{n} + \sum_i\mathbf{r}_i)`$.

**Lemma 2 (joint reading).** Let $`\mathbf{A}`$ be good. (a) The masses above sum to at most 1. (b) A draw is kept with chance over 0.05, and $`\mathbf{g}_{l_\ast}`$ is within $`e_1`$ of uniform. (c) Given all points and $`I`$, the outcome is within $`1 + 2^{22}(e_1 - 1)`$ of $`h`$ independent ideal refinements. (d) Given also that all keep with $`(\mathbf{r}_i)`$, the vector $`\bar{\mathbf{z}}`$ has weight $`\varphi_{\hat\Sigma_h(I)}(\bar{\mathbf{z}} - \mathbf{h})`$ on the coset of $`\mathbf{t}' + \sum_i(\mathbf{g}_i + \mathbf{r}_i)`$.<sup>proof</sup>

*Proof.* (a) Sum over one $`r_{i,\iota}`$ after another. After $`k`$ sums the first factor has the variance $`(h - \eta')V_B + kV'`$, by completing the square, and the next sum is a normaliser on the fine grid at the variance $`(1/V' + 1/((h - \eta')V_B + kV'))^{-1} \ge V''`$. It is a mean of normalisers at $`V''`$, whose supremum is under $`N_B`$. The last first factor is $`\varphi_{\hat{V}}`$. (b) to (d) follow as in the first file's Lemma 2, since $`\hat\Sigma_h(I) \succeq \zeta_1\Sigma(I)`$, the bound on the normaliser falls as the variance grows, and some party drops with ideal chance at least $`2^{-21}`$. ∎

Game 9 draws points uniformly, refinements ideally and each flag of an admitted pair as a coin $`b_i`$ of bias $`1/M`$. At a release it draws the nonce of each $`i \in S^\circ`$ on its coset with weight $`\varphi_{\Sigma(I)}(\bar{\mathbf{y}}_i + \mathbf{v}_i)`$.

**Lemma 3 (ideal rejection).** The abort at $`\nu_Z`$ has chance at most $`\varepsilon_Z`$ in Game 8, and $`\mathrm{Pr}_8 \le e^{\Lambda/a}\mathrm{Pr}_9^{1 - 1/a_0}`$.<sup>proof</sup>

*Proof.* By the tags a flag shows only on a complete view, and by the abort on late preimages only if it is open to extraction and closed to change. At the Open of $`l_\ast`$ the sum and all other pads are fixed, so $`\mathbf{b}_j`$ is the low indices of $`l_\ast`$ plus a fixed vector, and the input of the order holds its unsent seed. Draw its point, the keys of the order, $`\tilde{c}`$ and all $`h`$ coins then. A release costs $`\sum_{S^\circ}\Gamma_{\rm rel}(\nu_i)`$, needs all coins set and spends one response of each party of $`S^\circ`$. So flags and releases cost at most $`gQ\Gamma_0 + \sum W`$, where an admitted attempt has $`W = \sum_iW_i`$ and $`W_i = \Gamma_{\rm flag}(\nu_i) + \prod_lb_l \cdot (\Gamma_{\rm rel}(\nu_i) - \Gamma_0)^+`$. By convexity $`e^{RW} - 1 \le \frac1h\sum_i(e^{hRW_i} - 1)`$. Each rest is good, and $`S`$ is fixed before the draws, so the count of the first file's Lemma 4 bounds the mean of each term by $`(1 + 2^{-74})Jp_{\rm ok}`$ times the bracket for $`h`$. Hence $`\mathbb{E}e^{RW} \le e^{hR\lambda}`$, where $`\lambda`$ is the second term of $`\Lambda`$ over $`gQ_a`$. The numbers $`h`$ are fixed ahead of each attempt and sum to at most $`gQ_a`$ on every path, so induction gives the claim. The same count bounds the abort at $`\nu_Z`$, which is tested for each $`i \in S^\circ`$ at the Open of $`l_\ast`$. ∎

By [the ramp's Lemma 2](rime-wider.md#2-the-hidden-piece-under-group-estimates), $`\sum_{S^\circ}\mathbf{x}_{i,S} = \mathbf{x}_\ast + \mathbf{d}_S`$ and $`\sum_{S^\circ}\mathbf{s}^{(i)}_S = \lfloor\mathbf{x}_\ast\rceil + \mathbf{s}'_S`$, where the estimates and the other pieces fix $`\mathbf{d}_S`$ and $`\mathbf{s}'_S`$. A release shows only the sum. Put $`\bar{\mathbf{z}} = \sum_{S^\circ}\bar{\mathbf{y}}_i + c\lfloor\mathbf{x}_\ast\rceil`$, $`\pmb{\phi} = \mathbf{x}_\ast - \lfloor\mathbf{x}_\ast\rceil`$ and $`\mathbf{t}_\ast = \bar{\mathbf{A}}\lfloor\mathbf{x}_\ast\rceil`$. By [Rime's Lemma 3 (b)](rime.md#62-game-4-brings-smoothing), within $`e_1^h`$, $`\bar{\mathbf{z}}`$ has weight $`\varphi_{h\Sigma(I)}(\bar{\mathbf{z}} + c\mathbf{k} - \upsilon c\mathbf{x}_\ast)`$ on its coset, for $`\mathbf{k} = \pmb{\phi} + (1 - \upsilon)\mathbf{d}_S`$. An attempt of a joined view is *armed* if the view is open to extraction, all $`h`$ coins are set and $`c`$ passes. Let Game 9′ draw $`\bar{\mathbf{z}}`$ with this weight when $`l_\ast`$ responds on an armed attempt, and add it to the path, whether or not it shows later.

**Lemma 4 (slots).** Let $`\mathbf{A}`$ be good, fix $`\mathbf{x}_\ast`$, $`\pmb{\phi}`$, $`\mathbf{t}_\ast`$ and the estimates, and let $`\mathbf{V}`$ be normal with mean $`g\Pi\mathbf{x}_\ast`$ and covariance $`g\Pi`$. Game 11 reads $`\mathbf{x}_\ast`$ in signing only through $`\mathbf{V}`$, and the masses of each path in Games 9′ and 11 are within $`e^{\Lambda_1/2}`$. This uses no relation among the fixed values.<sup>proof</sup>

*Proof.* Run the pool of the first file's Lemma 5 from $`(g\Pi, \mathbf{V})`$. Each holder opens and closes its slots on it. An armed attempt takes the slot of $`l_\ast`$: draw $`\mathbf{h}`$ with mean $`\upsilon\mathbf{C}\mathbf{V}_\ell/\mathsf{p} - c\mathbf{k}`$ and covariance $`\mathbf{D} - \mathbf{E}`$, and run the joint process at $`\eta' = \eta`$ and $`\mathbf{t}' = c\mathbf{t}_\ast`$. Its second part runs at the first Refine on this view that passes (C3), for the offset named there, if that offset gives a set. A holder that is given another request refines ideally, and its view never completes with the others. When $`l_\ast`$ responds, update its slot as in Release, with $`h\Sigma(I)`$ for $`\Sigma(I)`$ and $`\mathbf{k}`$ for $`\pmb{\phi}`$, and close it. The precision that this uses, $`\upsilon^2\mathbf{C}^\top(h\Sigma(I))^{-1}\mathbf{C}`$, lies under the charge in the ledger of $`l_\ast`$. So the pool keeps at least the sum of what the $`g`$ ledgers leave, and it holds each slot that a ledger admits. Sum out all that is not on the path. Lemma 2 and the identity of that proof give the masses, in both orders, with at most $`h + 4`$ factors $`e_1`$ and one factor $`1 + 2^{22}(e_1 - 1)`$ for an attempt. At $`\upsilon = 0`$ take $`\eta' = 0`$ and $`\mathbf{h} = -c\mathbf{k}`$. ∎

## 4. The hops

*Games 1 to 3.* The ramp's Lemmas 6 to 8 do not use $`f \lt T/2`$. With one hidden piece and no fraction, its Lemma 7 gives $`\mathbf{t} = \mathbf{t}_\ast + \mathbf{t}'`$, where the game knows $`\mathbf{t}'`$ before an honest contribution opens. Each key of a holder, of two holders or of a group of holders hashes the hidden seed, at which Game 2 aborts. So $`\kappa_i`$ and $`\kappa_{il}`$ are uniform outputs that only $`F`$ reads, and Game 3 may replace $`F`$ under them. By the proof of [its Lemma 1 (a)](rime-wider.md#2-the-hidden-piece-under-group-estimates) these keys, the piece and the noises of such groups come from independent uniform strings. The game hands all estimates to the adversary. A box never shows, and an own store passes the tests of a load. Two runs of a holder differ in their entries of round 1 (the proof of the ramp's Lemma 6), so item 6 refuses nothing. The inputs that these games program are those of ExpandA and of cSHAKE256, so none is an input of SHAKE256 of 48 or 832 bytes.

*Game 5.* Each state is treated as in the first file. A tag between holders is a value of a random function on a label that only this tag reads, so a guess passes with chance $`2^{-256}`$ in each Sign. A holder tags only the view of its own state, whose pair stands at its place (C1). So a Sign passes only on a complete view, and all its holders read the same $`\mu`$, sums, offsets, sets and live attempts. The view fixes each $`\mathit{cm}'_l`$, so by (C7) they also read the same seeds $`\mathit{sd}'_l`$, and the same challenges.

*Games 6 and 7.* Masks between holders are exactly uniform. The label of a mask fixes $`\mathit{vw}''`$ and $`j`$ (Game 1). It serves one response of a party, since $`\mathit{vw}''`$ fixes its state and Respond erases the attempt, and all holders read one label for an attempt, since they read one $`\tilde{c}_j`$. So [Rime's Lemma 5](rime.md#63-games-5-to-7-make-draws-lazy-and-exact) holds modulo $`2^{20}`$: each response is uniform but the last of $`S^\circ`$, which is the *release* and shows a function of $`\bar{\mathbf{z}}`$ and known values. Whether a step aborts follows from sent bytes, tags, counts and clocks, except at a failed draw of Commit, which reads no key.

*Game 8.* At the Reveal of $`l'`$ all other pads, both sums and $`\mu`$ are fixed. Off $`I_j`$, $`\mathbf{w}_1`$ is the top four bits of the indices of $`l'`$ plus a fixed vector, and the first file's Lemma 2 (d) applies to the nonce of $`l'`$.

*Games 10 and 11.* Game 9 and Game 9′ show the adversary the same values within $`e_1^h`$ for a release, and Lemma 4 leads to Game 11. Both factors lie in $`e^{\Lambda_1}`$. The joint process stops after $`2^{12}`$ draws.

*Game 12.* The hidden piece is now read through $`\mathbf{V}`$, the estimates of holders' groups, $`\pmb{\phi}`$ and $`\mathbf{t}_\ast`$. By the ramp's Lemma 1 (b), with $`\mathbf{V}`$ as one more estimate, it is a grid Gaussian about a known centre, of precision at most $`1/\sigma^2 + g\Pi`$. The proof of the ramp's Lemma 10 applies with one hidden piece and $`\mathbf{K} = 1/2`$ in each coefficient. A stock piece is an MLWE sample at once.

*The end.* The solver sets $`\mathbf{t}_\ast = \mathbf{t} - \mathbf{t}'`$. With the aborts gone, the value $`\tilde{c}`$ of an attempt with some coin at 0 is first read when its view is complete. So the solver programs the input of each live attempt whose $`h`$ coins are all set, armed or not, and forwards all others. An approval win has a new $`\mu`$. Take a released win at a programmed input, with $`\mathbf{A}`$ good again. The input belongs to one attempt, and the pair was not admitted or some $`i \in S^\circ`$ never ran Sign there. Take the least such $`i`$, or the least of $`S^\circ`$. The pool may have read $`\bar{\mathbf{z}}`$ at a response of $`l_\ast`$, so we flip in Game 9′. The solver draws $`\mathbf{x}_\ast`$ itself, with its estimates, its fraction $`\pmb{\phi}`$ and $`\mathbf{V}`$, beside a uniform $`\mathbf{t}_\ast`$. By Lemma 4 the paths, with their coins, have masses within $`e^{\Lambda_1/2}`$ of those of Game 9′ on these values. There no step reads $`b_i`$, and $`\bar{\mathbf{z}}`$ never shows, so the mass with $`b_i = 1`$ is $`1/(M - 1)`$ times that with $`b_i = 0`$, where a coin is 0 and the input is forwarded. The input and the log fix the attempt and $`i`$. Lemma 4 speaks of the process with no stop, which costs the solver $`\varepsilon_3`$ once more. The extraction is Rime's. ∎

## 5. Rows

Rows follow [the first file's section 5](rime-capped.md#5-constants-and-rows): the same $`J`$, $`Jp_{\rm ok}`$, $`\mathsf{P}`$, $`\eta`$, $`Z`$ and $`\zeta_1`$, slots for 16 open sessions at each party, and pairs $`\hat\sigma`$ that it rates. So a row on rung 3 lies within 0.2 bit of a stock key in gates, or up to 0.7 under it on the cautious reading given there.<sup>estimated</sup> A cap is the number of signatures that one signer set gets from $`Q`$ and $`Q_a`$. Rows with $`\upsilon = 0`$ are priced at four slots at most, as in the specification, and $`n_s = K`$ saves under 1% of their attempts. In each part with $`\upsilon \lt 1`$, $`g\Pi = \upsilon/\hat\sigma^2`$. At $`\upsilon = 1`$ this value leaves no room for $`1/\sigma^2`$, and (P4) bounds the budget. Variances and weights make the rest shortest, by least squares. On rung 3 the test of norms lies 3.1 to 4.7 deviations over its mean, so that all $`N\binom{N-1}{T-1}`$ rests pass together. The bits lost count one over that chance, the mean number of runs when only failed checks restart them. The theorem itself pays $`Q_g`$, one bit at a second key generation.

| $`T`$ of $`N`$ | pieces; held by a party | $`m_0`$ | $`\gamma`$ | $`k`$: $`v_k`$ | groups of a party | $`\log_2\binom{N}{T-1}`$ |
|-|-|-|-|-|-|-|
| 3 of 5 | 10; 6 | 1.504 | 3.648 | 2: 4.14 | 4 | 3.3 |
| 4 of 7 | 35; 20 | 1.700 | 4.555 | 2: 10.26; 3: 20.47 | 21 | 5.1 |
| 5 of 7 | 35; 15 | 1.661 | 3.701 | 1: 11.53; 2: 6.39 | 7 | 5.1 |
| 5 of 9 | 126; 70 | 1.853 | 5.803 | 2: 22.18; 3: 41.80; 4: 36.37 | 92 | 7.0 |
| 7 of 10 | 210; 84 | 1.856 | 5.024 | 1: 20.08; 2: 15.13; 3: 19.52 | 46 | 7.7 |
| 7 of 13 | 1,716; 924 | 2.076 | 9.616 | 2: 74.21; 3: 106.42; 5: 125.29; 6: 60.10 | 1,365 | 10.7 |
| 9 of 11 | 165; 45 | 1.709 | 3.741 | 1: 7.86; 2: 8.56 | 11 | 7.4 |
| 9 of 13 | 1,287; 495 | 2.005 | 6.743 | 1: 30.41; 2: 28.64; 3: 60.73; 4: 28.85 | 299 | 10.3 |
| 11 of 13 | 286; 66 | 1.716 | 3.773 | 1: 7.58; 2: 8.86 | 13 | 8.2 |

**Table 2.** Sharings on rung 3, with variances rounded up, so that the sum of section 1 stays at most 1.<sup>[computed](../code/calc/variants/rime_capped_any.py)</sup> Tables 3 and 4 are computed at the variances before rounding, where $`m_0`$ is up to 0.2% lower. On stock pieces $`m_0`$ is 1.25, 2.11, 4.31 and 3.67 at 2 of 3, 3 of 5, 4 of 7 and 5 of 7.

| $`T`$ of $`N`$, cap | $`\sqrt{V_1}`$, $`\sqrt{V_A}`$, $`\sqrt{V_B}`$ | $`L`$, $`L'`$, $`L''`$, $`m`$ | $`\sigma`$ | $`\upsilon`$ | $`\hat\sigma`$ | $`M`$ | $`K`$, $`n_s`$ | $`\log_2 Q`$, $`Q_a`$ |
|-|-|-|-|-|-|-|-|-|
| 3 of 5, $`2^{20}`$ | 64,663; 20,785; 8,083 | 16, 4, 38, 40 | 17.54, 2.355 | 0.910, 0.449 | 5.28, 1.748 | 1.141 | 1, 1 | 20.09, 20.72 |
| 3 of 5, $`2^{24}`$ | 64,663; 20,785; 8,083 | 16, 4, 38, 40 | 5.43, 1.774 | 0.057, 0.029 | 5.28, 1.748 | 1.260 | 1, 1 | 24.09, 25.14 |
| 5 of 7, $`2^{24}`$ | 52,771; 15,205; 6,708 | 22, 4, 48, 28 | 5.37, 1.765 | 0.036, 0.019 | 5.28, 1.748 | 1.356 | 2, 2 | 24.17, 26.56 |
| 5 of 9, $`2^{24}`$ | 54,113; 15,205; 6,708 | 22, 4, 48, 28 | 5.34, 1.758 | 0.023, 0.011 | 5.28, 1.748 | 1.394 | 2, 2 | 24.18, 26.75 |
| 7 of 10, $`2^{20}`$ | 46,868; 13,607; 6,047 | 24, 4, 55, 34 | 6.42, 1.906 | 0.324, 0.159 | 5.28, 1.748 | 1.354 | 4, 4 | 20.24, 23.56 |
| 7 of 10, $`2^{24}`$ | 46,868; 13,607; 6,425 | 24, 4, 54, 34 | 5.33, 1.757 | 0.020, 0.010 | 5.28, 1.748 | 1.453 | 6, 4 | 24.29, 28.33 |
| 7 of 10, $`2^{30}`$ | 48,001; 13,607; 6,425 | 24, 4, 54, 34 | 5.19, 1.721 | 0 | the same | 1.541 | 9 | 30.32, 34.96 |
| 7 of 10, for $`2^{44}`$ attempts | 48,001; 13,607; 6,425 | 24, 4, 54, 34 | 5.19, 1.721 | 0 | the same | 1.676 | 17 | 38.49, 44.00 |
| 7 of 13, $`2^{24}`$ | 46,868; 13,607; 6,425 | 24, 4, 54, 34 | 5.31, 1.753 | 0.011, 0.006 | 5.28, 1.748 | 1.511 | 8, 4 | 24.29, 28.74 |
| 9 of 13, $`2^{24}`$ | 42,333; 12,000; 6,000 | 31, 3, 51, 34 | 5.23, 1.727 | 0.012, 0.006 | 5.19, 1.721 | 1.568 | 27, 4 | 24.39, 30.54 |
| 11 of 13, $`2^{24}`$ | 38,292; 11,457; 5,427 | 31, 4, 73, 34 | 5.32, 1.756 | 0.015, 0.008 | 5.28, 1.748 | 1.547 | 63, 4 | 24.50, 31.73 |
| 3 of 5, $`2^{24}`$, stock | 64,663; 20,785; 8,660 | 16, 4, 37, 34 | stock | 0 | stock | 1.438 | 1 | 24.15, 25.77 |
| 4 of 7, $`2^{24}`$, stock | 56,000; 20,000; 8,500 | 16, 4, 41, 40 | stock | 0 | stock | 1.782 | 5 | 24.33, 27.94 |

| $`T`$ of $`N`$, cap | $`a`$, $`R`$, $`\log_2(\Gamma_0/a)`$ | $`n_{\rm c}`$; $`\ell_{\rm c}`$ | mean $`\nu`$; $`\nu_Z`$ | $`\chi\nu^2`$, $`\Omega_0`$ | all pass | bits lost; flip |
|-|-|-|-|-|-|-|
| 3 of 5, $`2^{20}`$ | 512; 8; −22.8 | $`10^6`$; 5 | 0.0297; 0.0584 | 80, 110.4 | 0.95 | 1.5; 3.0 |
| 3 of 5, $`2^{24}`$ | 2,048; 8; −26.4 | $`10^6`$; 5 | 0.0453; 0.0819 | 100, 125.7 | 0.96 | 1.5; 2.3 |
| 5 of 7, $`2^{24}`$ | 2,048; 8; −26.6 | $`10^6`$; 6 | 0.0579; 0.1049 | 100, 124.1 | 0.96 | 1.5; 1.9 |
| 5 of 9, $`2^{24}`$ | 2,048; 8; −27.6 | $`10^6`$; 9 | 0.0611; 0.1115 | 100, 127.0 | 0.96 | 1.5; 1.8 |
| 7 of 10, $`2^{20}`$ | 2,048; 8; −22.9 | $`10^6`$; 9 | 0.0631; 0.1145 | 100, 125.6 | 0.96 | 1.5; 1.9 |
| 7 of 10, $`2^{24}`$ | 4,096; 16; −26.8 | $`10^7`$; 9 | 0.0692; 0.1224 | 110, 137.2 | 0.96 | 1.5; 1.7 |
| 7 of 10, $`2^{30}`$ | 4,096; 16; −33.6 | $`5 \cdot 10^7`$; 9 | 0.0681; 0.1212 | 110, 137.3 | 0.96 | 1.0; 1.5 |
| 7 of 10, for $`2^{44}`$ attempts | 4,096; 16; −43.9 | $`5 \cdot 10^7`$; 9 | 0.0681; 0.1223 | 110, 137.3 | 0.96 | 1.0; 1.3 |
| 7 of 13, $`2^{24}`$ | 4,096; 16; −27.8 | $`5 \cdot 10^6`$; 13 | 0.0734; 0.1308 | 110, 139.2 | 0.96 | 1.5; 1.6 |
| 9 of 13, $`2^{24}`$ | 4,096; 16; −28.1 | $`10^7`$; 12 | 0.0786; 0.1372 | 120, 154.8 | 0.96 | 1.0; 1.5 |
| 11 of 13, $`2^{24}`$ | 4,096; 16; −26.5 | $`7 \cdot 10^7`$; 8 | 0.0797; 0.1383 | 120, 152.7 | 0.96 | 1.5; 1.5 |
| 3 of 5, $`2^{24}`$, stock | 2,048; 8; −28.6 | $`10^6`$; 5 | 0.0649; 0.1319 | 70, 86.6 | 0.99 | 0.7; 1.7 |
| 4 of 7, $`2^{24}`$, stock | 2,048; 8; −28.8 | $`10^7`$; 7 | 0.0991; 0.2023 | 70, 86.5 | 0.95 | 0.7; 1.2 |

**Tables 3 and 4.** Rows and the constants that Theorem 1 reads, with $`\Lambda`$ by the formula of section 2, and counts of one party.<sup>[computed](../code/calc/variants/rime_capped_any.py)</sup> The sample $`n_{\rm c}`$ times the rests of a party is held to about $`5 \cdot 10^9`$. This binds at 7 of 10 from $`2^{30}`$ on and at thirteen parties. The models and captions are those of the first file. At two rows that take 0.96 for the chance that all rests pass, a union bound with the exact tail of the norm, splitting on vectors near its bound, gives 0.95.<sup>[measured](../code/calc/variants/rime_capped_any_tail.py)</sup>

## 6. Limits of the claim

### Masks and tags

The answering share behaves differently from the rest. Masks must hide a response given alongside a second holder: without them, it follows the hidden piece with the factor $`1 - (1 - \upsilon)/h`$. A mask cancels between two sessions if its label leaves out both the view and $`\tilde{c}_j`$.<sup>[measured](../code/calc/variants/rime_capped_any_toy.py)</sup> On the protocol without tags, we know of no attack. Their role is to keep flags off views that differ between holders, which the proof would otherwise have to count one by one.

### Builds that derive different challenges

All parties run one code in the game, so the proof can do without $`\tilde{c}_j`$ in the label of a mask. It is there for two builds that derive different challenges from one view, say through keys of the order of different lengths: their tags pass, and without $`\tilde{c}_j`$ their masks cancel.<sup>[measured](../code/calc/variants/rime_capped_any_toy.py)</sup> The sum then contains the hidden piece times one challenge, while a holder has tested its part of the piece against another. No ledger charges this, and the signers do not see Combine fail. Builds that differ after $`\tilde{c}_j`$, in SampleInBall or in which party answers with which piece, escape the label of section 1. The label of the specification and of Table C also contains $`c_j`$, and so catches the first of these.<sup>sketch</sup>

### Pair keys stay secret for ever

In the fixed signer set, a response is public as soon as it is sent. Here, by contrast, a response without its masks, the masks and the keys $`\kappa_{il}`$ must never become known, and this stops the coordinator's test of a single response from carrying over. A pair key lasts as long as the signing key, and labels are public. With $`T - 1`$ corrupt parties, a leak of the key shared by two holders therefore opens all past and future responses in sessions where no third holder takes part, and makes the tags of this pair forgeable. Suppose the corrupt parties spend the counts of all holders on the signer sets that suit them, with no estimate handed over. The opened responses and the releases of the other sessions, with no tag forged, then narrow the hidden piece from the widths $`\hat\sigma`$ to at most $`(3.8, 1.1)`$ at 3 of 5 and $`2^{24}`$, and to $`(0.53, 0.13)`$ at 7 of 10 and $`2^{30}`$. On stock pieces at 3 of 5 and $`2^{24}`$, the best linear estimate is off by at most $`(2.0, 0.74)`$.<sup>[computed](../code/calc/variants/rime_capped_any_limits.py)</sup>

### The store

The tests at a load are for stores that the model leaves out. Without them, someone able to alter a store could change seeds that corrupt parties know. As the noise keys of the party's groups hash these seeds, each load would draw new noises on the same hidden piece, and these average out over many loads. The count of one holder then narrows the piece to $`(3.0, 0.73)`$ at 3 of 5 and $`2^{24}`$, and to $`(0.26, 0.06)`$ at 7 of 10 and $`2^{30}`$.<sup>[computed](../code/calc/variants/rime_capped_any_limits.py)</sup> With the tests in place, a changed store loads only on a guessed mac, or as the whole store of another run of this party, which signs only if its key is certified. The pad prevents failed loads from revealing seeds.<sup>sketch</sup> Nothing of this kind guards the lasting seed, the counts and the digests of item 6, so no one else may write them or read the seed.

### Repeated bytes in key generation

A run of key generation replayed on the same fresh bytes can reach the same pieces, and item 6 denies them a second count on disk. If all honest parties repeat their bytes, corrupt parties can plant a key, and by a clock they can credit one piece with the counts of two keys, as in [the fixed set](../specs/rime-capped.md#10-what-the-caller-must-ensure). Here each further key can also carry new noises, since corrupt dealers can change their seeds while the salt and the hidden piece stay the same; this is the leak described above for a changed store. Unlike in the fixed set, one honest run with no twin is enough to stop any contribution from being cancelled: it echoes one list of commitments before any opening leaves. [The specification's rule (S8)](../specs/rime-capped-any.md#7-counts) is broader than item 6. It marks each round in both ways of keeping counts, and thereby stops such a replay as long as a party keeps these records.<sup>sketch</sup>

### Faults

No step tests the pair keys of signing or a response for faults. In key generation, the specification tests the values under its guard while a run waits. In a session state, it tests only the signer set, against a second copy. [One fault that skips a nonce](../specs/rime-capped-any.md#9-what-the-caller-must-ensure) lets the co-signers learn the answering share from one response. [A fault that puts another party](../specs/rime-capped-any.md#9-what-the-caller-must-ensure) in the place of a co-signer passes if it strikes both copies alike, the place at which a pair key is read, or the list of the tags. It can then name an honest party, let a false tag pass or let two masks cancel, and at $`T = 3`$ one flipped bit can leave a response with no mask. A fault in one copy after the first test of a step can still name an honest party, and no test catches a passing fault that skips a mask, or one in the set from which the rest or the answering share is formed. During a step of key generation, one flipped bit in the holder sets, or seeds that a fault sets to zero, can leave the whole key with $`T - 1`$ cheaters.

### Differences from the fixed signer set

Anyone who reaches a party can spend its count, and $`g`$ spent parties end the key. Open names the signer set, so a spare session can be used by that set only. A party that loses its counts signs no more, while the others carry on as long as $`T`$ remain. A false contribution in key generation [spoils the key](rime-wider.md#51-one-view-and-commitments-before-openings) or leaves its sender a veto, and a false response spoils a session, with no one named. Each key generation whose coins open counts in $`Q_g`$, even one that fails a check. The changes of the first file's section 6 that leave the theorem intact hold here too, with the abort of Game 3 standing in for $`1/p_{\rm pass}`$: shown pairs come from a random function under $`\kappa_i`$, are independent of the pieces, and no lemma reads them in the view.<sup>proof</sup> The length of the keys of the order is no longer left to one party: all parties take it together, and the form or row that the description names sets it. [A separate file](rime-capped-levers.md) carries over the first file's two levers, with a centred row.

## 7. Forms beyond the specification

The specification builds section 1 on nineteen rows, in [the forms that it lists](../specs/rime-capped-any.md#10-beside-the-proof). Sections 1, 2 and 6 go further and allow other rows, including ones at other sizes, a row with *no test* ($`\upsilon = (1, 1)`$ and $`M = 1`$), weights in steps of $`2^{-16}`$, a check and a test on exact rests, a check that counts admitted pairs only, rates in the description, accrual with no bound by the start, item 6 in place of (S8), a take-up by storing, a load without a digest of draws, a signer set from the request and nothing else, more than four slots, and keys of the order of another length. Beyond these, this section adds one more form: a request that joins Sign and Respond. The other differences in that list change only what a party computes locally, or are read as in the specification. Another file covers the levers, and no form admits a dealer.

Tables A, B and C name each value that these forms read differently, in the readings of [the definitions](../specs/definitions.md#descriptions-inputs-and-parameter-sets) and under their rule on messages. Everything else is read as in *the base*, the specification, with its tests and duties, all but (V10) and (S8), which these forms may lack. Where a table differs from the base, as on (V7), (C1), (S4) and (S7), the table prevails. Round 1 and Commit start a new run on fresh bytes whenever a request finds no stored reply, and $`Q_{\rm run}`$ and $`Q_c`$ count them. As in the base, Respond may be repeated with another list, and a request with the same bytes is answered from the store. A message that fails (V2) is not taken and changes nothing, again as in the base, for the test reads nothing but public values. Any other refusal aborts a run of key generation or uses up the state of a session. A refused load or list of certifications closes nothing and may be tried again; its verdict looks only at the party's own store and public signatures.

**Table A.** The row and the description, at round 1 of key generation and at each load.

| What comes in | Read as | Source and test |
|-|-|-|
| the description | trusted | the caller names one for the life of the seed, over a channel that the parties trust; it carries the number of the row, the way of counting and the enrolments that were fixed at set-up |
| form; row | picked | this form; the row of this number on the party's own list, never values from the description or a request |
| digest of the row | formed | from the number and all values of the row, among them $`T`$, $`N`$, $`\upsilon`$, $`M`$, $`K`$, $`n_s`$, the rated pair $`\hat\sigma`$, the length of the keys of the order and the rule on ties; the copy must be equal |
| $`T`$, $`N`$ | formed | from the row, with $`2 \le T \lt N \le 2^{16}`$; the copies must be equal, and $`N`$ enrolments follow |
| sharing | tested | (P1) the sum of section 1 is at most 1 at the $`g`$ of this row, in exact numbers; $`\gamma \gt 0`$; the sizes differ and lie in 1 to $`N - T`$, each with $`v_k \gt 0`$ and a weight for each $`1 \le k' \le \min(k, T)`$ |
| $`M`$, $`\upsilon`$ | tested | (P2) $`M \gt 1`$, or the row has no test; (P3) stock pieces have $`\gamma = 1`$, no groups and $`\upsilon = 0`$ |
| budgets | tested | (P4) on grid pieces $`1/\sigma_b^2 + g\Pi_b \le 1/\hat\sigma_b^2`$ in each part, in exact numbers, with $`\Pi_b`$ formed from $`\upsilon_b`$, the widths and the bound that the ledger reads, as in section 3 of [the first specification](../specs/rime-capped.md#3-parameters), and no budget is negative |
| keys of the order, rule on ties | tested | (P5) equal keys drop the attempt, on keys of four bytes or more, or a tie at the edge of the set drops it, on keys of one byte or more; no other rule is taken |
| all other values of the row | trusted | on the conditions listed below the table |
| by a clock, four rates and two dates | tested | at round 1 only: (P6) no rate is negative, the start lies before the end, and each rate times the time between them, in exact numbers, is at most its bound in the row, which is that of one party; rates and amounts are in the units of Qa, Q, B1 and B2; (P7) the start has passed on a clock that is never ahead |
| enrolments, own place | as the base | (V1) |
| holder sets, dealers, groups, places, signer sets of the check | formed | from $`T`$, $`N`$ and the sizes of the row |

The other values of the row include the size of $`M`$, the four bounds, $`K`$, $`n_s`$, widths, grids, scores, $`\mathsf{S}_0`$, $`m_0`$, $`\chi`$, $`\vartheta_b`$, $`\Omega_0`$, the sample, levels and counts of the check, $`\ell_{\rm c}`$, normalisers, the rating of $`\hat\sigma`$ and the widths of integers. They are trusted on the condition that whoever writes the row:

- fulfils each premise of sections 1 and 2 and of the first file's sections 1, 2 and 5 at its $`T`$ and $`N`$, and reads each term of Theorem 1 there, including $`\varepsilon_A`$ at one party's widths;
- complies with the list that the program of the base's section 11 tests, whose target for the bits lost is 0.7 on stock pieces and at most 1.5 on grid pieces, except for $`n_s \le 4`$, $`\mathrm{lm} \gt 0`$, $`0 \lt \mathrm{f1}, \mathrm{f2} \lt 1024`$, steps of $`2^{-12}`$, the bounds on $`\epsilon_1`$, $`\epsilon_{\rm n}`$ and $`\varepsilon_{\rm good} + \varepsilon_Z`$, with no test the items on the check, and the widths of integers, which it reads at its own;
- places $`\nu_\delta`$ in the levels where the check reads rounded rests;
- takes $`J`$, $`\mathsf{P}`$ and $`\eta`$ from the base;
- lets no integer wrap, and writes a set or a number of a party in one form that holds $`N`$.

(P1) to (P5) catch some false rows only. A row with $`M`$ just above 1 passes them and leaks the piece. Table 3 prints rounded values, and a row carries $`\hat\sigma`$ rounded down.

**Table B.** The last round, the store and the take-up.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| round 8 | openings; $`\mathbf{t}`$, record, identifiers | as the base | (V2), (V5) |
| | whether the check runs | formed | from the row; only a row with no test leaves it out, and there no noise, estimate or rest is formed |
| | the rest that the check reads | formed | exact, or rounded to the grid only if the row says so, as a value under its digest |
| | pairs; admission | formed | from $`F`$ under $`\kappa_i`$; by the function that Sign runs, or each pair that passes counts |
| | the verdict | formed | one bit for all rests; the pairs may show beside it, and shifts, hits and verdicts on single rests do not |
| store | digests of earlier entries, on disk | formed | from the own disk; (P8) the digest of the own entry of round 1 is not among them; this test and the write of the digest are one act over all runs and processes, before any other write; digests stay for good, also after a key is erased; by a clock none is kept |
| | what is filed under gid and party | as the base | (S1) and section 9 of the base: store and counts at zero replace nothing; if either stands, the run ends and takes up no key |
| | load or take up at once | trusted | the caller; on disk, a process that takes the key up by storing takes the lock of (S2) before it writes the counts, and keeps both to its end |
| | the certification | formed | it leaves after the last write |
| load | description, record, view, box | as the base | (V8) but for the signatures, which the row on certifications tests, and (V9), with Table A |
| | pieces, noises, keys | formed | from seeds, salt and places |
| | the code that draws them and, if the check counted admitted pairs only, the code that admits | trusted | it is the code of round 8, since no digest of draws is tested |
| take up | gid | picked | the caller; the gid formed from the stored record must be equal, and "once" reads it; once in a process, by storing or by a load, and no load follows a take-up |
| | counts, on disk | as the base | (S2), (S3); after storing too, it reads them from the disk under its lock |
| | amounts, by a clock | formed | each rate times *elapsed* of (S4), counted from this take-up and rounded down; an amount rises only while *late*, read after *elapsed*, is at most the end date, and is never lowered; processes as in (S5) |
| | certifications | tested | from anyone; $`N`$ signatures, each under the key at its place in the stored description, on the string of round 8 under the identifier that the party forms, with no receiver since all get one string; in each process, before its first Commit under this key |
| erase | gid | picked | the caller; store and counts go, digests stay, and the process takes this gid up no more |

**Table C.** A session.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | row, $`\upsilon`$, $`M`$, $`K`$, $`n_s`$, whether a shift is tested | formed | from the key that the state names; no request names a form |
| Open | $`S`$ | picked | (C1), from the request |
| | counts, ledger, slots | as the base | (C2), also with no test |
| Refine | keys of the order | formed | at the length and under the rule on ties of the row |
| Sign, no test | seeds; tags | as the base | (C7), (C9), before a flag or a response leaves |
| | challenge, flag | formed | the flag is 1 just if the attempt is live and its challenge passes both filters; no rest, $`\Omega`$ or coin is read |
| Respond | attempts | picked | (C8); the state counts its responses and stops at four, since $`n_s`$ may pass four |
| | charge | as the base | Charge on $`(I_j, c)`$, in the act of (C8) and in the units of B1 and B2, which hold no $`\upsilon`$; on each row with $`\upsilon \ne 0`$, also with no test |
| | label of a mask | as the base | from $`\mathit{vw}''`$, $`j`$, $`\tilde{c}_j`$ and $`c_j`$ |
| Sign with Respond | seeds, tags; attempts | as the base; picked | with no test one request may hold both, under a step byte of its own; the two steps run in this order with all their tests, (S3), (S6) and the host's duties count it as a step 6, the reply holds the responses alone, and a refusal sends nothing |
| coordinate, CheckRecord, verify | all values | as the base | with Table A for (V1), but for the own place and the clock; the coordinator asks a state for four responses at most, and with no test it can form the flags itself |

### Free fields

These forms introduce no free fields. The seeds and contributions of corrupt parties, the pairs of other signers and both sums are left free, the way Lemmas 1 and 3 and Games 1 to 3 treat them. Free too is the cue, which is read only by the echo and by the search for a stored reply. The proof covers all rates and dates that (P6) and (P7) allow in the one description, and if rates are zero or the end date has already passed, the key never signs. The processes of a party have disjoint lives, each beginning after the start. From this, their amounts add to at most the bounds, and the premise on counts holds. With no test all shifts are 0. Game 4 then has no rest to read, all coins are set and the flags are public. Lemma 3 charges nothing for flags and releases. The reason is that a release then has exactly the distribution of Lemma 2 (c) in the first file. The other hops do not change. Game 8 appeals to (C7) and (C9), whereby one challenge input is fixed when a view is complete. Lemma 4 calls on the filter on peaks for $`\mathbf{D} - \mathbf{E}`$ and on the ledger for the pool. Game 12 reads (P1) and (P4). The solver programs every live attempt of a complete view, and no coin gets flipped. A joined request is two successive requests.<sup>proof</sup>

### What dropped rules give away

[A toy](../code/calc/variants/rime_capped_any_inputs.py) goes through the moves of Table 5. Those on estimates, orders and the forgery run at 3 of 5 at full size, and the others on one polynomial of degree 8 in each part, with challenges of three terms and $`\eta = 1/2`$, largely at 2 of 3.<sup>[measured](../code/calc/variants/rime_capped_any_inputs.py)</sup>

**Table 5.** Moves of a lying coordinator beside $`T - 1`$ corrupt parties. Each worked with the rule of its row dropped. *The count* is one of the four bounds of one holder on one hidden piece. Some moves need more than the game allows: a false row or two rows under one number on the lists, a description that does not fit the row, two builds, repeated bytes, a changed disk, a copy or a second live process.<sup>[measured](../code/calc/variants/rime_capped_any_inputs.py)</sup>

| Table | Rule dropped | What showed or passed |
|-|-|-|
| A | $`T`$ from the row | all pieces of a certified key |
| A | $`N`$ from the row, with no test; (P4) | the hidden piece narrowed past $`\hat\sigma_1`$ at a root |
| A | the digest of the row | the hidden piece, from two estimates on one stream of noise, which the game hands out |
| A | the sum in (P1) | the estimates left under 0.8 of the variance |
| A | (P2), at $`M = 1`$ and $`\upsilon = 0.1`$ | an estimate of the hidden piece that errs by under half of $`\hat\sigma_1^2`$, inside the counts |
| A | (P3), with no test | an estimate of a stock piece that errs by a variance under 1, against 6.7 |
| A | the sign in (P4), with no test and at $`\upsilon = 0.3`$ | a certified key with pieces narrower than $`\hat\sigma`$ |
| A | (P5), with no keys and the lower place first | over 0.55 of the refined places in the first half of their row |
| A | (P6), for each rate; (P7) | the count |
| B | the check by the row | a certified key with a rest that fails the check |
| B | shifts that do not show | the second part of the hidden piece, from the pairs that pass among 160 |
| B | (P8); the entry in the digest, with gid in its place; test and write in one act, between twins; the digest before any other write, together with the certification after the last write, at a crash; digests kept for good | the count, on repeated bytes |
| B | gid formed at a load, with a store filed under a second name; the lock at storing; the end at a filed key together with counts read from the disk; one take-up, where older states keep their counts; accrual from the take-up; the end date; the monotone clock, with a date that runs ahead and falls back | the count |
| B | the certifications | 20 responses under a key at which another holder failed its check and certified nothing, so that Lemma 1 does not cover it |
| C | the form from the row; with no test, the ledger at Open; the charge | the first part of the hidden piece, rounded, from 1,100 responses |
| C | the length of keys from the row; the same, with no challenge in the label of a mask | no signature in 16 honest sessions; a sum with no mask on unequal challenges |
| C | (C7) with no test, in two requests and in one | a forgery on a new message |
| C | the filter on peaks, with no test | a response on a challenge over the peak |
| C | slots that differ; open slots, with attempts not erased; one unit for charge and bound, at $`\upsilon = 0.3`$ | the budget at a root |
| C | four responses | a fifth response from one state |

In the forgery the corrupt signers pick their second seeds after the holder's Reveal, until its challenge equals that of a new message on the holder's point. The toy's verifier reads three bytes for SampleInBall. At full size such a match of challenges takes about $`2^{113}`$ hashes on each side, the square root of the $`\binom{256}{49}2^{49} \approx 2^{225}`$ challenges. Either the end at a filed key or counts read from the disk stop the copy, and either the certification after the last write or the digest written first stops the move at a crash. The proof reads the erasure of attempts and (C9). If all parties repeat their bytes, two moves pass under all rules, a planted key and a second count by a clock, and a mark on each round as in (S8) stops both (section 6). Two more moves outside the premises pass: the move on (P2) at $`M = 1.001`$, and a second live process by a clock.

## 8. The Lean model, open steps and credit

### What Lean covers

[Lean](../lean/RimeCapped/Any/Main.lean) proves forms of Lemmas 1 to 4 (of Lemma 2, all but (a)), and Theorem 1 from Game 3 on, for one key generation. The key is ideal: the matrix is uniform apart from $`H`$, pieces and noises are independent, all estimates are shown, the other images are fixed before the hidden one is shown, and $`F`$ under the keys of holders is random. Oracles are typed and classical, one fixed set $`C^\ast`$ is all corrupt, the true counts stand in for those that each holder keeps, and samplers and tests are premises. It counts all moves for Commits, reads the premise on draws for a whole piece, noise or attempt, and has other small terms, which [its statement](../lean/RimeCapped/Statement/Any/Bound.lean) spells out. On grid pieces it arrives at MLWE with continuous errors, by way of a distinguisher in exact arithmetic.

For any sound test the nineteen rows of the specification fulfil the premises on parameters, with $`Jp_{\rm ok} \le 4`$. For draws within $`2^{-59}`$ per attempt they have $`\varepsilon_{\rm good} + \varepsilon_Z \le 2^{-124}`$ and the bits lost of the specification's Table 6, at the advantage $`2^{-204}`$, without the flip, and at estimated pass rates that no claim joins to a chance.<sup>Lean</sup>

[Witnesses](../lean/RimeCapped/Witness/Any/Main.lean) sign on small sharings. Controls drop the masks, the view in their labels or the tags. For any samplers and tests, without masks each response that comes is clear; without the view the masks of two responding sessions cancel; without tags Sign passes at the other signers even though one holder was told that no attempt is live. For a zero matrix and key with a constant hash, these runs reach responses or flags with positive chance at fourteen rows. Since no rate is shown, neither is any chance above what the holders with all rules allow. The forms in which flags and responses are sure hold only on a toy whose tests and coin always pass, which the premise on draws excludes. None gives a signature at a row.

Key generation, the store and its load, the price of $`F`$ and its keys, the case $`M = 1`$ and Corollary 1 are outside Lean. No claim shows that the tests and samplers of the specification satisfy the premises, or extends the bound to bytes.

### Open steps

Three caveats of [the proof for one signer set](rime-capped.md#machine-checked-parts-and-scope) recur here. The reductions draw real Gaussians, rates of combining are not proved, and the proof does not cover quantum queries, the strong form or bound sessions. Two steps concerning integers are open.

- **Rows at other sizes.** [The specification](../specs/rime-capped-any.md) writes key generation, tests, check and rows in integers for 2 of 3, 3 of 5, 5 of 9 and 7 of 10, and [names each place](../specs/rime-capped-any.md#10-beside-the-proof) where it differs from this file. For the other sizes of section 5 there are no such rows.
- **The exponent at 7 of 13.** At this size a rest has the denominator $`105 \cdot 2^{22}`$, where 105 is the odd part of $`\mathrm{lcm}(1, \dots, 7)`$, even with weights in steps of $`2^{-12}`$, and with it the bound on the exponent of the test exceeds 128 bits.

### Credit

In Rime, and in this form with it, each signer tests its own share of the key and the stock verifier accepts the result, which is the shape that Borin, Celi, del Pino, Espitau, Niot and Prest gave the split test ([ePrint 2025/1166](https://eprint.iacr.org/2025/1166), withdrawn in 2026 and continued as *Mithril*). Starting from the pieces and group estimates of [the ramp](rime-wider.md#42-key-generation-in-steps), this file adds signing by any $`T`$ of $`N`$: a test on one share with an answer on another, and masks and tags between signers. The file [credits.md](../credits.md) has further credits.
