# Graupel under adaptive corruption, against quantum queries

This file contains a proof that Graupel keeps its lattice factors under adaptive corruption of parties and superposition queries to the random oracles. Theorems A, B, C and F of [the adaptive proof](adaptive-graupel.md) are lifted to this adversary. The games, symbols and tools are borrowed from that proof and from [the static quantum lift](graupel-quantum.md), which should be read first. The protocol is left as it is. The bounds are stated in terms of the same advantages as the classical theorems, and the lattice problems appear with their factors and powers unchanged. Differences appear in the small terms and in the factor on the ML-KEM term. We apply the rules of [the quantum lift](quantum-lift.md), handle the step on ML-KEM with [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem), and compute the numbers with [one script](../code/calc/security/adaptive-quantum-graupel.py), unless their mark names another. No quantum bound is given here for disputes, for the variant with spare signers or for the form with padded uploads.

Corrupting a party discloses its keys, seeds and openers, so no string of these kinds is hidden permanently. The classical proof breaks off whenever one of them is queried before it is disclosed. Against superposition queries, each of these stopping points becomes one application of one-way to hiding, on an input set that shrinks as parties are corrupted. The order of these applications is fixed by the fact that each kind of string hides the next. Seeds hide ML-KEM secrets, ML-KEM secrets hide pair keys, pair keys hide gate values, and gate values hide openers. We make each of these steps once, jointly for all sessions and keys, before the proof guesses an uploader. Besides another step of this kind, for the unlock strings, and the search for bad weights in Theorem 4, the other steps involve classical messages, fresh values at fresh points and reductions that forward queries. They therefore leave the lattice problems with the factors and powers of the classical theorems.

- **With a dealer** none of the advantages loses a bit (Theorem 1). Three searches for a 32-byte string are summed inside one root, costing 3.1 bits on the small terms over the static bound. The strong form also holds.
- **With the real key generation** both parts of Theorem B hold with their factors intact (Theorem 2). The ML-KEM term is multiplied by $`c_D^2 + 1`$, a factor worth 7.6 bits at depth $`2^{40}`$ and 8.9 at $`2^{64}`$. [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem) is the source of this factor. A constant in its place is neither proved nor ruled out.
- **Resharing** introduces no new step, but the search for a pair key now counts all keys of one pair of positions, whether they belong to sessions or are stored (Theorem 3). The classical proof counts two, by way of a lemma whose quantum version we do not have ([section 9](#9-why-all-keys-under-a-name-count)). The cost is about 18 bits on the small terms at $`2^{22}`$ resharings, and these terms are still smaller than the ML-KEM term.
- **Key files are whole**, and the price is a search for bad weights (Theorem 4). For $`2^{128}`$ queries in $`2^{64}`$ layers, the term for that search is $`2^{-102}`$ at 17 of 25 and $`2^{-32}`$ at 67 of 100, and it becomes vacuous at 65 of 128.

**Table 1.** Factors on the advantages. The core is MLWE and SelfTargetMSIS. The powers come on top. The last row already holds its added powers, taken at an advantage of $`2^{-128}`$. Most terms stand under roots that are squared again. With a dealer, at $`2^{128}`$ queries in $`2^{64}`$ layers, an MLWE advantage that equals the small terms gives a bound 2.2 bits above it. On a much larger one the roots cost nothing that shows.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup>

| | core | table; lock; generator | engine | $`\mathsf{MLWE}_6`$ | ML-KEM |
|-|-|-|-|-|-|
| static, dealer | 1 | 1; 5; 60 | | | |
| Theorem 1 | 1 | 1; 5; 60 | | | |
| static, no dealer | $`Q_{\rm kg}`$ | $`Q_{\rm kg}`$ times these | $`Q_{\rm kg}\mathsf{Eng}`$ | $`2^{12}Q_{\rm kg}`$ | $`Q_{\rm ct}`$ |
| Theorem 2(a) | $`TQ_{\rm kg}`$ | $`TQ_{\rm kg}`$ times these | $`TQ_{\rm kg}\mathsf{Eng}^\circ`$ | $`2^{12} + 32TQ_{\rm kg}`$ | $`(c_D^2 + 1)Q_{\rm ct}`$ |
| Theorem 2(b) | $`T^{0.006}Q_{\rm kg}`$, and 0.4 bit | $`2.33TQ_{\rm kg}`$; as in (a) | about $`3.3TQ_{\rm kg}\mathsf{Eng}^\circ`$ | about $`2^{12} + 105TQ_{\rm kg}`$ | $`(c_D^2 + 1)Q_{\rm ct}`$ |

*Words.* A party *falls* when it is corrupted adaptively.

## 1. Model and counts

The games are those of the adaptive proof: sections 3 and 4 for a dealer and section 6.1 for places and committees, in [the leak class](adaptive-tools.md#1-the-game) *history*. *Honest* means not fallen so far. Honest parties and all messages are classical. The adversary makes $`Q`$ queries in superposition in $`D`$ layers, to $`F`$, $`G`$, $`H`$ and $`\mathsf{Xof}`$ together, where $`F`$ is the PRF as a random oracle. SHA3-512 and ML-KEM's SHA3 calls are fixed functions. The number $`n`$ counts all classical calls: those of the adversary, of honest code (also where a game later reads a private table) and of the last verifications, those for $`Q_{\rm ct}`$ encapsulations and their keys, and 48 more for each attempt. Put $`s = Q + n`$ and $`u = \sqrt{DQ}\,2^{-128}`$.

*Pairs* $`(x, e)`$, $`\mathsf{N}(\varepsilon)`$, $`\mathsf{SR}`$ and $`\mathsf{Col}`$ are those of [section 1 of the static lift](graupel-quantum.md#1-model-and-notation), at this $`n`$. Each advantage is that of a quantum reduction that runs the adversary once. Four counts are new or read anew.

- $`\bar{Q}_b`$ caps the blocks, counted as for $`Q_b`$, over all keys, and $`n_{\rm fr} = \bar{Q}_b + Q_{\rm run}`$.
- $`\bar{Q}_{\rm rs}`$ caps the runs of resharings that honest places start under one number of the session, over all keys, failed ones included. Put $`m_{\rm s} = \min(2Q_{\rm kg} + 2\bar{Q}_{\rm rs}, Q_{\rm ct})`$.
- $`Q_{\rm sh}`$ caps the dealings and the values of $`\mathsf{sid}`$ or $`\mathit{rid}`$, over all keys, under which an honest place stores a share.
- $`Q_{\rm ct}`$ sums, over all ML-KEM keys that honest places draw, a [cap of at least 1 on the honest encapsulations to the key](adaptive-late-committees.md#4-keys-caps-and-copies), which is set before the key is shown. Each unit of a cap is a *slot*, and $`Q_{\rm ct}`$ has no bound here.

Let $`\mathsf{KEM}`$ be the IND-CCA advantage against ML-KEM-1024 with one challenge, beside $`H`$ and $`\mathsf{Xof}`$. With $`c_D`$ of Theorem K1, $`\mathrm{Kem} = Q_{\rm ct}\mathsf{KEM}`$, $`\mu' = 2^{-256}/(1 - n2^{-256})`$ and $`8DQ\mu' \lt 1`$, put

```math
A = \frac{2Q\mu'(1 + \mathrm{Kem})}{1 - 8DQ\mu'}, \qquad x_K = c_D\sqrt{\mathrm{Kem}} + 4\sqrt{DA}, \qquad E = \Big(2\sqrt{DA} + \sqrt{2n\mu'(1 + \mathrm{Kem} + 4DA)}\Big)^2 .
```

With no advantage, $`x_K \approx 5.7u`$ and $`E \approx 8u^2`$.

## 2. The theorems

All four share one inner bound, for the games from smudging on. Let $`x_i`$ and $`e_i`$ sum the entries of group $`i`$ in Table 2, and put

```math
\begin{aligned}
\mathsf{W} &= (F_1Z)^{1 - 1/4096}, \qquad Z = \mathsf{Adv}_{\rm ok} + \mathsf{Adv}_{\rm circ} + 2^{-566} + (\sqrt{Z'} + x_3)^2, \\
Z' &= 5\mathsf{Adv}_{\rm lock} + 60\mathsf{Adv}_{\rm seed} + e_3 + F_2\big(F_3(2^{-199} + F_4\mathsf{core})^{449/450} + 2^{-136.7}\big), \\
\mathsf{core} &= p_{\rm key}^{-1}\big(\mathsf{Adv}_{\rm mlwe} + F_5(\sqrt{\mathsf{Adv}_{\rm stmsis} + e_4} + x_4)^2\big),
\end{aligned}
```

with $`F_1`$ to $`F_5`$ of the [signing proof](graupel.md#3-the-theorem). If opened attempts count as signed, then $`F_5 = 1`$ and $`x_4 = e_4 = 0`$ for plain forgery. The ending on a stock key drops $`\mathsf{Adv}_{\rm mlwe}`$ and puts $`\mathsf{Adv}_{\rm ko}`$ for $`\mathsf{Adv}_{\rm stmsis}`$.

**Theorem 1** (a dealer). In the model of Theorem A, for both notions and both endings, also after the tampering if Hypothesis E covers each table that passes its abort,

```math
\Pr[\text{forgery}] \le \mathsf{CR} + \mathsf{Col} + \epsilon_E + \big(\sqrt{\mathsf{W} + e_1} + x_1\big)^2 .
```

A key from 32-byte seeds adds $`\mathsf{N}(2^{-256})/p_{\rm key} + 2^{-256}`$, as in the static lift. The reference dealer's seed adds $`\mathsf{N}(2^{-512})`$, beside $`2^{-160}`$, the factor $`\exp(2^{-37})`$ and $`\mathsf{Adv}_{\rm ok}`$ at $`D_{3.2}`$, under the four premises of its theorem, the correct-evaluation assumption in its wide form among them.<sup>[proof](graupel-dealer.md#2-the-theorems)</sup> Let the picked point of a released attempt be that of its least signer that never falls. Then [strong forgery](graupel-strong.md#1-the-notion) adds $`\mathsf{Adv}_{\rm msis}`$, and marks by $`\tilde{c}`$ add $`2^{-257}`$ to $`Z'`$.<sup>[proof](#4-signing)</sup>

For the other theorems put $`\mathsf{Out}(y) = \big(\sqrt{(\sqrt{y + e_2} + x_2)^2 + e_0} + x_0\big)^2`$.

**Theorem 2** (real key generation). Take the model of Theorem B, and $`\mathsf{Adv}_{\rm ok}`$ at $`D_{3.2}`$. (a) With $`F_{\rm tab}`$, $`F_{\rm eng}^\circ`$, $`\mathsf{Eng}^\circ`$, $`F_{\rm sp}`$, $`F_{\rm sh}`$ and $`\epsilon_\Gamma`$ as there,

```math
\begin{aligned}
\Pr[\text{win}] &\le \mathsf{CR} + \mathsf{Col} + 2^{12}\mathsf{MLWE}_6 + \mathsf{Out}\big(F_{\rm tab}TQ_{\rm kg}U\big), \\
U &= 32\mathsf{MLWE}_6 + 2^{-130.7} + F_{\rm eng}^\circ\Big(\mathsf{Eng}^\circ + 2^{-130.16} + F_{\rm sp}\big(F_{\rm sh}(\epsilon_E + 2^{-183} + \mathsf{W} + \epsilon_\Gamma)\big)^{639/640}\Big).
\end{aligned}
```

(b) The bound also holds with $`\mathsf{core}`$ in $`Z'`$ replaced by $`(\sqrt{V + e_5} + x_5)^2`$, for

```math
V = 2^{-158.9} + \frac{2^{0.0002}}{p_{\rm bit}}\Bigl(\mathsf{Adv}_{\rm ok} + \mathsf{Adv}_{\rm circ} + 2^{-132.3} + (p_{\rm nrm} + 2^{-20})\mathsf{core} + \bigl(F_{\rm bk}(\mathsf{Eng}^\circ + 32\mathsf{MLWE}_6 + \mathsf{core}/T)\bigr)^{639/640}\Bigr).
```

In the ending on a stock key, part (b) has $`\mathsf{Adv}_{\rm ko} + 2^{-255}`$. [At the release](graupel-release.md#2-the-theorems) both parts and the strong form take $`2^{-344}`$ more, and slower reductions in the term $`2^{12}\mathsf{MLWE}_6`$. The strong form, with *answered* for *released*, adds $`\mathsf{Adv}_{\rm msis}`$ to $`\mathsf{W}`$ in $`U`$.<sup>[proof](#5-sessions-and-strings-once-for-all-keys)</sup>

**Theorem 3** (resharing). In the model of Theorem C, Theorem 2 holds as it stands with up to $`2^{22}`$ resharings of the key. For a dealt key that is stored with a covered committee, the notions of Theorem 1 have the bound $`\mathsf{CR} + \mathsf{Col} + \epsilon_E + \mathsf{Out}(\mathsf{W})`$, with its added terms for seeds and for the strong form.<sup>[proof](#8-resharing-and-key-files)</sup>

**Theorem 4** (key files are whole). The claims of Theorem F fail with chance at most the bound of Theorem 2 at $`F_5 = 1`$, with $`2^{-130.16}`$ raised by $`\mathsf{n}_{\rm kg}2^{-277.8} + \epsilon_{\rm wt}`$, where

```math
\epsilon_{\rm wt} = \Big(\sqrt{\mathsf{N}(\mathsf{n}_{\rm rs}2^{-320}) + (s + n)Q_{\rm run}2^{-512}} + \sqrt{sQ_{\rm run}2^{-512}}\Big)^2 + 2^{-22000} .
```

For a dealt key the bound is that of Theorem 3 with $`\mathsf{W} + \epsilon_{\rm wt}`$ for $`\mathsf{W}`$.<sup>[proof](#8-resharing-and-key-files)</sup>

**Table 2.** Each step of Theorems 1 to 3 that counts queries, apart from those on the seeds of a dealer. A row with a mass $`W`$ has the pair $`(\sqrt{sW}, (s + n)W)`$, or $`(\sqrt{sW}, sW)`$ in groups 0 and 4. Rows marked 1, 2 stand in both groups, with $`Q_b`$ in group 1 and $`\bar{Q}_b`$ in group 2. Rows with a semicolon give each group an entry of its own.

| Group | Step | Rule | $`x`$ | $`e`$ |
|-|-|-|-|-|
| outside | equal commitments, coins, $`\mu`$ or $`\mathit{tr}`$; two openings of one commitment | Collide | | $`\mathsf{Col}`$ |
| 0 | seeds of runs and batches, and the keys under them | Lemma 1, three times | $`2.01\sqrt{DQn_{\rm fr}}\,2^{-192}`$ | $`2.01nn_{\rm fr}2^{-384}`$ |
| 0 | failures; equal or early ciphertexts, keys and nonces | none | 0 | $`Q_{\rm ct}2^{-174.7} + Q_{\rm ct}^22^{-255.9} + 2^{-375}`$ |
| 0 | slots, only if caps differ | Reprogram lists | $`W = Q_{\rm ct}2^{-256}`$ | |
| 0; 2 | ML-KEM secrets | Theorem K1 | $`x_K`$ in group 2 | $`\mathrm{Kem} + E`$ in group 0 |
| 1 | pair keys and batch strings | Lemma 1 | $`2u`$ | $`n2^{-255}`$ |
| 2 | pair keys of sessions | Lemma 1 | $`2u\sqrt{m_{\rm s}}`$ | $`nm_{\rm s}2^{-255}`$ |
| 2 | stored pair keys | Lemma 1 | $`2u\sqrt{Q_{\rm sh}}`$ | $`nQ_{\rm sh}2^{-255}`$ |
| 1, 2 | gate values $`\kappa_i`$ | Lemma 1 | $`2u`$ | $`n2^{-255}`$ |
| 1, 2 | late openers, of batches and sessions | Lemma 1 | $`2\sqrt{DQQ_b}\,2^{-192}`$ | $`nQ_b2^{-383}`$ |
| 1, 2 | a second opener | Search | 0 | $`\mathsf{N}(Q_b2^{-512})`$ |
| 1, 2 | foreign commitments are read | Small range | $`\mathsf{SR}`$ | 0 |
| 1; 2 | equal strings, tags, cuts; in group 2 also zero keys | none | 0 | $`2^{-250.8}`$; $`\bar{Q}_b^22^{-378.9} + 2^{-182.4}`$ |
| 3 | ranked points; matrices of the lock | Reprogram lists | $`W = Q_s2^{-6128.8}`$; $`Q_s2^{-380}`$ | |
| 3 | unlock strings | Lemma 1 | $`2u`$ | $`n2^{-255}`$ |
| 3 | coins; block names; streams | Reprogram lists | $`W = Q_b2^{-512}`$; $`Q_b2^{-512}`$; $`Q_b2^{-384}`$ | |
| 3 | the constants of the static lift | none | 0 | $`2^{-256.9}`$ |
| 4 | true values at ranked points | Reprogram lists | $`W = Q_s2^{-6128.8}`$ | |
| 5 | the seed of $`\mathbf{A}`$ | Reprogram lists | $`W = 1.01 \cdot 2^{-256}`$ | |
| in $`U`$ | tosses and coins of key generation | [few bad coins](graupel-quantum.md#3-tools) | 0 | $`2^{-230}`$ each, inside the constants |

When there is a dealer, the roots for pair keys, gate values and unlock strings sum to about $`6u`$, which puts the bound near $`36u^2`$. For comparison, the static bound is near $`4u^2`$ beside $`\mathsf{Adv}_{\rm prf}`$. When there is none, $`TQ_{\rm kg}`$ is charged only to the unlock strings. For one key at $`Q = 2^{128}`$, the terms other than advantages are 20 to 25 bits under the [search over challenges](quantum-lift.md#7-what-does-not-lift) that the core holds for any ML-DSA-65 key, a gap that narrows to 4 bits at $`2^{22}`$ resharings. For $`Q = 0`$ the classical theorems are tighter, $`\mathsf{SR}^2`$ being cubic in $`n`$.

**Table 3.** Binary logarithms of the bounds with all advantages at zero, at $`n = 2^{90}`$, $`Q_s = 2^{60}`$, $`Q_b = \bar{Q}_b = Q_{\rm run} = 2^{64}`$, $`Q_{\rm ct} = 2^{38}`$ with equal caps, $`Q_{\rm kg} = 1`$ and $`\epsilon_E = 2^{-130.9}`$. The last column has $`2^{22}`$ resharings, each run once, and the one before it none. Part (b) gives the same figures within 0.3 bit. The last two rows give the $`Q`$ from which a bound passes 1.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup> The void points cover these terms only. [The search among challenges](quantum-lift.md#7-what-does-not-lift) voids the bound on forgery once $`DQ`$ approaches $`2^{225}`$ for one key, from roughly $`Q = 2^{161}`$ at $`D = 2^{64}`$, and under Theorems 2(a) and 3 once $`TQ_{\rm kg}DQ`$ does.<sup>estimated</sup>

| $`\log_2Q`$ | $`\log_2D`$ | static, dealer | Theorem 1 | static, no dealer | Theorem 2(a), $`T = 2`$; 17; 67 | Theorem 3, $`T = 17`$ |
|-|-|-|-|-|-|-|
| 64 | 40 | −130.9 | −130.9 | −128.8 | −127.8; −124.7; −122.8 | −123.1 |
| 64 | 64 | −125.9 | −122.8 | −125.4 | −120.0; −119.0; −117.9 | −101.5 |
| 96 | 64 | −93.9 | −90.8 | −93.6 | −88.0; −87.1; −86.1 | −69.5 |
| 128 | 40 | −85.9 | −82.8 | −85.6 | −80.0; −79.1; −78.1 | −61.5 |
| 128 | 64 | −62.0 | −58.8 | −61.7 | −56.0; −55.1; −54.1 | −37.5 |
| void from | 40 | 214.0 | 210.9 | | 207.2 at $`T = 17`$ | 189.5 |
| void from | 64 | 190.0 | 186.9 | | 183.2 at $`T = 17`$ | 165.5 |

**Table 4.** The bound of Theorems 2 and 3 at $`Q = 2^{128}`$, with $`\mathsf{KEM}`$ priced by a search for the 32-byte message at $`4u^2`$ and all other advantages at zero. Each cell gives depths $`2^{40}`$ and $`2^{64}`$. Slots are counted as ciphertexts that are made, and the static column leaves out its five PRF terms.<sup>[estimated](../code/calc/security/adaptive-quantum-graupel.py)</sup>

| Setting | $`\log_2Q_{\rm ct}`$ | without $`\mathsf{KEM}`$ | with it | static, with it |
|-|-|-|-|-|
| 17 of 25, one key generation | 9.2 | −79.1; −55.1 | −69.1; −43.9 | −76.8; −52.8 |
| 67 of 100, one key generation | 13.3 | −78.1; −54.1 | −65.1; −39.8 | −72.7; −48.7 |
| 17 of 25, $`2^{15}`$ resharings | 25.9 | −68.4; −44.4 | −52.5; −27.2 | −60.1; −36.1 |
| 17 of 25, $`2^{22}`$ resharings | 32.9 | −61.5; −37.5 | −45.5; −20.2 | −53.1; −29.1 |
| 65 of 128, $`2^{22}`$ resharings | 37.6 | −61.4; −37.4 | −40.8; −15.5 | −48.4; −24.4 |

Among the terms of Table 4, which leave out the core, the ML-KEM term dominates once keys are generated with no dealer. With it the five rows pass 1 from about $`2^{197}`$, $`2^{193}`$, $`2^{181}`$, $`2^{174}`$ and $`2^{169}`$ queries at depth $`2^{40}`$, and 25 bits sooner at $`2^{64}`$. The search over challenges in the core reaches 1 at about $`2^{185}`$ and $`2^{161}`$ queries, before the first two rows and after the last three.<sup>[estimated](../code/calc/terms/product_form.py)</sup> According to [the margins](adaptive-quantum-kem.md#7-majority-moulin-recomputed), the reserve of ML-KEM-1024 over ML-DSA-65 has room for $`2^{45.6}`$ slots at circuit depth $`2^{40}`$ and for $`2^{22.7}`$ at $`2^{64}`$.<sup>[estimated](../code/calc/security/adaptive-quantum-kem.py)</sup> So the slots of all rows of Table 4 fit in the first reserve, and those of the three rows with resharings pass the second by 3.2, 10.2 and 14.9 bits. [Phases](adaptive-quantum-kem.md#6-phases-no-depth-at-all) can take the place of weak tests when only a few places are corrupted.

## 3. Tools

All games are *still*, aborts read only messages, draws, tables and honest calls, and written points stay written, as in [section 3 of the static lift](graupel-quantum.md#3-tools). One point is added. A fall shows coins, and the game writes them into $`F`$ or $`G`$ at that time. These values are part of the leak, so they count as messages, and all that is unread comes from uniform tables that no later step changes. So each exact step, ratio and Rényi bound on the game's draws holds against the shadow, also where it changes the distribution of values that are written at a fall. This covers Lemmas 1(a), 1(b), 2, 7, 8 and 9 of the adaptive proof.

Lemma 1 of the static lift treats a string that is read once. Keys are read many times.

**Lemma 1** (strings that open later). Let a fixed rule give each oracle input a set of *names* $`\ell`$ and one field for a string. Honest code draws fresh uniform strings, at most $`m_\ell`$ of $`\kappa_\ell`$ bits under $`\ell`$. For each name let its term $`m_\ell2^{-\kappa_\ell}`$ and the terms of all names that share an input with it sum to at most $`\varepsilon`$. The *cells* of $`r`$ are the inputs with its name and with $`r`$ in the field. The *holders* of $`r`$ draw it at their first read of a cell and read its cells at any times. No code reads $`r`$ in another way until a step that shows it, if there is one. In the *late* game the holders read a private table for each string. It draws $`r`$ at the step that shows it, and from then on the oracle answers the cells of $`r`$ from this table. It ends if $`r`$ shares a cell with a string that was shown before, or if other honest code has read a cell of $`r`$. The step to the late game has the pair $`(2\sqrt{DQ\varepsilon}, 2n\varepsilon)`$.<sup>proof</sup>

*Proof.* End the game when a new string shares a cell with an earlier one. This costs $`\varepsilon`$ for each first read of a holder, which no other term counts. Draw a table $`R(\ell, j)`$ for all names and $`j \le m_\ell`$ at the start, and let string number $`j`$ under $`\ell`$ be $`R(\ell, j)`$. Let $`S`$ hold the cells of all entries of $`R`$ but the cells of shown strings, and let it be empty after the end. Game 1 shows the table $`G`$ everywhere, and is the real game. Game 0 shows a second table on $`S`$. The reads of holders go to $`G`$ in both, and all other honest calls belong to the player. Up to its end, game 0 runs as a game with private tables that never ends early, and there each entry of $`R`$ is independent of the view until it is shown. So no program names a point of $`S`$ with a chance above $`\varepsilon`$, and [Theorem 3 of the lift](quantum-lift.md#52-hide-and-search) applies. Couple game 0 and the late game by $`R`$, as in the static lift, at $`\varepsilon`$ for each honest call of the player. $`\square`$

The name must stand in the input, it must be known when the string is first read, and all holders must read the string under this one name. Oracles count as labels of one oracle, so one use may join several kinds of string, at the largest $`\varepsilon`$, if none hides another. In the late game an entry of an unshown table is read by honest code alone, so it may be drawn at its first use and fixed late. The ends of the late game may be dropped at no cost.

## 4. Signing

We follow the proof of Theorem A. *Static* names the static lift. Seeds of a dealer go first, as there, since no party holds them and a fall shows none.

**In the real game.** Abort at collisions of $`\mathsf{Hash}`$ on honest inputs ($`\mathsf{CR}`$) and at the collisions that static Game 2 names on honest calls ($`\mathsf{Col}`$). Let a win count only on keys that are not bad ($`\epsilon_E`$). This is a condition on the event, which turns into the abort of Game 3 after group 1. Zero keys of honest parties and pairs are among the bad keys, so drop the loader's test on them, and then this part of the condition. The abort on $`\mathsf{Hash}`$ leaves out the hashes of records, and the checksum and the report to the dealer, which hold such a hash, are formed at the fall. Calls count as honest while their party has not fallen. Check C9 compares the party's own openers with a list before they may have been shown. Let R2 make its oracle calls first. Its own commitments stand at its place (C6), so a false opener there fails to open or makes the game abort, and we drop the comparison. These calls are made on listed values, so in Lemma 1 they are calls of other honest code, also at the party's own place. The solver for MSIS plays the real game and holds all secrets.

**Group 1** takes five steps in this order.

1. *Keys.* Lemma 1 joins two kinds. A dealt pair key has the name $`(\mathit{lo}, \mathit{hi})`$ under the labels of pads and gate values, with $`m = 1`$ and 256 bits, and is shown when one of the pair falls. A batch string has one name for all inputs under $`\texttt{draw}`$, with $`m = Q_b`$ and 384 bits, and is shown when its party falls. The coin key is a part of the rest of such an input. A key that the tampering picks belongs to a pair whose dealt key is shown. Now Lemma 1(a), (b) of the adaptive proof hold, and each coin of an honest party is fresh. Abort at equal openers. The abort on a commitment that a second input gives reads openers, so we keep from it only the test that two own commitments are equal, which reads messages. Then drop the abort at equal openers.
2. *Gates.* Let $`i`$ send R1 on the view $`\mathit{dg}`$. If some honest $`j \in S \setminus i`$ has not sent on it, the entry $`e_{ij}^{\to i}`$ is unread, so $`\kappa_i`$ is a fresh string. It has the name $`(\mathit{dg}, i)`$ under $`\texttt{view-mask}`$, with $`m = 1`$. It is shown when $`i`$ falls or $`\mathit{dg}`$ closes, and the last unread entry toward $`i`$ is solved from it then.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py) on a toy</sup> If no such $`j`$ exists, the send closes $`\mathit{dg}`$, and $`i`$ reads its masks by ordinary calls. After Lemma 1 a masked opener is uniform, and its mask is solved when $`\kappa_i`$ is shown.
3. *Late openers.* An opener is now read at its commitment and then only when it is shown: in P2, at the closing of its view, or at the fall of its party. Lemma 1 applies with the commitment's label as the name and $`m = Q_b`$. The aborts on drawn commitments read messages alone.
4. *A second opener.* Draw all honest commitments ahead, by label and number. Abort if an honest call at an unwritten input returns one of those under its label. Search gives $`\mathsf{N}(Q_b2^{-512})`$. So an entry at the place of $`j`$ is a commitment that $`j`$ drew while honest, which opens only to its written stream, or it is foreign, also after $`j`$ falls. This gives Lemma 1(c), and it restores the comparison that we dropped.

5. *Foreign streams.* [Theorem 9 of the lift](quantum-lift.md#56-small-range) acts on the table under the written points. Its proof asks only that equal addresses have equal first parts, so the address may hold the label.

Step 2 needs step 1, since the gate values are entries under pair keys, and step 3 needs step 2, since the mask reads the opener. The constant $`2^{-250.8}`$ holds equal openers, the aborts of step 3 and the cuts on pads and draws.

**Games 4 and 5.** Chains, explained coins and lazy shares are steps on the game's draws, so Lemma 2(d) gives $`F_1`$ against the shadow. The two reductions plant the halves before the first query, and answer a fall from the table's bytes and a uniform share.

**Game 7.** At the closing of a view all openers of $`S_h`$ are shown for the first time. The other streams are written or come from the private function of step 5, and a party whose fall closes the view is answered first. The call draws the total $`R`$ at width $`\sigma_y\sqrt{k} \ge \sigma_y`$. So on a smooth $`\mathbf{A}`$ its 16 points have mass under $`2^{-6128.8}`$ on each branch. Later falls read the chain and no point. The written values are fresh, an attempt has at most one closed view (Lemma 1(a) of the adaptive proof), and the game aborts before it writes a point twice. So the values at two different written points share their first 48 bytes with chance at most $`(16Q_s)^22^{-385} \le 2^{-257}`$, which is the price of marks.

**Game 8.** The same step writes fresh streams at the lock's matrices that name one of the 16 values, at mass $`16 \cdot 2^{-384}`$. The five reductions embed their samples there. They answer falls from $`n_m`$, public ciphertexts and a uniform share.

**Game 9.** An unlock string has the name $`(\mathit{bid}, j, i)`$ under $`\texttt{mask-z}`$, with $`m = 1`$. A lock message is uniform unless it closes its input. At a closing with a shut lock the total is uniform and independent of $`n_k`$, so no string is read. So a string is read only at a release or at the fall of its party, where it is shown, and Lemma 1 applies. The static lift pays an added term here, because one string of a shut attempt is never shown. Now nobody knows which one, so the step has a root. Its square is the same $`4u^2`$.

**Game 10.** A kept list completes when its last honest piece is shown, at an opening or a fall. That piece is fresh, and the others are drawn or foreign. One call writes fresh coins for all lists that this piece completes. An input names its list and holds the piece, so the mass is $`2^{-512}`$, and there are at most $`Q_b`$ pieces. Names and streams follow as in the static lift.

**Games 11 and 12** are ratios and the rejection theorem, whose environment holds the shadow, the tables, the key and the chains.

**Game 13.** The step to a uniform $`\mathbf{t}`$ plants $`\mathbf{A}`$ before the first query. Then run the [simulator with one write](graupel-strong.md#5-one-write) at each closing of a view. It answers falls by the chain if $`b = 1`$ and by fresh draws if not. We check its Lemma 3. Part (i) speaks of the values at the points, $`v`$, $`b`$ and the honest total, and falls read only these. In the lazy game of part (ii) a fall before the release takes fresh draws, as in the proof of Theorem A, which gives each history its chance within $`F_2^{\pm1}`$. No message, leak or written value reads $`d`$ or $`g`$. A lock that closes with $`\delta = 0`$ and $`b = 1`$ is a release, since each signer has then sent on its input or fallen. The survivor of a released attempt passed C9 after the closing, so its pick is the pick among the written values. Part (iii) is [Theorem 4 of the lift](quantum-lift.md#53-reprogramming), with the normal vector $`\pmb\epsilon`$ drawn inside the call. Part (iv) stands, and a forgery on a message that is not signed is a case of its event.

Pairs add between two powers, which gives Theorem 1. $`\blacksquare`$

## 5. Sessions and strings, once for all keys

This is Game 1 of the adaptive proof, joined with group 1 above for all batches on all keys. *Moulin* names the [adaptive proof for unaided Moulin](adaptive-moulin-unaided.md).

**In the real game.** Take the aborts for $`\mathsf{CR}`$ and $`\mathsf{Col}`$, drop the comparison in C9 as in section 4, and write trapdoors at all 128 positions before the first query, at $`2^{12}\mathsf{MLWE}_6`$. The abort on $`\mathsf{Hash}`$ leaves out the hashes of records, and its solver also outputs the collision behind two equal ML-KEM keys from different seeds. The abort for $`\mathsf{Col}`$ also takes two inputs with one $`\mathsf{fp}`$ among the honest tests of openings under one label, since the handle takes in the openings of round 31.

**Group 0.**

1. *Seeds.* The strings $`\mathsf{st}_i`$ and $`\mathit{fresh}`$ stand in fixed fields under the labels for nonces, coins and draws, and are shown at a fall. Lemma 1 makes the three keys of a run fresh. A second use hides these keys, and a third the four keys $`\mathsf{dk}`$ and the errors' key under them, whose inputs have steps of their own. At most $`8Q_{\rm run}`$ such keys have 64 bytes. Now all nonces, coins and seeds of encapsulations are fresh. (Places that derive both secrets from one fresh seed, under the rule of the static lift, take one more use first, at $`Q_{\rm ct}2^{-512}`$.)
2. *Coin keys need no step.* The secrets $`\mathsf{hk}_i`$ and the coin keys now stand only in the rest of inputs to private tables, and a holder uses one of them beside each string. So the game forms a coin key only when its place falls, by an ordinary call on the record that it then shows. The mark and the checksum are formed at the fall. An input under mark names $`\mathit{kid}`$ and the party, so it meets one key. Count a zero key of an honest pair or place as a win, and drop the test on these keys. On keys toward corrupt parties it stays, and the last reduction runs it. After step 5 stored pair keys are fresh strings, and $`\mathsf{hk}_i`$ is independent of the view, so this adds $`Q_{\rm run}2^{-247}`$ to $`e_2`$.
3. *Slots and stops.* Draw the slots of a key with the key, and let the $`j`$-th honest ciphertext to it be slot $`j`$. Let a win count only if each slot decrypts to its seed. Abort at equal nonces, keys or slot ciphertexts, at a listed nonce that is drawn later, and at a slot's ciphertext that reaches its key before it is used. Nothing has read the seed of such a slot, a ciphertext is reached by one seed that decrypts, and a run receives at most 255. This gives the second row of group 0. A key's holder now takes the secret of a slot with no decapsulation. If all keys have one cap, draw all slots at the start. If not, give fresh values to the inputs that hold a slot's secret beside its ciphertext when it is drawn, as in [the step on ciphertexts that are made](adaptive-quantum-kem.md#5-what-the-count-of-cells-can-be). If we write only at slots that decrypt, a slot has mass $`2^{-256}`$ with no premise. Then write at all slots. In both cases drop the condition.
4. *ML-KEM.* A secret enters only the key field under $`\texttt{pair}`$. The input holds both ciphertexts in rising order of their senders, and its indices say which one the secret came from, so inputs are named and $`\nu = 1`$. Each slot is a cell, exposed when its sender or the holder of its key falls. Part 1 of Theorem K1 passes to the table game against $`\mathcal{A}^\ast`$, which has the same $`Q`$ and $`D`$. Its term $`\varepsilon_0`$ is paid in step 3, its reductions can test all aborts and never read the event, and its three conditions hold. Steps 1 and 3 came first. No later step uses the secrecy of a KEM value, since an unexposed string leads to no private entry. All later reductions run the tests. Nothing is written yet in $`H`$ or $`\mathsf{Xof}`$, which the reductions pass on.

**Group 2.**

5. *Keys of sessions.* A key that honest $`i`$ makes for honest $`j`$ holds an unread entry under the slot of $`i`$, or it is the key that $`j`$ made on the same two ciphertexts. So it is a fresh string of 32 bytes, shown when $`i`$ or $`j`$ falls. Each input under it holds the two numbers in the clear. A digest beside them is settled only in the run, and $`\mathit{rid}`$ does not serve as a name, since two ends can hold one key under two values of it. So the name is the kind of session and the pair of numbers. A run at either end makes one key under a name, so $`m = 2Q_{\rm kg}`$ or $`2\bar{Q}_{\rm rs}`$. An input under $`\texttt{stored}`$ has one name of each kind, and each key has a slot of its own, which gives $`m_{\rm s}`$. What an honest party derives toward a fallen one is handed out. Now refuse each tag under a hidden key that no honest run has sent. The claims of Lemma 4 on digests, runs and echoes hold from here on, but for echoes among old parties.
6. *Stored keys.* Each is an entry under a hidden key of a session, or dealt. Its name is the pair of positions under the labels of signing and of tags among old parties. A store follows tags of all honest places of the new committee, under keys of the session. So both ends hold one key, a sharing gives one key under a name, and $`m = Q_{\rm sh}`$. Now refuse false tags among old parties too. All tags cost $`255Q_{\rm run}2^{-256}`$.
7. *Gates, openers, second openers and foreign values* are steps 2 to 5 of section 4, for all batches, after the same change of aborts. Step 2 needs only a signer whose key toward $`i`$ is hidden and who has not sent. Commitments of sessions join steps 3 to 5. Their strings have 64 bytes and the name $`(\mathsf{sid}, j, \text{name})`$, and are shown at the opening or at a fall. Off the abort of step 4, a listed commitment passes C5 only with the value that the reading rule of Game 3 in Moulin gives.

Last comes step (e), exact Gaussians with bytes drawn at a fall, at the ratio $`F_{\rm tab}`$. It holds one way only, and lies before all chains that are walked back. Call the result Game 1. Then $`\Pr[\text{win}] \le \mathsf{CR} + \mathsf{Col} + 2^{12}\mathsf{MLWE}_6 + \mathsf{Out}(F_{\rm tab}\mathsf{win}_1)`$. Game 1 is oblivious, and its tables are indexed by ordinals, positions and strings that stand in the inputs, so committees may be named during the run.

## 6. Part (a) of Theorem 2

We follow Games 2 to 8 of the adaptive proof against $`\mathcal{A}^\ast`$. The split into $`TQ_{\rm kg}`$ cells is a union of classical events, and each game of a cell gives up on a classical message. The matrix at $`i_0`$ turns uniform before the first query.

**Game 3.** In a cell $`h`$ never falls, so its piece of a toss is read by nothing before the step that opens it, and may be drawn there. The other pieces are fixed at the reply to round 1, by the reading rule. So the total is uniform given the state and all tables, and items 2 and 3 of [static Lemma 3](graupel-quantum.md#5-sessions-and-the-engine) hold with $`h`$ for $`i_0`$. The event Mis needs only the bad outcomes that bound (X2), a tail on small values or the cap on trapdoors. With four terms $`2^{-230}`$ the ends stay under $`2^{-130.7}`$.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup> Item 1 there is not needed, since group 0 has hidden the keys $`\mathsf{dk}`$. The climb writes its challenges into the reference string before the first query and forms the trapdoors on the planted $`\mathsf{U}`$. Its other steps and the redraw hold against the shadow.

**Games 4 and 5.** Drop the abort on streams that were read early. By Lemma 1(b) no message reads a coin before its round closes on the digest of $`h`$, but for the check share of $`h`$, which lies under a uniform pair until round 31. An earlier reply to $`h`$ ends the game. So at the closing, by a send or by a fall, the coin is uniform given the state and all tables. The items of [section 6 of the static lift](graupel-quantum.md#6-checks-hints-and-shifts) are fixed by replies to $`h`$ before it sends in that round. So the lemma on few bad coins applies, the proof of Lemma 5 stands with no term in the queries, and the checks and tails sum to less than $`2^{-130.16}`$.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup> The dealing and the lists are bijections on entries under hidden keys.

**Games 6 to 8** compare masses of draws of $`h`$, given the coins and the tables. The environment $`\mathcal{B}`$ runs $`\mathcal{A}^\ast`$ and answers $`F`$ and the labels of sessions from its lists and tables. In $`\mathsf{KG}^\circ`$ a coin key is no longer drawn, since a fall forms it. The signing game starts with the aborts of the real game and all of group 2 in force. So it goes on at the abort on bad keys and then at Game 4 of section 4, on shares $`f(i) + \mathbf{v}_i`$, which gives $`\epsilon_E + 2^{-183} + \mathsf{W}`$ as in Lemma 3 there. Its calls concern only batches on the sharings of the key. The solver for MSIS plants $`\mathbf{A}`$ at the seed that $`\omega_1`$ gives. This proves part (a). $`\square`$

## 7. Part (b) of Theorem 2

Section 6.4 there aborts if an oracle was read at the seed $`\rho`$ before the first honest pass. We write there instead. It also counts queries at the challenger's seed in the ending on a stock key, and when it adds (X4) again.

**The dummy game.** In step 1 of $`\mathsf{D}_m`$, write fresh streams at all inputs of $`\mathsf{Xof}`$ of 34 bytes that begin with $`\rho`$, and abort if honest code read one before. For the ending on a stock key do the same at all inputs of $`H`$ of 1,952 bytes that begin with $`\rho`$. The batches on the target's sharings keep the writes of Games 7, 8 and 10 and the late unlock strings of Game 9. The game is still and oblivious.

**Lemma 2.** The win in $`\mathsf{D}_m`$ under the key of the target has chance at most $`\mathsf{core} + 2^{-299}`$.<sup>proof</sup>

*Proof.* The reductions of Game 13 embed $`\mathbf{A}`$ in the fresh streams, which is exact for each $`\rho`$. The analysis of section 4 stops as a loss at a matrix that is not smooth, so the masses are bounded on each branch. For a stock key $`(\rho^\ast, \mathbf{t})`$ the reduction answers $`\mathsf{Xof}`$ at $`\rho^\ast`$ and $`H`$ at $`\mathsf{pk}^\ast`$ from private functions. It writes the challenger's values there at $`\rho`$ and at $`\mathsf{pk}`$. The tables before the write are uniform and independent of these values, so this is exact.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py) on a toy</sup> A forgery then reads the challenger's $`\mathbf{A}`$, $`\mathit{tr}`$ and $`\mu`$, unless $`\mathit{tr}`$ begins with $`\rho`$ or $`\rho^\ast`$, at $`2^{-255}`$. $`\square`$

*Proof of part (b).* Take the seven steps there, from Game 12 of a cell.

1. Nothing reads $`\omega_1`$ before the first honest pass, so draw it then. No value of $`\rho`$ has a chance above $`1.01 \cdot 2^{-256}`$. One call of Reprogram lists gives the pair of group 5 and the writes of $`\mathsf{D}_m`$.
2. Steps 2, 4, 5 and 6 are ratios, Rényi bounds and exact rewritings on the game's draws. Step 6 uses the aborts on coins and forms, and not the one that we dropped. Weights that the game reads early come from ordinary calls, and no later step asks that they be fresh.
3. In step 3 each reduction draws $`\omega_1`$ at the start and plants the halves at the table's seed. For the norm bit, apply Lemma 2 to the game that makes up to $`2^{20}`$ draws and loses if none has the bit 0.
4. In step 7 the write reads the total $`\omega_1`$, as later steps read totals. The hops write only the reference string, before the first query. To add (X4) again costs one more $`2^{-230}`$, inside $`2^{-161.7}`$.

The map $`p \mapsto (\sqrt{p + e} + x)^2`$ is concave and rising, as are the other steps. So each chain still bounds its start by one such map $`\Phi`$ of its end, and the sum over cells is bounded as there. $`\square`$

## 8. Resharing and key files

*Proof of Theorem 3.* Section 5 covers the coins, keys and tags of resharings. Lemma 8, the lists and the pool are bijections on entries under hidden keys and on the game's draws. The weights enter only by their range, and the shift of the blinds is a Rényi step, after a ratio of masses ([Corollary 1 on chains](graupel-dealer.md#blinds-of-a-resharing)). So section 6.5 there holds against the shadow. For a dealt key, section 5 with no trapdoors and no step (e) takes the place of the first steps of section 4, and the condition on bad keys stays a part of the event until it ends. $`\square`$

*Proof of Theorem 4.* Stop the game at the first file or mark that fails a claim, as there. Read *one pair key* in claim (ii) as one origin, the same two ciphertexts and $`\mathsf{sid}`$ or $`\mathit{rid}`$. Then the event reads messages, falls and shares, and none of the strings that a step hides. Apart from a forgery on the file's $`M'`$ in the notion that counts opened attempts as signed, which the rest of the chain bounds, claims (i) and (ii) rest on the aborts and on tags. For claim (iii) work in Game 5 of a cell, or after section 5 for a dealt key.

*After a key generation.* When round 27 closes on the digest of $`h`$, each honest place holds its points. Add these points, $`\mathsf{ok}`$ and the values that the claims on shares must meet to the item of $`\omega_3`$, which stays under $`2^{30}`$ bits. Call a stream bad also if the ten claims pass at some set of $`N_K - g_K`$ of these places whose points are false. This adds $`\mathsf{n}_{\rm kg}2^{-277.8}`$ to its measure, and no term in the queries.

*After a resharing.* We bound this event apart, on halves that are not bad. When an honest new party draws its 64 bytes, write fresh weights at all inputs that name its $`\mathit{rid}`$ and hold these bytes at its place, and abort if honest code read one before. Each call has mass $`2^{-512}`$. At a write, let $`P`$ be the places whose honestly drawn bytes stand in the input. Their shares and blinds are fixed. Call the value bad if some set of $`N_K - g_K`$ places in $`P`$ has false shares and would pass R4 and R5 on it. By the classical proof this has measure at most $`\mathsf{n}_{\rm rs}2^{-320}`$. If the claim fails at a set $`U'`$, its places read one input after its last write, where $`U' \subseteq P`$, so an honest call returns a bad value. Draw a bit, a bad value and a good value for each write and input. Theorem 3 of the lift, on the inputs whose present bit is set, gives $`\mathsf{N}(\mathsf{n}_{\rm rs}2^{-320})`$. $`\square`$

**Table 5.** Binary logarithms of the added terms, times $`T`$, at the largest $`g`$ and with one size for both committees.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup>

| $`T`$ of $`N`$ | sets | key generation | $`\epsilon_{\rm wt}`$ at $`(Q, D) = (2^{96}, 2^{64})`$ | $`(2^{128}, 2^{40})`$ | $`(2^{128}, 2^{64})`$ |
|-|-|-|-|-|-|
| 3 of 5 | 3.3 | −272.9 | −153.1 | −145.1 | −121.1 |
| 7 of 10 | 6.9 | −268.1 | −148.3 | −140.3 | −116.3 |
| 17 of 25 | 20.0 | −253.7 | −133.9 | −125.9 | −101.9 |
| 67 of 100 | 87.9 | −183.8 | −64.0 | −56.0 | −32.0 |
| 65 of 128 | 124.1 | −147.6 | −27.8 | −19.8 | void |

Corrupt new parties pick their bytes last, so a search for bad weights is open to them: on a toy with no falls, 3,000 tries beat 2 vectors modulo 17 and fail on 6.<sup>[computed](../code/calc/variants/quantum_graupel_inputs.py)</sup> The bound takes the test over all sets as free, and we know no cheap test. The term passes the search for an unlock string once the sets number more than $`2^{64}`$. Each further vector of weights, with a blind of its own, takes off 8 bits. Forgery does not rest on it.

## 9. Why all keys under a name count

In the classical proof each query costs two keys, because a view or digest in the input eventually belongs to one session ([Lemma 4 on late addresses](adaptive-late-committees.md#3-four-lemmas-on-names)). A digest indicates its session only after an honest party has formed it. This suggests hiding only the cells that honest code has read so far. For this set the premise of the rule is false. A program first reads all keys at a new address, where both games still return the true values. Next it requests the honest tag at that address and points to the cell whose value fits. In a toy with four keys, each of 8 bits, it succeeds with chance 1, or with chance 4/256 if all their cells are hidden from the start.<sup>[computed](../code/calc/security/adaptive-quantum-graupel.py)</sup> In Lemma 1, all cells of a key are therefore hidden from the start, and the candidates for an input are all keys under its name.

As far as we know, no attack profits from many keys, since a query tests one address. Beside the ML-KEM term, the count is cheap for keys made in sessions, each such key using up a slot (Table 4). [Keys of 64 bytes](graupel-long-keys.md#3-the-theorem) lie outside the specification and multiply $`m_{\rm s}`$ and $`Q_{\rm sh}`$ by $`2^{-256}`$.<sup>proof</sup> Under cloning, many keys share one address, and [a classical search](graupel-long-keys.md#1-the-searches) profits from their number.

The roots for pair keys, gate values and unlock strings each take all $`Q`$ queries, although a query carries one label. [Gate values of 48 bytes](graupel-long-keys.md#5-limits) make one of these roots negligible.

## 10. Time and Lean

*Running time.* The reductions of Theorem K1 also run a weak test on each layer and measure its inputs at a find, with their counts given in that theorem. Each makes at most 255 calls of decapsulation for each run under its key, under $`2^{72}`$ at $`Q_{\rm run} = 2^{64}`$, and the price in Table 4 does not read this count. All other reductions are pointwise, and [the wrapping lemma](quantum-lift.md#3-pointwise-reductions) converts each of them into a quantum algorithm. A query to $`H`$ or $`\mathsf{Xof}`$ is either forwarded with one call or answered from a list, and the reduction uses private random functions for the other oracles. On top of the lists of the static lift, each query is checked against the disclosed strings, against the entries fixed by falls, and, from group 0 onward, against all $`Q_{\rm ct}`$ slots. As many as $`2^{90}`$ entries can be fixed by falls. These look-ups are cheap only if memory is quantum-readable, and we leave them out of the count. The classical work is unchanged from the adaptive proof.

*Lean.* One $`\epsilon_E`$ in the clear, marks at $`2^{-257}`$, the reference dealer's seed, Lemmas 1 and 2, Theorems 2 and 4 and the first half of Theorem 3 are proved on paper only. In Lean the rules are theorems ([section 9 of the lift](quantum-lift.md#9-what-lean-covers)), and Small range with depth is one at a weaker constant. Lean proofs also exist for Theorem K1 [for named inputs](../lean/Adaptive/Tables/Statement/Named.lean), for a KEM whose internal hashes are not oracles, with all slots drawn at the start and the chance of equal secrets under the root, and for the [lemma on coins](../lean/Common/Coins/Main.lean). The [steps on noise and shares](adaptive-graupel.md#3-closing-and-draws-at-a-corruption) hold for any program, the shadow included. For the step on the lock's centre there is [a quantum form](../lean/Graupel/Adaptive/Statement/Centre.lean), with reductions and an oracle term specific to it.

For direct draws there is a Lean proof of a coarser form of Theorem 1, [at the opening](../lean/Graupel/Adaptive/Quantum/Main.lean#L5 "Graupel.Adaptive.quantum_unforgeable"), [at a release](../lean/Graupel/Adaptive/Quantum/Main.lean#L8 "Graupel.Adaptive.quantum_unforgeable_in_clear") (at $`2\epsilon_E`$ in the clear) and [after the tampering](../lean/Graupel/Adaptive/Quantum/Main.lean#L9 "Graupel.Adaptive.quantum_unforgeable_after_tampering"). At $`Q = D = 2^{64}`$, with $`2^{64}`$ classical calls, $`2^{64}`$ moves and $`\epsilon_E = 2^{-130.91}`$, its small terms range from $`2^{-121.5}`$ to $`2^{-121.3}`$ in the counts at one $`\epsilon_E`$. The form becomes vacuous once $`DQ`$ reaches $`2^{248.4}`$, with smaller terms from the calls and moves.<sup>[Lean](../lean/Graupel/Adaptive/Quantum/Witness/Sizes.lean "Graupel.Adaptive.Steady.sizes")</sup> The search among challenges voids it around $`2^{225}`$.<sup>estimated</sup> The $`2^{-122.8}`$ in Table 3 is tighter, because Lemma 1 replaces four separate hiding steps and keeps $`\epsilon_E`$ outside the root.

[A key from seeds](../lean/Graupel/Adaptive/Quantum/Main.lean#L20 "Graupel.Adaptive.Steady.seeded") is included as well, at the opening and at the last message, in the ending at key-only forgery. [The strong form](../lean/Graupel/Adaptive/Quantum/Strong.lean#L11 "Graupel.Adaptive.Strong.in_clear") also has a proof, at $`2\epsilon_E`$ in the clear, both by points and by hashes. The version by hashes takes one signature and a second, carries a term of about $`DQ^2/2^{378}`$ for $`2^{-257}`$, and is vacuous from $`2^{157}`$ calls at depth $`2^{64}`$. Both versions, and plain forgery at a release, hold [with seeds](../lean/Graupel/Adaptive/Quantum/Strong.lean#L13 "Graupel.Adaptive.Strong.seeded"). The two versions also hold [after the tampering](../lean/Graupel/Adaptive/Quantum/Strong.lean#L17 "Graupel.Adaptive.After.Strong.altered"), [by hashes](../lean/Graupel/Adaptive/Quantum/More.lean#L6 "Graupel.Adaptive.After.More.by_hashes") at more calls. In a root form that may double an advantage, seeds are also included in [the lattice ending](../lean/Graupel/Adaptive/Quantum/More.lean#L12 "Graupel.Adaptive.Seeds.from_standard") and [the tampering](../lean/Graupel/Adaptive/Quantum/More.lean#L8 "Graupel.Adaptive.After.More.on_seeds").

A refused command to reshare can, as in the classical games, make the key count as lost in both the plain and the strong games. This loss is removed by claims for plain forgery on direct draws, in the ending at key-only forgery, [at the opening](../lean/Graupel/Adaptive/Refused/Main.lean#L8 "Graupel.Adaptive.Refused.quantum_unforgeable"), [at a release](../lean/Graupel/Adaptive/Keys/Refused/Main.lean#L6 "Graupel.Adaptive.Refused.quantum_unforgeable_in_clear") and [after the tampering](../lean/Graupel/Adaptive/Keys/Refused/Main.lean#L12 "Graupel.Adaptive.After.Refused.quantum_unforgeable_after_tampering"). In the strong games, [further claims](../lean/Graupel/Adaptive/Quantum/Refused/Main.lean#L7 "Graupel.Adaptive.Strong.Refused.by_points") remove it only on ciphertexts, for an unaltered dealer on direct draws and in the ending at key-only forgery.

For plain forgery on direct draws and with no key file, a coarser form of the second half of Theorem 3 holds [for a dealt or altered key](../lean/Graupel/Moves/Quantum/Main.lean#L4 "Graupel.Reshare.Moves.quantum_unforgeable_after_tampering") and one line of committees fixed at the start. [A form with weak tests](../lean/Graupel/Moves/Quantum/Weak.lean#L5 "Graupel.Reshare.Moves.Steady.Weak.unforgeable_after_tampering") costs $`2^{11.0}`$ on each slot at $`D = 2^{64}`$. Taking the price and queries of Table 4, for indexed solvers and on $`2^{22} + 1`$ committees of 128 with 512 requests each, a total of $`2^{38}`$ slots, its bound lies between $`2^{-13.1}`$ and $`2^{-13}`$. That is not far from the last row of Table 4, where the figure is $`2^{-15.5}`$ at $`2^{37.6}`$ slots.<sup>[Lean](../lean/Graupel/Moves/Quantum/Witness/WeakSize.lean "Graupel.Reshare.Moves.Steady.Weak.Sizes.claims"), at the estimated price of a slot</sup>

*Departures in the Lean model.* The coarser Theorem 1 works on direct draws, hides keys, gate values, openers and unlock strings with four steps that replace Lemma 1, and places $`\epsilon_E`$ under the root. Two oracles are added through which a key from seeds enters. Every form on seeds, at the opening, at the last message and at a release, plain or strong, in the lattice ending and after the tampering, appears in a root form that may double an advantage. The only bound on seeds that a witness reads is the one by hashes after the tampering, under the root and with its terms for the generator and for key-only forgery left in place. These forms are subject to the limits of [the classical one](adaptive-graupel.md#how-the-lean-model-differs), $`F_5`$ on MLWE too and one rounding of $`\Gamma`$, and in no witness is a party's step run before a call in superposition. The claims that remove the loss on a refused resharing are stated relative to programs whose work is excluded from the count, and in the strong games relative to a program whose log and tests are not counted.

[The solvers for direct draws](../lean/Graupel/Adaptive/Quantum/Strong.lean#L8 "Graupel.Adaptive.Strong.solvers_lifted") add one for MSIS, on a list that has no cap and in time that is not counted. The solvers [after the tampering](../lean/Graupel/Adaptive/Quantum/More.lean#L7 "Graupel.Adaptive.After.More.solvers_lifted") and [on seeds](../lean/Graupel/Adaptive/Quantum/More.lean#L13 "Graupel.Adaptive.Seeds.solvers_solved") receive separate names, and in the plain form on seeds named programs exist for four kinds of terms only as one sum. No witness wins at another point on a message with a release, or tests whose pick is excused.

The form for resharing treats the KEM's rates of failure and spread as premises, is bound by [the limits of the classical form](adaptive-graupel.md#how-the-lean-model-differs), holds the hashes inside the KEM fixed and charges nothing for private oracles. Where Theorem K1 pays $`c_D^2 + 1`$ on a slot, this form pays $`16D`$ ($`2^{68}`$ for $`2^{8.9}`$ at $`D = 2^{64}`$). It adds two terms in $`D`$, repeats some steps and counts 128 keys to a committee. These differences keep the figures of Tables 3 and 4 out of its reach, and at the point of Table 4 it is vacuous at depth $`2^{64}`$. Its solvers walk the lists of commitments as the named solvers of the coarser Theorem 1 do, so they need an index from $`2^{51.5}`$ moves or fewer ($`2^{37.8}`$ if maps written by update are walked), or from $`2^{84}`$ calls in superposition at $`2^{64}`$ moves, where they search a log of $`2^{80}`$ entries. In its witnesses the sole call in superposition comes last and is never read. The form with weak tests is subject to these same limits and charges nothing for the test.

The named solvers of the coarser Theorem 1 exceed the cost of a break of ML-DSA-65 unless they index their records. As they stand, [the named solvers](../lean/Graupel/Adaptive/Quantum/Main.lean#L17 "Graupel.Adaptive.Steady.solvers_lifted") read up to $`2^{97}`$ values in superposition. If a map written by update, or the table of a private oracle, is read in one step, their tests number $`2^{189}`$ or more at $`2^{64}`$ moves, a count cubic in the moves. At that many moves a call costs them $`2^{75.4}`$ tests and $`2^{105.6}`$ hashed bytes. These counts take them past the quantum price of ML-DSA-65 from about $`2^{55.7}`$ moves on at the latest ($`2^{51.5}`$ with the searches over commitments counted, $`2^{46}`$ in bytes hashed). The work for calls alone does so from about $`2^{89}`$ calls ($`2^{59}`$ in bytes hashed). Where maps are walked, the same happens from $`2^{38}`$ moves on. The Lean terms have content there, then, only for solvers that index their records and keep their digests, a requirement that appears in no claim.<sup>[estimated](../code/calc/security/solver-work.py)</sup>

## 11. Open problems and standing limits

- A bound with two keys to a pair under late addresses, leaving the protocol as it is, is neither proved nor excluded.
- A constant factor on the ML-KEM term, replacing $`c_D^2 + 1`$, is neither proved nor excluded. [Erased ephemeral keys](adaptive-quantum-erasure.md#3-pair-keys) turn the ML-KEM term into a plain sum in the class memory, for a protocol whose proof bears loose keys. They play no part in the specification, and no theorem here covers them. The advantages against ML-KEM and SHA3-512 contain their own quantum searches.
- Quantum bounds for disputes, the variant with spare signers and the form with padded uploads are open.
- The proofs of Propositions D and E continue the reduction twice from one state, so the propositions bind classical reductions only. For Graupel with no gate, a bound still comes from [a guess of the corrupt set](adaptive-tools.md#3-guessing-the-set) on the static lift.
- Committees beyond their bound are handled in [a further file](second-committees.md#5-graupel). The formulas continue under a duty on records, with one more count in (K), for a record from another dealer that copies the name of a dealt holding, where a retired committee may fall whole (part (3) of Theorem 5.1) or where dealings carry no tags. New parties wait for a tag from each dealer, so a target that too few holders agreed to adds nothing. Without those tags it would cost a factor, up to 25 bits a source at 17 of 25.
- The classical limits stand: Hypothesis E, the PRF as a programmable oracle, the measured $`p_{\rm nrm}`$ and each bound on corruptions for all time. With no dealer a message counts as signed once an attempt on it is answered. [The count at the release](graupel-release.md#2-the-theorems) costs an extra $`2^{-344}`$, and [slower reductions](graupel-release.md#7-time-and-limits) in the term $`2^{12}\mathsf{MLWE}_6`$.
- SelfTargetMSIS keeps the two calls found in FIPS 204, and [the step to one oracle](graupel-quantum.md#9-what-is-left-out) is not made. It costs $`2^{-156}`$ or more for each classical call of the solver. Lean counts $`2^{35}`$ calls per move [with a dealer](../lean/Graupel/Adaptive/Quantum/Statement/Solvers.lean#L63 "Graupel.Adaptive.Steady.Solver.own") and $`2^{36}`$ [across resharing](../lean/Graupel/Moves/Quantum/Statement/Solvers.lean#L99 "Graupel.Reshare.Moves.Steady.Solver.own"), so at $`2^{64}`$ moves the step would add roughly $`2^{-57}`$ and $`2^{-56}`$ to the advantage of one solver, which then incurs the constants and powers of the theorems and, with no dealer, the factors on the core in Table 1.
- Honest parties receive classical messages, the adversary is given no advice about the oracles, and each label is an independent random function.

The tools used in this file are one-way to hiding and the rules Search, Small range, Reprogram lists and Collide. [The quantum lift](quantum-lift.md) states them in the form this file uses and credits their authors.
