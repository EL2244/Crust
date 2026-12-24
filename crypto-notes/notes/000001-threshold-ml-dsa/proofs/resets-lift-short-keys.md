# Nilas under state reset or cloning, against quantum queries

Nilas's theorems on [cloning, state reset and bad randomness](resets-short-keys.md), cited as [R], are extended here to an adversary that queries the hash functions in superposition. The groundwork is [Flurry against quantum queries](flurry-quantum.md), cited as [Q], and sections 1 to 4 of [the quantum lift](quantum-lift.md). Read [R], [Q] and those sections before this file.

[R] proves that a Nilas key survives cloned processes, resets and bad randomness for an adversary whose hash queries are classical, so long as some signer's run on the key is neither hit nor exposed. For the variant with handles and tags, the same holds whenever some offer is never exposed and opens on one request and each label has a good signer that never falls. The budget for that variant grows by a factor equal to the number of branches. This file proves these results for an adversary whose queries to all oracles are in superposition, with the problems posed to quantum solvers. Theorem 1′ and Corollaries 2 and 3 treat Nilas as specified. Theorem 4′ treats Nilas with handles and tags and allows adaptive Leak and Corrupt. Both reduce to MLWE, STMSIS and MSIS, and to EUF⁺ of ML-DSA, a notion that Lemma E′ reduces to EUF. Like Theorem B, Corollary 2 swaps out MLWE for MLWE-G, and Theorem 4′ reduces to ML-KEM on top of these. The protocols are the ones in [R], and nothing new is assumed. A side claim of [R] comes out weaker here, as quantum queries make 32-byte handles collide sooner. The attack, with its fix, is in Section 4.

The proofs of [R] consult the table of hash queries in three places: to stop when a secret is queried early, to find the pad of a corrupt commitment, and to set $`H`$ at a fresh point. Quantum queries leave no such table. [Q] replaces the first two uses of the table by rules on oracles and applies those rules once, for all keys, before the proof turns to a single key. The same order of steps works for cloned signers if each secret is tied to the *input of a draw*, not to a step, so that the versions drawing on any one input all read a common entry of a private table. The remainder of each proof is about classical messages and the game's own coins, and reprograms $`H`$.

Two points here are not found in [Q]. First, a Nilas draw is hidden by its seed or by its party's lasting secret, whichever has not shown. Second, the keys of tags and seals must be fixed before the queries that could meet them.

| In [R] | Here | Factors on the advantages | Small terms beyond those of [Q] |
|-|-|-|-|
| Nilas as specified: Theorem 1, Corollaries 2 and 3 | Theorem 1′ | as in [R] | $`x_N`$, $`e_N`$ |
| Nilas with handles and tags: Theorem 4 | Theorem 4′ | as in [R], but $`(c_{\mathrm{w}}^2 + 2)Q_e`$ on ML-KEM | $`x_N`$, $`e_N`$, $`x_L`$, $`e_L`$, $`\varepsilon_{\mathrm{srch}}`$ |

**Table 1.** Both are paper proofs. The lattice terms stand under a root that is squared again, as in [Q].

*Words.* A party *falls* when it is corrupted adaptively. In the variant with handles and tags, a place *stands* and *falls* under a key name as in [section 4 of [R]](resets-short-keys.md#4-a-variant-nilas-with-handles-and-tags), so a signer also falls at a Leak of one of its runs under that name.

## 1. Model, counts and terms

The games are those of [R]. The adversary $`\mathcal{A}`$ makes $`Q`$ queries in superposition to all oracles, in $`D_q`$ layers, and all its moves are classical: requests, Supply, reads, Copy, Restart, Leak, Corrupt and declarations. The problems are read against quantum solvers, as in section 1 of [Q]. $`Q_s`$ counts the honest steps of all versions. $`Q_c`$ bounds together the classical calls of $`\mathcal{A}`$, the honest calls of all versions and of the last tests, the calls for $`Q_e`$ encapsulations, the 64-byte strings that requests list, and four more calls for each step, for the look-ups and early reads of the games. We take $`n_{\mathrm{id}}, U, n_P \le Q_s \le Q_c`$ and put $`s = Q + Q_c`$.

$`Q_t`$ counts the tests of keys at Answer, in all versions. The terms $`\varepsilon_{\mathrm{col}}`$, $`\varepsilon_{\mathrm{key}}`$, $`x`$, $`e`$, $`c_{\mathrm{w}}`$, $`\mathrm{Kem}`$, $`\delta_{\mathrm{kem}}`$ (the failure rate of the KEM), $`x_K`$, $`x_P`$ and $`e_P`$ are those of [section 2 of [Q]](flurry-quantum.md#2-the-theorems), at these counts. The others are

```math
\begin{aligned}
x_N &= 5\sqrt{D_qQQ_s2^{-512}}, \qquad e_N = 5Q_cQ_s2^{-512}, \qquad \varepsilon_{\mathrm{set}}(W) = \sqrt{sW} + 3sW, \\
x_L &= 4\sqrt{D_qQ2^{-256}}, \qquad e_L = (2Q_c + Q_t)2^{-256}, \qquad \varepsilon_{\mathrm{srch}} = \big(2\sqrt{D_qQ} + \sqrt{Q_c}\big)^2U2^{-384} .
\end{aligned}
```

*Stop*, *player* and *shadow* are used as in section 3 of [Q], and root steps join as there. All games are still.

**Lemma E′ (vouches on chosen bytes).** Take ML-DSA with $`H`$ as a random oracle, $`Q_v`$ signing calls and $`n`$ classical calls of $`H`$ in all, those of the signer and of the reduction among them. Then $`\mathsf{Adv}^{\mathrm{EUF}^+} \le \mathsf{Adv}^{\mathrm{EUF}} + 2(2\sqrt{D_qQ} + \sqrt{n})^22^{-256} + Q_v^22^{-257}`$.<sup>proof</sup>

*Proof.* A signature reads its message only through $`\mu`$. So the reduction computes $`\mu`$, asks its hedged oracle once for each new pair of bytes and $`\mu`$, and answers a repeated pair from a table. It asks for no message that the forger did not ask for. Write $`H`$ as a table $`H_0`$ that is overwritten at the input that holds the seed $`\xi`$, by $`(\rho, \rho', K)`$, and at the inputs $`K \Vert \mathit{rnd} \Vert \mu`$, by a private table. This only renames inputs. Key generation and the signer read $`\rho`$, $`\rho'`$, the private table and, by classical calls, $`H`$ elsewhere. An input is overwritten for a share of at most $`2^{-256}`$ of the pairs $`(\xi, K)`$. So the rule Never shown leads from each of the two games to its form on $`H_0`$, in either direction. On $`H_0`$ each new pair gets a fresh $`\rho''`$ in both games, unless the hedged oracle repeats its own bytes. $`\square`$

The middle term is twice the cost of a search for $`\xi`$, a term already present in EUF, so in that search chosen bytes cost 1.6 bits.<sup>[computed](../code/calc/security/resets-lift-short-keys.py)</sup> [Note 000007](../../000007-verified-ml-dsa/README.md#the-game) bounds forgery under chosen $`\mathit{rnd}`$ against quantum queries in Lean, from the lattice problems, and [Kosuge and Xagawa, 2025](https://eprint.iacr.org/2025/904) analyse the hedged signer and its seeds on paper.

## 2. Nilas

Put $`Z(n, K) = UK\big(\mathsf{Adv}^{\mathrm{MLWE}} + \mathsf{Adv}^{\mathrm{STMSIS}} + \varepsilon_{\mathrm{set}}(n2^{-2262})\big)`$.

**Theorem 1′ (as specified).** In the game of Theorem 1 of [R], with $`Z = Z(L, K)`$,

```math
\Pr[\mathsf{win}] \le n_{\mathrm{id}}\mathsf{Adv}^{\mathrm{EUF}^+} + [m \gt 1]\mathsf{Adv}^{\mathrm{MSIS}} + \varepsilon_{\mathrm{col}} + \big(\sqrt{Z + e + e_N} + x + x_N\big)^2 .
```

Corollary 3 holds with $`Z = Z(n, K_E)`$. Corollary 2 holds with $`\Lambda`$ as in [Theorem B](nilas.md#3-theorems) and

```math
Z = 2.72\,\Lambda\big(U\mathsf{Adv}^{\mathrm{MLWE\text{-}G}} + (E_0 + 1)n_{\mathrm{id}}\mathsf{Adv}^{\mathrm{STMSIS}} + U(\varepsilon_{\mathrm{set}}(L2^{-2262}) + 2^{-190}) + U^22^{-15357}\big) .
```

At $`E_0 = 0`$ the factor 2.72 leaves, and this is Theorem B against quantum queries, with EUF⁺ for EUF.<sup>proof</sup>

**Theorem 4′ (handles and tags).** In the game of Theorem 4 of [R], under adaptive Leak and Corrupt,

```math
\begin{aligned}
\Pr[\mathsf{win}] &\le n_{\mathrm{id}}\mathsf{Adv}^{\mathrm{EUF}^+} + [m \gt 1]\mathsf{Adv}^{\mathrm{MSIS}} + \varepsilon_{\mathrm{col}} + \big(\sqrt{Y + e'_K} + x_N\big)^2, \\
Y &= \big(\sqrt{Z(n, K_E) + e + e_L + e_P + \varepsilon_{\mathrm{srch}}} + x + x_L + x_P + x_K\big)^2, \\
e'_K &= e_N + 2\mathrm{Kem} + Q_e\delta_{\mathrm{kem}} + \varepsilon_{\mathrm{key}} + Q_e^22^{-256} .
\end{aligned}
```

The bound also holds if, as in [R], a place counts as honest solely by its identity key, because [the corollary on false KEM keys](adaptive-flurry.md#2-gated-flurry) looks only at the stops on signatures and collisions.<sup>proof</sup>

*Proof of both.* **Paid in the real game.** Log the honest calls for list hashes, digests of KEM keys, key names, commitments, labels, request digests, $`\mathit{tr}`$ and $`\mu`$, as in step 1 of section 3 of [Q]. A call that repeats an input is no collision, and the rule Collide gives $`\varepsilon_{\mathrm{col}}`$. The event (V) and a forged pair message cost EUF⁺: the reduction hands the drawn bytes to its oracle and halts at the corruption of its party. The solver for MSIS holds all secrets. Both pass all queries on, but for the streams that hold $`\mathbf{A}`$. The three events become stops.

**Steps on the oracles, taken once.** Theorem 1′ leaves out steps 3, 4, 5 and 7.

1. *Seeds and lasting secrets* (Hide). Draw $`Q_s`$ seeds and the lasting secrets ahead, and give each a symbol. A seed that is served again unseen keeps its symbol. Honest code reads the labels draw-share, draw-nonce, handle and pair-coin from one table, whose inputs may hold symbols. A supplied seed is first looked up by one classical call. In the first game the oracle and the look-up put the symbol in place of each such string in its field, which on distinct strings renames inputs. In the second they do so only for strings that have shown. There the other strings are independent of all that a program sees, so it names a point of the difference with chance at most $`(Q_s + n_{\mathrm{id}})2^{-512}`$. An entry is now in reach only once all its symbols have shown, which for an Offer is the exposure of its origin. An entry under a seed of Pair is read by its holder alone, so it may be fixed late, and the seed of the KEM key in its input is needed only at the corruption. All four labels must hide the seed. If it serves, unseen, a run whose hedge is known, a program with many queries finds it from the opening of the token and the image that it unpads. The opening alone has 48 bytes against 64 and leaves $`2^{128}`$ seeds. On a toy the search succeeds with chance 1.00 from opening and image, 0.24 from the opening alone, and 0.016 when the seed is hidden.<sup>[computed](../code/calc/security/resets-lift-short-keys.py)</sup> Each of the four labels, left bare, gives the seed: an offer with its image, three handles on a seed served again, four ciphertexts of Pair.
2. *Hedges* (Hide). An origin that is not exposed at its first Offer takes its hedge from a list of $`U`$ strings, drawn ahead. Hide the inputs of draw-nonce and handle that hold a listed hedge until its origin is exposed, at $`U2^{-512}`$. With the chance of equal strings, steps 1 and 2 give $`x_N`$ and $`e_N`$. Each draw on an origin that is not exposed is now a private entry, one for each input, whatever seeds are supplied.
3. *ML-KEM* (weak tests), *then pair keys* (Hide) is step 2 of section 4 of [Q], with no own keys. A secret enters only the label pair-key, and it is exposed when its sender or the holder of the key is corrupted. Beside the check values of its disk, whose calls are dropped as in [Q], a pair key enters only the key field of the label link, whose input names two places. A Leak shows no pair key. This gives $`x_K`$, $`x_P`$, $`e_P`$ and the terms of $`e'_K`$ beside $`e_N`$.
4. *Link keys* (Hide). Here an *address* is a key name with two places, and we draw a key ahead for each. When an honest place first forms the link of two honest places under a name, and their pair key is not exposed, set this entry to the key of the address. This is exact: by the stops the name fixes the list, both ends hold one symbol, and the entry is unread. Honest code reads the tags under this link from a private table. The first game shows this table at each input of the label tag that holds the key of the address that it names. The second shows it only once one of the two places has fallen under this name, which may be at once, and an address whose key was never set stays hidden. An input names one address, so the chance is $`2^{-256}`$ for any number of links. All other links, such as one toward a corrupt place on a replayed ciphertext, are plain strings, and the calls under them count as classical queries.
5. *Seals* (Hide). Draw a key ahead for each pair $`(\mathsf{cd}, i)`$. The digest fixes $`\mathsf{kid}`$ and $`S`$, so all versions of $`i`$ expect the same tags there. When a standing $`i`$ first binds $`\mathsf{cd}`$ while another standing place $`j`$ has not, the tag $`a(j, i)`$ is unread. Set it so that the tags sum to the drawn key, which is exact. Hide the cell of the label seal at this key until the request has closed or $`i`$ has fallen. Answer tests its key by a classical call of one more oracle, which in the second game refuses while the cell is hidden. If the key was not set when $`i`$ bound, the request has closed or $`i`$ has fallen by then, and Answer tests the kept key. A tag of a standing place that has not bound keeps the key uniform, so the chance is $`2^{-256}`$ again. Steps 4 and 5 give $`x_L`$ and $`e_L`$. Now a sealed reply is uniform, and Answer refuses, until the request closes.<sup>[computed on a toy](../code/calc/security/resets-lift-short-keys.py)</sup>
6. *Openings* (Hide) is step 7 of section 3 of [Q], for the commitments of origins that are not exposed when the draw is first made. The input of such a draw fixes the stem, and the $`k`$-th distinct input under a stem takes the $`k`$-th listed opening. Lists of offers have $`U`$ entries. An offer opens at its first Open. A token opens at its first Reveal, or in the variant when the first request that it has bound closes, or once its place has fallen, which may be at its Commit. All open at the exposure of their origin. A request fixes the token at each place, so a hidden cell of a seal covers one opening. A repeat of a listed draw, also after the exposure, is the call of its number. Commitments whose origin is exposed when the draw is first made are plain calls.
7. *A second origin on one opening* (Search). Stop when an origin that is exposed at its first Offer draws a listed opening of its stem. Its entry is a cell of the table of step 1 that no step has written. The lists are fixed ahead and independent of this table, so the stop costs $`\varepsilon_{\mathrm{srch}}`$.
8. *Pads* (Small range) is step 8 of section 3 of [Q]. Each digest under a stem now has one pad that the game can read at any time, that of a listed commitment or the value of $`\Pi`$. So each entry is known, and late preimages drop out. Steps 6 and 8 give $`x`$ and $`e`$.

Call $`\mathsf{G}`$ the game that these steps reach. All runs still draw real shares and nonces, and nothing is set in $`H`$.

**One origin.** Split the win in $`\mathsf{G}`$ by the first Offer $`u`$ of the first origin that meets (G) or (G′). In the variant each run at the target's place under its name is on its origin. Such a run holds the digest of the target's offer, so by the stop on collisions its opening, and steps 6 and 7 leave no other origin with it. Games 1, 2, 4 to 6 and 8 of [R] are exact or ratio steps on the game's own draws, which reach $`\mathcal{A}`$ by messages and written entries, so they hold against the shadow. In Lemma B a closed request is *charged* if its challenge passes the peak test. Game 3 is the rule Reprogram. The offsets are fixed before the nonce is drawn, so the masses of the points sum to at most $`n2^{-2262}`$ in the mean over $`\mathbf{A}`$ ([Lemma 3 of Nilas's proof](nilas.md#4-lemmas)). We stop if a point was set before. Set points are counted by the logged $`\mu`$ of their requests. The conditions (G) and (K1) to (K4) and all closings follow from classical moves, so the solver for MLWE in game 7 can test the win. The solver for STMSIS passes queries on $`H`$ to its oracle except at set points. Both run $`\mathcal{A}`$, or after step 3 the adversary $`\mathcal{A}^\ast`$ of [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem), and never the shadow, as in [section 6 of [Q]](flurry-quantum.md#6-what-the-reductions-cost).

**Corollary 2.** The labels are coins of the game, independent of the view in $`\mathsf{G}`$. Follow [section 6 of Nilas's proof](nilas.md#6-proof-of-theorem-b) from $`\mathsf{G}`$, with only labelled origins made ideal. An ideal run writes its points over $`H`$, and tests them only against its own. The step for Offer $`u`$ is the chain above, with MLWE-G and the plant. The halt on equal keys (item 2 there) keeps run $`u`$ and the ideal runs off each other's points, as in reading B of section 4 of [Q]. The step changes a game only if its origin has a label, so its terms carry the factor $`1/(E_0 + 1)`$. $`\blacksquare`$

## 3. Figures

| Setting | $`D_q`$ | $`x_N^2`$ | $`x_L^2`$ | $`\varepsilon_{\mathrm{srch}}`$ | Theorem 1′ | 4′ |
|-|-|-|-|-|-|-|
| one list of 25 | $`2^{40}`$ | $`-275`$ | $`-84`$ | $`-174`$ | $`-150`$ | $`-74.1`$ |
| one list of 25 | $`2^{64}`$ | $`-251`$ | $`-60`$ | $`-150`$ | $`-126`$ | $`-50.1`$ |
| $`2^{15}`$ lists of 25 | $`2^{40}`$ | $`-275`$ | $`-84`$ | $`-174`$ | $`-150`$ | $`-59.2`$ |

**Table 2.** $`\log_2`$ of the small terms at $`Q = 2^{128}`$, $`Q_c = 2^{80}`$, $`Q_s = Q_t = 2^{64}`$ and $`U = 2^{40}`$, with each KEM key claimed on one list. The columns for the theorems set all advantages and decryption failures to 0, take $`K \le 2`$ and $`L, n \le 2^{13}`$, and leave out the corollaries. They stand up to $`\log_2 K = 858`$. Lemma E′ adds $`2^{-85}`$ and $`2^{-61}`$ for each identity key at the two depths.<sup>[computed](../code/calc/security/resets-lift-short-keys.py)</sup>

For pair keys, Nilas with handles and tags has the same cost as Flurry, a search for one of many 256-bit secrets or keys. If the advantage against ML-KEM is taken to be that of a search for its message, the bound of Theorem 4′ rises by under 6 bits at depth $`2^{40}`$, and by under 7 at $`2^{64}`$.<sup>[estimated](../code/calc/security/resets-lift-short-keys.py)</sup> The factor $`K_E`$ is that of [Corollary 3 of [R]](resets-short-keys.md#3-nilas-as-specified), and Table 2 there gives its part $`K_9`$.

## 4. What does not lift, and limits

- **Handles of 32 bytes.** Against quantum queries a signer with 32-byte handles does not count as good once its origin is exposed and its seeds are supplied. With 64-byte handles it does. Theorem 4′ has Condition (K2) among its premises, and [R] derives (K2) from one good signer for each label, except when its handles collide. After step 2 a handle is a fresh string if its input is new and holds a hidden hedge or seed at its draw, so $`n_h`$ such handles add $`n_h^22^{-257}`$ to $`e`$. If the signer's origin is exposed and its seeds are supplied, the term is Collide, in the form of $`\varepsilon_{\mathrm{col}}`$, at the measure $`2^{-256}`$. In that form it crosses 1 at $`2^{105.5}`$ queries at depth $`2^{40}`$, and at $`2^{83.7}`$ with no cap on depth; by the smaller form of the rule, at $`2^{84.3}`$.<sup>[computed](../code/calc/security/resets-lift-short-keys.py)</sup> The loss is not an artefact of the proof: the quantum collision search of [Brassard, Høyer and Tapp, 1997](https://arxiv.org/abs/quant-ph/9705002) finds two seeds with one handle in about $`2^{85}`$ queries. With such a pair the signer binds two requests on one label, and a copy of another signer answers both on one nonce.<sup>sketch</sup> A classical search on short handles stages the attack. With handles cut to 3 bytes and 255 handles to a run, it forges in 3 of 3 runs, but in 0 of 3 at 32 bytes, with a wrong hedge in the search, or with nobody exposed.<sup>[measured](../code/calc/variants/resets_tags_inputs.py)</sup> Handles of 64 bytes, logged with the other calls and by symbols from steps 1 and 2 on, bring the event under $`\varepsilon_{\mathrm{col}}`$, at 32 more bytes up and $`32T`$ down per session.<sup>proof</sup>
- **ML-KEM.** When parties fall, the factor on the advantage goes from $`Q_e`$ to $`(c_{\mathrm{w}}^2 + 2)Q_e`$, a difference of 7.6 bits at depth $`2^{40}`$, where $`c_{\mathrm{w}} = 13.82`$.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup> The search terms count all secrets, and one pair key for each list, for [the reasons given in [Q]](flurry-quantum.md#5-why-all-secrets-count).
- **Reductions.** They are pointwise, but for those of weak tests in Theorem 4′, as in [section 6 of [Q]](flurry-quantum.md#6-what-the-reductions-cost). They check each query against the strings that have shown, the released addresses, the written entries and the set points, at most a few for each step and place, and against all $`Q_e`$ secrets of ML-KEM. In memory that is not quantum-readable these look-ups are not cheap. STMSIS has the two calls of $`H`$ that the standard makes, and this file does not bridge it to [the published form](nilas.md#2-assumptions).
- **Counts.** The term $`x`$ counts the steps of all versions. In its place the term $`x_{\mathrm{hide}}`$ of [Theorem A′](nilas.md#7-quantum-queries) counts $`2U(L+1)`$. A copy needs no new approval, so the premise on $`Q_s`$ is the sole bound on the number of clones.
- **Open problems.** A form of Theorem B for Theorem 4, as in [section 8 of [R]](resets-short-keys.md#8-what-is-open), and state reset, cloning or supplied bytes in Pair and Join.

None of this file is checked in Lean. Lean formalises forms of the rules and of [Theorem K1](adaptive-quantum-kem.md#how-the-lean-model-differs) that this file cites, within the limits stated in their files. The steps that join them here are on paper.

The quantum collision search in section 4 is due to Brassard, Høyer and Tapp. The order of steps on oracles, applied once before the proof turns to one key, comes from [Q].
