# Frazil on streams from AES

Frazil's bound is proved below for the case where its long streams are AES-256 output. Prerequisites are [Frazil as specified](frazil-as-specified.md) ("the base file"), Lemma 4 of [Frazil's proof](frazil.md#4-three-lemmas-on-the-test) ("the proof") and section 1 of [the engine's specification](../specs/seed-engine.md#1-setting).

The bound of the base file continues to hold if AES-256 in counter mode generates Frazil's long streams. For plain streams the proof models AES-256 as a pseudorandom permutation, assuming a small advantage $`\delta`$ against the short tests of section 1. For whitened streams it treats AES-256 as an ideal cipher. Theorems 1 and 2 hold in the game of the base file, under static corruption and classical queries. Theorem 1 ends at $`\beta(\varepsilon_4(\delta))`$, the base file's bound with the known errors of Lemma 4 charged at $`\varepsilon_4(\delta)`$, and Theorem 2 at $`\beta`$ itself, each with a factor and small added terms. Repeated blocks appear as a multiplicative factor, which stays under $`1 + 2^{-26}`$ across $`2^{64}`$ names for all rows, bodies and levers (Table 1). Evaluated for an ideal cipher with $`n_b = 2^{64}`$, the first term of Theorem 1 is $`2^{-190}`$ per call, which comes to $`2^{-62}`$ for $`2^{128}`$ calls, and whitening lowers it to $`2^{-286}`$ per call. Section 5 extends the result to the options of the specification, each at the bound in its statement. Section 6 covers adaptive corruption on an ideal cipher, at the adaptive bound $`\beta'`$ of the base file, and timing that reveals refused strings. The arguments are paper proofs, and no part of this file has a Lean counterpart.

Long streams play two roles in the proofs. Streams under the hidden seed must be uniform. All other streams are read as fixed functions of their keys, except in Lemma 4 of the proof, which needs the rounding errors of known pieces to stay within a margin. As outputs of $`F`$, the keys of these streams are known to the cheaters but not chosen by them. That makes the errors of the sets independent draws from a common distribution, and that distribution is bounded by short tests on one uniform key. Both steps model AES-256 as a pseudorandom permutation, the second against fixed tests.

## 1. The theorems

**The game** is that of the base file, where the terms of all set-ups name one form, *AES* in Theorem 1 and *whitened* in Theorem 2. A name reads four long streams under each seed: `source`, `mask` and `blind` under $`\mathsf{rid}`$, and `release` under $`H'(\texttt{pieces}; \mathsf{rid})`$ or, in key generation, $`H'(\texttt{move}; \mathsf{rid})`$. Those under the seed of $`C^+`$ are *hidden*, and all others are *known*. Pads, covers, layer keys and noise come from $`F`$ and $`H'`$ in all forms.

- $`n_b`$ caps the names on which an honest holder passes Join. Each was joined by all honest holders (step 1 of section 4), so the count of one caller bounds those of a set-up. [Section 9](../specs/frazil.md#9-beside-the-proof) and section 13 of the specification cap this count at $`2^{64}`$ for each set-up. $`n_b`$ sums over set-ups, and the figures below are for one.
- $`B_j`$ is the number of blocks that the body of its name lets hidden stream $`j`$ read, plus $`2^{11}`$ for spares, and $`\sigma`$ caps $`1.01\sum_jB_j^2/2^{129}`$ over all hidden streams of a run. Each $`B_j`$ is under $`2^{20}`$, and $`\sigma \lt n_b2^{-90.5}`$ (Table 1).
- $`\mathsf{Adv}_{\mathsf{prp}}`$ is the advantage in telling AES-256 under a uniform key from a uniform permutation $`\pi`$, with $`2^{20}`$ forward queries, in the time of the adversary and all honest parties.
- The *error of a set* $`g_{y,c}`$ is the part of the known error of item $`y`$ that the scaled pieces of one set give, as a function of its stream of pieces. It is the error of the piece of $`\varrho`$ over $`2^{22}`$, plus in two rounds those of $`\hat{u}`$ and $`\hat\Gamma`$ with the weights of $`c`$ over $`M_0`$. A *short test* is given by a profile, an index $`y`$, an admitted $`c`$, a sign and a real $`x`$. It reads the blocks of this item, 2,321 at most, and says whether $`\pm g_{y,c} \ge x`$. Let $`\delta`$ bound $`\Pr[\text{yes on AES under a uniform key}] - \Pr[\text{yes on } \pi]`$ for all short tests. So it is an advantage against tests that take $`y`$, $`c`$ and $`x`$ as advice. A uniform cipher has $`\delta \le 2^{-124}`$ but for $`2^{-360}`$, by Hoeffding's inequality over $`2^{256}`$ keys and a union over under $`2^{375}`$ tests.
- Put $`W^2 = 2^{-44}`$ and $`W_1 = 2^{-22}`$, plus $`7450/M_0^2`$ and $`895/M_0`$ in two rounds, $`n = n_0 - 1`$, $`t = 10.899\,W\sqrt{n_0}`$, and $`n_{\rm it} = 512`$ in three rounds and 128 in two. Let $`\tau_m(x)`$ be 1 for $`x \le 0`$, 0 for $`x \gt mW_1`$, and else $`e^{-2x^2/mW^2}`$. Define

```math
\varepsilon_4(\delta) = 2n_{\rm it}\big(1 + 2^{-80}\big)\sum_{j=0}^{n}\binom{n}{j}\delta^j\,\tau_{n-j}(t - jW_1) .
```

Let $`\beta`$ be the bound of [Theorem 1 of the base file](frazil-as-specified.md#1-the-theorem), and $`\beta(\varepsilon)`$ the same with no $`\varepsilon_{\mathsf{page}}`$ and with $`Q_h\varepsilon`$ added to $`\varepsilon_{\mathsf{open}}`$ and to the bracket.

**Theorem 1 (plain AES).** With $`\varepsilon_4`$ at its largest value among the profiles in use,

```math
\Pr[\mathsf{win}] \le 4n_b\,\mathsf{Adv}_{\mathsf{prp}} + e^{\sigma}\big(\beta(\varepsilon_4(\delta)) + n_b2^{-998}\big) .
```

If AES-256 is an ideal cipher, let $`Q_E`$ count the adversary's calls of it and of $`F`$, and the keys of all streams. Then the bound holds with $`Q_E2^{-256}`$ for $`\mathsf{Adv}_{\mathsf{prp}}`$ and for $`\delta`$.<sup>proof; constants [computed](../code/calc/variants/frazil_streams.py)</sup>

**Theorem 2 (whitened streams).** Take [section 13 of the specification](../specs/frazil.md#13-option-whitened-streams), with AES-256 as an ideal cipher. Let $`Q'_E`$ count all its calls but those for hidden streams, read $`n_b`$ as $`2^{64}`$ for each set-up, and put $`B = 2^{33}n_b`$. Then<sup>proof</sup>

```math
\Pr[\mathsf{win}] \le 2Q'_EB2^{-384} + B^22^{-383} + e^{\sigma}\big(\beta + n_b2^{-998}\big) .
```

**Table 1.** Blocks that a seed reads for one name, with no spare, and $`\log_2\sigma`$.<sup>[computed](../code/calc/variants/frazil_streams.py)</sup>

| Name | `source`; `mask`; `blind`; `release`, in thousands | one name | $`2^{64}`$ names |
|-|-|-|-|
| 17 of 25, three rounds: 36 attempts, 128 kits, 20 coins | 129; 51; 2; 49 | $`-94.6`$ | $`-30.6`$ |
| 17 of 25, two rounds: 36 attempts, 20 coins | 148; 50; 2; 37 | $`-94.3`$ | $`-30.3`$ |
| 512 kits and 128 coins alone, among 25 | 4; 3; 2; 149 | $`-94.6`$ | $`-30.6`$ |
| the most over all rows, bodies and levers | 538; 241; 13; 198 | $`-90.6`$ | $`-26.6`$ |
| key generation | 3; 4; 0.4; 0.7 | $`-102.8`$ | $`-38.8`$ |

Table 1 puts the factor from repeated blocks under $`1 + 2^{-26}`$ across $`2^{64}`$ names, with no added term. For one key with $`2^{65}`$ attempts and $`2^{64}`$ names the factor is under $`1 + 2^{-30}`$. The first term of Theorem 1 is the largest of the new terms. Evaluated for an ideal cipher with $`n_b = 2^{64}`$, it is $`2^{-190}`$ per call, or $`2^{-62}`$ for $`2^{128}`$ calls. The keys of known streams contribute $`2^{-104}`$ among 25. Whitening reduces these to $`2^{-286}`$ per call and $`2^{-182}`$. On plain streams with no ideal cipher, $`\mathsf{Adv}_{\mathsf{prp}}`$ is read at the time of a solver that forms all known streams. At 17 of 25 and $`2^{64}`$ names these hold about $`2^{102}`$ blocks in batches of 36, and $`2^{104}`$ in the largest batches. At one trial key for each block the first term is then $`2^{-88}`$ or $`2^{-86}`$ before any call of the adversary, above the far end of $`2^{-94}`$ in $`\beta`$.<sup>[computed](../code/calc/terms/frazil_robust.py); the price of a block estimated</sup>

**Table 2.** The largest power of two for $`\delta`$ at which $`\varepsilon_4 \le 2^{-320}`$, so that Lemma 4 of the proof keeps its size.<sup>[computed](../code/calc/variants/frazil_streams.py)</sup>

| $`n_0`$ | 3 to 10 | 12 to 21 | 120; 126 | 715; 1,716 | 24,310 to 1,081,575 |
|-|-|-|-|-|-|
| three rounds | any | any | any; $`2^{-7}`$ | $`2^{-9}`$ | $`2^{-12}`$ to $`2^{-17}`$ |
| two rounds | see below | $`2^{-120}`$ to $`2^{-99}`$ | $`2^{-51}`$; $`2^{-50}`$ | $`2^{-28}`$; $`2^{-22}`$ | $`2^{-15}`$ to $`2^{-18}`$ |

In three rounds the errors stay within the margin for 120 seeds or fewer. In two rounds, with 3, 4 and 10 seeds, $`\varepsilon_4(2^{-124})`$ is $`2^{-240}`$, $`2^{-242.8}`$ and $`2^{-314.5}`$ respectively. For comparison, the engine has $`\varepsilon_{\mathsf{call}} = 2^{-249}`$.

## 2. Hidden streams

**Lemma 1.** Take a game in which the keys of $`n_K`$ long streams are uniform and independent, and serve these streams only. Let $`\mathcal{G}^\circ`$ be the same game with tables of independent uniform blocks for these streams. An event that the player of the game can test has chance at most $`n_K\mathsf{Adv}_{\mathsf{prp}} + e^\sigma(p^\circ + n_K2^{-1000})`$, for its chance $`p^\circ`$ in $`\mathcal{G}^\circ`$. For an ideal cipher read $`Q_E2^{-256}`$ for $`\mathsf{Adv}_{\mathsf{prp}}`$.<sup>proof</sup>

*Proof.* Read a block only when a value or a refusal depends on it, which changes no view. Then each spare block follows a refused string. Halt when a stream has shown $`2^{11}`$ refused strings, and count this as the event. Up to the halt stream $`j`$ reads at most $`B_j`$ blocks, at distinct numbers. Replace the cipher under each key by a permutation of its own, one stream at a time. For an ideal cipher stop at a call under one of these keys that is not for its stream. In the game with permutations nothing reads the keys, so each call and each key of another stream meets one with chance $`n_K2^{-256}`$. Next, $`B`$ distinct blocks have under $`\pi`$ at most $`\prod_{i \lt B}(1 - i2^{-128})^{-1} \le e^{1.01B^2/2^{129}}`$ times their mass in a table, so each view has at most $`e^\sigma`$ times its mass in $`\mathcal{G}^\circ`$ ([the square term is a factor](seed-engine-adaptive.md#7-streams-from-aes-slots-and-erasure)). There a stream has under $`2^{19}`$ strings beside spares, each refusal asks for one more string at most, and each string is refused with chance under $`2^{-10}`$. So a halt has chance at most $`\binom{2^{19} + 2^{11}}{2^{11}}2^{-10 \cdot 2^{11}} \lt 2^{-1000}`$ for a stream. □

## 3. Known errors

**Lemma 2.** Let hidden streams be tables, let $`F`$ be a random oracle, and let each admitted $`c`$ be drawn apart from $`F`$, the tables and the cipher. For all names that hold a salt of each honest preparer, and all items under them, the known error is at most $`\eta/L`$ in size, but for $`Q_h\varepsilon_4(\delta) + Q_h^22^{-512}`$. This holds (a) for AES-256 with the $`\delta`$ of section 1, and (b) for an ideal cipher with $`\delta = Q_E2^{-256}`$.<sup>proof</sup>

*Proof.* Stop as in the proof of Lemma 4 there, which is the second term, and read the digests under `pieces` as names. Fix the ordinal of a name among the calls of $`H'`$, an index $`y`$ and a sign, and draw $`c`$ ahead. When $`\mathsf{rid}`$ is given, profile and seeds stand. The inputs of $`F`$ for the keys of its streams of pieces differ in the set $`U`$, whichever seeds the cheaters chose, and no call has held one. Order the $`n`$ known sets by the first call for their key, and let $`g_1, \dots, g_n`$ be their errors in this order. Each is under $`W_1`$ in size. Let $`g^\circ`$ be the error on a table, and put $`\rho = e^{2^{-104}}`$. Given all that came before the call for its key,

```math
\Pr[g_k \ge x] \le \rho\Pr[g^\circ \ge x] + \delta \quad\text{for all } x .
```

In (a) the key is uniform, so the left side is the chance of a short test on AES, and 2,321 blocks have under $`\pi`$ at most $`\rho`$ times their mass in a table. In (b) the cipher has been called under this key, or the key serves another stream, with chance at most $`\delta`$. If not, the cipher is a fresh permutation there, and we draw the blocks of the item at once, which is exact. So two equal keys count as a case of $`\delta`$ in (b), and need no step in (a).

For an increasing $`\varphi \ge 0`$, sum this bound over the steps of $`\varphi`$ up to $`W_1`$, which gives $`\mathbb{E}\varphi(g_k) \le \rho\,\mathbb{E}\varphi(g^\circ) + \delta\varphi(W_1)`$. Put $`t_0 = 10.9W\sqrt{n_0}`$, $`\Phi_0(s) = [s \ge t_0]`$ and $`\Phi_m(s) = \rho\,\mathbb{E}\Phi_{m-1}(s + g^\circ) + \delta\Phi_{m-1}(s + W_1)`$. Each is increasing, so by induction from the last set back the sum of the $`g_k`$ reaches $`t_0`$ with chance at most $`\Phi_n(0) = \sum_j\binom{n}{j}\delta^j\rho^{n-j}\Pr[S_{n-j} \ge t_0 - jW_1]`$, for a sum $`S_m`$ of $`m`$ independent values $`g^\circ`$. Fix all pieces in the tables but the $`\upsilon`$, which have strings and spares of their own. Then the errors are independent, with ranges of length 1, factors of norm at most $`W`$ for each set and means under $`2^{-264}`$ in size. The gap from $`t`$ to $`t_0`$ holds these means, so Hoeffding's inequality gives $`\tau_m`$, and $`S_m \lt mW_1`$ gives its zeros. Also $`\rho^n \lt 1 + 2^{-80}`$. Plain roundings take the rest of the margin, as there. A union over signs, indexes and names ends the proof. □

## 4. Proofs of the theorems

*Theorem 1.* Follow section 6 of the base file.
1. *Keys.* Take its step 0, and its step 1 up to the stop at calls that hold a hidden key, with no stop at $`\mathsf{E}`$. Stop at two equal digests among names and those under `pieces` and `move`, which is a part of $`\mathsf{B}_1`$. Let Join fail unless all honest holders have joined the name. This rule of the middle game reads pair keys only, and $`\varepsilon_{\mathsf{eng}}`$ holds its price. Now only names that pass Join use their streams, and the keys of hidden streams are answers of a random function on distinct inputs.
2. *Streams.* Apply Lemma 1 with $`n_K = 4n_b`$ to a win with no stop so far. The solver plays all parties, runs AES on all other streams and answers the oracles. The terms of step 1 are terms of $`\beta`$, and $`e^\sigma \ge 1`$.
3. *The rest.* Lemma 1 (a) of the base file now holds for hidden streams, and spare blocks have the numbers $`2^{64}a + s`$, so its part (b) holds too. Known streams are fixed functions of keys that $`F`$ gives. The later steps read them in four places. The simulator of [the engine](seed-engine.md#6-the-theorem) names known pieces from known keys, and its Lemma 4 fixes them, here with the answers of $`F`$ and the cipher, which are apart from those of the chain. [Proposition 1 on keys](serac-keys.md#1-key-generation) takes named pieces of 26 bits. Lemmas 1 to 3 and 5 of the proof, and hops 3 and 5 to 8, fix known pieces or read them as offsets. Hop 4 draws each $`c`$ apart from all streams and aborts at a known error past the margin, which Lemma 2 prices, outside the bracket and in it. The forger runs AES, or draws the ideal cipher itself. □

*Theorem 2.* Step 1 stands, with the label `tosses` beside `pieces` and with the stop at $`\mathsf{E}`$ for the keys under it. In step 2 keep the halt on spares. The proof of [Lemma 2 (b) on a cipher](seed-engine-cipher.md#3-two-lemmas-on-the-cipher) puts lists of distinct uniform blocks, which no oracle shows, in place of the hidden streams. None of these streams opens here, and only the calls that $`Q'_E`$ counts reach the cipher, so this step costs the first two terms. The proof of Lemma 1 then leads from distinct blocks to tables. The lists ask for uniform keys of 64 bytes, a cap on the count of hidden streams, which callers keep, and for each use a set of numbers that is fixed ahead. The engine refuses a region past block $`2^{23}`$, which leaves under $`2^{31}`$ numbers with spares, and pieces and masks under `release` lie in one set of under $`2^{27}`$ numbers under any profile and body. So the caps sum to at most $`B`$.

In step 3 the pieces $`\upsilon`$ lie in pages under keys that $`F`$ gives on set-up, set and $`H'(\texttt{tosses}; \mathsf{rid})`$. A slot of 17,408 blocks holds the strings of 512 kits and 128 attempts apart. So Lemma 1 (a) and (b) of the base file hold for these streams, under known seeds too, at $`\varepsilon_{\mathsf{page}}`$. They are apart from the cipher and from all other keys. The argument for Lemma 4 of the proof fixes all other pieces first, so this lemma holds on these pages with its term. □

## 5. Options and other forms

**Corollary 3.** For static corruption, Theorems 1 and 2 hold for each form of Table 3, in the game and under the premises of the statement in its second column, where $`\beta`$ is the bound there and $`Q_h\varepsilon`$ stands beside each term that prices Lemma 4 of the proof. The sealed form takes Theorem 1 only, with 5 for 4 and $`2^{-997}`$ for $`2^{-998}`$. Few signers on seeds have no specification, and take a premise on the layout.<sup>proof</sup>
- (L) A name fixes its program and the position and form of each word and string, and each value has words or strings of its own. It reads four long streams under a seed, keyed as specified. Strings have four bytes modulo $`q`$ or eight modulo $`P`$, with spares as specified. A stream reads under $`2^{19}`$ strings and $`2^{20}`$ blocks, spares among them, at numbers in a set of under $`2^{31}`$ that profile and use fix. A name has under $`2^{19}`$ kits, and both strings of a kit lie in one stream, or on whitened streams its $`\upsilon`$ in pages that are keyed as in section 13.

**Table 3.** Forms, and what their own steps read of long streams.

| Form | Bound on streams from Keccak | What its steps read |
|-|-|-|
| late approval | [Corollary 3 (a) of the base file](frazil-as-specified.md#7-adaptive-corruption-second-committees-and-options) | no batch; the split of the verdict reads $`\bar{p}`$, at each value of the known pieces |
| levers | its Corollary 3 (c) | Lemmas D and A read hidden sources, and the $`\chi_U`$ of known sets as named values; Lemma H keeps $`W`$ and $`W_1`$; Lemmas Y and I read messages |
| the sealed form | its Corollary 3 (b), static | also $`\sigma_l`$ and $`\delta_l`$ of honest $`l \in C^+`$ as hidden |
| coverings, fixed signers, folds on slots | [Theorem 1 (a) and (c) on coverings](frazil-coverings-as-specified.md) | `release` under $`V^+`$ of the second set-up for fixed signers; $`n_0`$ counts the family of the pieces; a move is a name |
| second committees | Corollary 2 (b) of the base file, static | inner names, which $`n_b`$ counts |
| [few signers on seeds](frazil-alone.md#3-the-theorem) | the theorem there, from real messages | Lemma 4 in three rounds; blinds, screens and factors as hidden sources |

*Proof.* Each proof follows the seven steps of [Theorem 3 on keys](serac-keys.md#3-the-joined-bound), so steps 1 and 2 of section 4 go in after its step on keys. The third column lists what it reads beside step 3 there. Four forms need more.
- *The sealed form.* Let $`n_b`$ count names on which an honest process passes Join, under the rule of its middle game, and read salts at their first draw, as its proof does. All processes on a name read the same blocks. One set $`U' \supseteq C`$ of $`f`$ holders that meets $`C^+`$ in $`C`$ only omits each honest $`l \in C^+`$. Take the stop at a call that holds its seed into step 1, count its stream of pieces as a fifth hidden one, and give away all blocks of this table but those of $`\sigma_l`$ and $`\delta_l`$. In Lemma 2 the error of this set is $`g^\circ`$.
- *Fixed signers.* A batch reads three streams under $`C^+`$ and its pieces under $`V^+`$. Its name holds the names of the move, so the second seeds stand before it. The second set-up has the terms of the key, so its streams take the same form, and whitened ones give the $`\upsilon`$ under its seeds. A move reads 384 blocks under $`H'(\texttt{key-move}; \mathsf{rid})`$. Add this label to the stop in step 1.
- *Second committees.* Outer names read other entries of $`F`$, so their keys are apart from the hidden ones, and their calls of the cipher count in $`Q_E`$ and $`Q'_E`$. Names on set-ups of another form are outer.
- *Few signers.* Under (L) Lemma 1 (a) and (b) of the base file and the counts of sections 2 to 4 stand, with $`\sigma`$ summed on the layout, $`n_{\rm it} \lt 2^{19}`$ and short tests at all positions that (L) admits. Read preparers for holders in step 1, and let $`n_b`$ sum the caps over the profiles in use. □

In three rounds Lemma 2 reads names, keys, the margin and two strings for each kit. Up to 5,200,300 seeds and $`2^{19}`$ kits, $`\delta = 2^{-24}`$ keeps $`\varepsilon_4 \le 2^{-320}`$. So on plain AES it takes the place of Lemma 4 of the proof in each form in three rounds that keeps this margin, tests each kit once and keeps both strings in one stream, keyed as specified under a name with honest salts, as the specifications of [the robust form](../specs/frazil-robust.md) and of [outside signers](../specs/outside-tables.md) do. Short tests are then read at the positions of the form, and a set whose stream is a table has the error $`g^\circ`$.<sup>proof; [computed](../code/calc/variants/frazil_streams.py)</sup>

## 6. Adaptive corruption

Take the games and letters of [the file on a cipher](seed-engine-cipher.md) ("there"), for an ideal cipher $`E`$, classical queries and one form for all set-ups. By [section 1 there](seed-engine-cipher.md#1-streams-and-counts) **the game forms all streams of a name, for all sets, at the first honest join,** with those under the digests `pieces`, `move`, `key-move` and `tosses`. A move counts as a batch. So $`n_\kappa`$, $`B`$ and $`\sigma`$ count four streams for each seed and each name that any honest holder joins, and the caps of all callers add up. Let $`Q_E`$ also count the adversary's calls of $`F`$, and let $`\varepsilon_{\mathsf{c}}`$ read the $`\varepsilon_{\mathsf{call}}`$ of the bound at hand, which is $`2^{-249}`$ in the base file. Let $`\beta'`$ be the bound of Corollary 2 (a) of the base file, and $`\beta'(\varepsilon)`$ the same with $`Q_h\varepsilon`$ beside each term for known errors. Under Theorem 4 the rows of inputs that ask for $`F`$ or pages (A5 and A15 of [the adaptive file](frazil-adaptive.md#1-results), and their like in the files below) admit the form on the cipher, from the caller's own record.

**Theorem 4.** A win has chance at most $`\varepsilon_{\mathsf{c}} + e^\sigma\beta'(\varepsilon_4(\delta'))`$. On plain streams $`\delta' = (Q_E + n_\kappa)2^{-256}`$. On whitened streams $`\delta' = n_\kappa2^{-256}`$, and $`n_\kappa2^{-350}`$ stands beside $`\mathsf{Adv}_{\mathsf{KO}}`$, for $`n_\kappa \le 2^{100}`$. The same holds for Corollary 3 (a) of the base file, for its Corollary 2 (b) outside the mobile game, for Theorem 1 (b) and (c) on coverings and, under (L), for [Theorem 3 on few signers](outside-adaptive.md#5-frazil-with-few-signers), each in its game, under its premises and with its bound under adaptive corruption for $`\beta'`$. The forger writes the blocks of a stream into $`E`$ when it opens, on whitened streams with a second ideal cipher, and adds a few calls for each of the $`n_E`$ numbers that readers list.<sup>proof</sup>

*Proof.* A name fixes profile and body, so the program and the position and class of each word and string. Strings have four bytes modulo $`q`$, refused with chance under $`2^{-10}`$ and with four spares in a block, or eight bytes modulo $`P`$ or $`M_0`$, and a stream has under $`2^{19}`$ of them. On whitened streams the proof of Theorem 2 gives one set of under $`2^{31}`$ numbers for a use under all profiles. On plain ones the caps on a body give such a set, whose size enters no term. So (R) there holds with one cap for a use, and Lemma 1 (b) of the base file gives (F). For few signers (L) gives both on long streams, with a cap for each profile, and all other values have labels of their own.

[The proof in the adaptive file](frazil-adaptive.md#3-proof-of-theorem-1) consists of steps 1 to 10 of [the ledger](seed-engine-falls-quantum.md#2-the-ledger) and of free steps. The base file adds step 0, which counts calls of $`\mathsf{G}`$, and exact values, a free step on tables. Steps 1 to 4 pass to tables as [Theorem 4 there](seed-engine-cipher.md#7-proofs-that-set-streams) asks, and no later step reads the key of a hidden stream. Steps 5 to 8 and 10 and the two added ones are of its first two kinds, and the hop to key-only forgery is of the third. So its proof serves all but step 9. On whitened streams the pages of the $`\upsilon`$ keep the stop at $`\mathsf{E}`$, which counts calls of $`F`$ and $`H'`$. It remains to bound known errors in $`\mathsf{G}^\circ`$.

Fix ordinal, index, sign and $`c`$ as in Lemma 2, for a [covered](seed-engine-adaptive.md#3-soundness-needs-no-guess) name, so that all seeds stand before it. Each live position lies under such names. The mark lies on a set that is hidden at the first honest join, and a swap moves all marked pieces of a set with their $`\upsilon`$. So the known error sums the errors of the $`n`$ unmarked sets as they stand at this join. Order the sets that are exposed by then by the first call of $`F`$ for their key for pieces, or on whitened streams for this key or that of the $`\upsilon`$, where the game draws both. Put all others at the join. A set that is hidden then has the error $`g^\circ`$.

On plain streams let the game call $`E`$ at once under each key that $`F`$ gives to the adversary. Then a later write under this key implies $`\mathsf{Hit}`$. A fresh key has been called or written, or serves another stream, with chance at most $`\delta'`$, and else $`E`$ is a fresh permutation there. This is the inequality in the proof of Lemma 2, and the rest of that proof stands.

On whitened streams call the step of an exposed set *touched* if the first 32 bytes of its key for pieces are those of one of the $`n_\kappa`$ keys that are drawn ahead, which has chance at most $`\delta'`$. Else no list is written under it, so $`E'`$ and the key fix all pieces of the set but the $`\upsilon`$, and these are uniform given all that came before. For a set $`J`$ of $`j`$ steps and $`\lambda \gt 0`$, take the product of $`[k \text{ is touched}]`$ over $`J`$ and of $`[k \text{ is not touched}]\,e^{\lambda g_k}`$ over the others. Step by step its mean is at most $`\delta'^je^{(n - j)\lambda^2W^2/8}`$, beside the means of the errors. Markov's inequality and the sum over $`J`$ give $`\varepsilon_4(\delta')`$.

*The further proofs* read known errors by the same lemma, on the pieces of one family and for inner names. Their own steps are of the first two kinds. Late approval adds writes over $`\mathsf{G}`$, whose stops count calls, and free steps. On coverings picks and marks lie on hidden members, enclosure changes when a value is shut, and the counts run over the members of all set-ups. For few signers deposits and the rule on replies are free steps on pads and hidden sources. Beside other committees names on set-ups of another form are outer, $`\sigma`$ and $`B`$ read inner names, $`n_\kappa`$ and $`n_E`$ count the streams of all names, the keys of outer names go to the environment, and the streams of a list open at its handover. □

At 17 of 25, with $`2^{64}`$ names per caller and $`2^{128}`$ calls, the factor $`e^\sigma`$ amounts to 0.03 bit for batches of 36 and 0.37 bit for the largest batches. Guessing the corrupt set costs 20.8 bits. The term $`\varepsilon_{\mathsf{c}}`$ is $`2^{-37.3}`$ on plain streams and $`2^{-133}`$ on whitened ones. On whitened streams $`\varepsilon_4(\delta') \le 2^{-320}`$ holds on each row. Under the guess, the matching term of Theorem 1 is $`2^{-41.2}`$. At these counts Theorem 4 is therefore tighter than a static theorem under the guess on whitened streams. On plain streams it is tighter only in the advantages against key-only forgery and ML-KEM.<sup>[computed](../code/calc/variants/frazil_streams.py)</sup>

**Time.** Let time show [the lists of refused strings](frazil-as-specified.md#2-streams-and-labels). The static theorems count only names that pass Join, so they take one rule, which [Algorithm 1 of the engine](../specs/seed-engine.md#3-a-batch) states and the crates of [the engine](../code/seed-engine/src/run.rs) and [Frazil](../code/frazil/src/batch.rs) keep.
- (J) A holder reads no long stream under $`\mathsf{rid}`$, or under a digest of it, before its test of Join has held.

**Corollary 5 (time).** If time shows all lists, Theorem 4 holds with no change, and so do Theorems 1 and 2 and Corollary 3 under (J).<sup>proof</sup>

*Proof.* The proof of [Proposition 5 of the base file](frazil-as-specified.md#8-known-bytes) gives (F) for the specification and its options, and [that on coverings](frazil-coverings-as-specified.md#6-proof-of-theorem-1) for moves and second set-ups. Both forms of the cipher read distinct numbers at distinct inputs, and the $`\upsilon`$ under `tosses` have fixed places. For few signers (L) gives (F) on long streams, and all other values have labels of their own.

*Static corruption.* In step 1 of section 4 lists are messages, and by (J) only names that pass Join show lists of long streams, so $`n_b`$ stands. In Lemma 1 a list follows from blocks on which a refusal depends. So no further block is read, and the solver forms the lists, as the player in Lemma 4 on whitened streams does. On tables the rest of the proof of Proposition 5 serves, and in the sealed form the list of the fifth table follows from the blocks that are given away. In Lemma 2 the list of a known stream comes after the call for its key, so the bound on each $`g_k`$ stands.

*Adaptive corruption.* The game forms all streams of a name at the first honest join, and their readers list the blocks behind each list. So Lemmas 2 to 4 there hold with the lists in the view, and the same steps serve in $`\mathsf{G}^\circ`$. The bound on known errors reads the sets as they stand at this join. A list under an exposed seed comes after the call for its key, and one under a hidden seed comes after this join. □

## 7. What the rules are for

| Rule | Step | Without it |
|-|-|-|
| The key of a stream names the set $`U`$. | Lemma 2 | Cheaters make equal seeds, and equal errors add up. With a tenth of the seeds among 25 equal, the known error passed the margin in 0.80 of the draws.<sup>[measured on a toy](../code/calc/variants/frazil_falls_inputs.py)</sup> |
| The key comes from $`F`$ on a name with honest salts. | Lemma 2 | With [pieces that cheaters pick](frazil.md#5-the-theorem) the error in three rounds can reach $`nW_1`$, which passes the margin from 121 seeds on. At 17 of 25 in two rounds $`2^{22}`$ releases on such pieces gave the key.<sup>[measured](../code/calc/security/attacks-frazil-named-pieces.py) on values</sup> |
| A name serves one batch, and a position one value. | Lemma 1 | Two responses lie under one mask, which gives $`\mathbf{s}_1`$. |
| The body caps attempts, kits and coins. | Lemma 1, Theorem 2 | $`\sigma`$ grows with the square of a batch, and $`B`$ with its size. |
| Callers cap the requests that they join on a set-up, on plain and on whitened streams. | Theorems 1, 2 and 4 | In three rounds batches of kits alone need no approval and count no attempt, so $`n_b`$, $`\sigma`$ and $`B`$ have no bound. |
| (J) | Corollary 5 | Time shows lists under names that never go on, so $`n_b`$ counts each name that any honest holder joins, and the caps of all callers add up. |
| Whoever relies on whitening tests the form in reports on the set-up. | Theorem 2 | A key on plain AES is taken for one under Theorem 2. |

## 8. Limits

- *The cap on names.* On plain AES a call of the cipher does not name a key: one key search covers all $`4n_b`$ hidden keys at once. It therefore falls to callers to enforce the cap on $`n_b`$, as the rule in section 7 requires, and the protocol does not check it at any step.
- *Small groups in two rounds* keep $`\varepsilon_4 \le 2^{-320}`$ only up to $`\delta = 2^{-120}`$, $`2^{-111}`$ and $`2^{-99}`$ for 12, 15 and 21 seeds (Table 2), and for 3, 4 and 10 seeds not even at the $`2^{-124}`$ that section 1 shows for a uniform cipher. There the term $`Q_h\varepsilon_4`$ is $`2^{-112}`$, $`2^{-114.8}`$ and $`2^{-186.5}`$ at $`Q_h = 2^{128}`$. It stands once outside the bracket and once inside, where $`2Q2^{-160}`$ is $`2^{-94}`$ at $`Q = 2^{65}`$.<sup>[computed](../code/calc/variants/frazil_streams.py)</sup> For whitened streams, and for streams from Keccak, no assumption on $`\delta`$ is needed.
- *The ideal cipher* is a model. Theorems 2 and 4 hold in it, while Theorem 1 does without it.
- *Quantum queries* on whitened streams fall under [Theorem 4 (d) on other parameter sets](other-sets-frazil-adaptive.md#3-the-theorems), for sections 1 to 9 and 13 of the specification.
- *Outside these theorems:*
  - quantum queries on plain streams or on the forms of Table 3;
  - the mobile game;
  - protected keys on plain set-ups beside protected keys on whitened ones;
  - the hidden streams of forms outside Table 3 ([outside signers](outside-tables-streams.md) and [the robust form](frazil-robust-streams.md) are each treated in another file);
  - the sealed form on whitened streams, a combination the engine refuses;
  - the sealed form and the levers on a cipher when corruption is adaptive.

*Credit.* The tail bounds are applications of Hoeffding's inequality (Hoeffding, 1963). Lemma 1 follows [the engine under adaptive corruption](seed-engine-adaptive.md#7-streams-from-aes-slots-and-erasure) in counting repeated blocks as a factor on the mass of each view rather than as an added term, which is Theorem 2.2 of [Bernstein, 2005](../references.md#ber05). The rest builds on [the base file](frazil-as-specified.md), on [the engine](seed-engine.md) and on the engine's file [on a cipher](seed-engine-cipher.md).
