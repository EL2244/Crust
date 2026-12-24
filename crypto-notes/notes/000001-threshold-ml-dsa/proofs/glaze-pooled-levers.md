# Levers on the pooled pick: steps and lemmas

Two changes to [the pooled pick](glaze-pooled-pick.md), referred to below as PP, are given here. Both appear in [the specification of the pooled pick](../specs/glaze-pooled-pick.md).

- Section 1 removes the round in which the parties report the verdict. By Lemma A, the bounds on PP's games continue to hold.
- Section 2 replaces a step of the front and its cover with a coarse first test. Lemma B shows that PP's Lemmas 3, 4 and 7 hold for it with a shifted boundary.

Lemma A is a reduction to PP, while Lemma B is proved for the new test and checked on a grid. Both are stated in PP's model and under PP's premises. Like PP, the present file is a sketch. Unless stated otherwise, values, kits, premises and games are those of PP. The engine is the sole source of MACs, and Premise E is taken for the layout that holds the kits below. A step or lemma cited only by its number is one of PP's.

The form of a row also fixes the first test (fine or coarse) and the last step (a verdict or none). For that reason the dealer lists both before the deal, the row's record fixes them beside the length $`R`$ (in the specification through the number of the row), and a pool runs its row's form solely on kits of that same form. A party forms the task from its entry and never takes it from the coordinator.

## 1. No round for the verdict

*Change.* Step 13 opens $`\delta'' - \phi''`$ only, and step 14 goes. Each party answers as in step 15 after step 13, whatever $`b`$ is, and the nonce then ends. A nonce that ends low or guarded ends as before. A search holds no cover for a verdict. On the chain and on the tree the last multiplier is $`s^2\nu^{\beta + b_{48}}`$, where $`b_{48}`$ is the top bit of the exact mask and $`\beta`$ is a fresh secret bit in the exact kit of the same search. The shared bit $`[b]`$ is $`1 - [\beta]`$ if bit 48 of the opened cell is 1 just where the last test is a square, and $`[\beta]`$ otherwise.

**Lemma A.** Each bound on a win in PP from Game 3 on holds with this change.<sup>proof</sup>

*Proof.* Take both protocols from Game 3 on, with Premise E for the smaller layout. There an adversary against the new protocol gives one against PP. It makes any report on $`\delta - \phi`$, reports 1 in step 14, ignores the sums of the first check and of the verdict, and draws nothing else. The honest messages differ only in that views do not hold these two sums, which are public. By Lemma 7 (c) the seeds open only on a true nonce with $`b = 1`$, so the coordinator learns $`b`$ from the seeds and nothing more. $`\square`$

Each answer, refused or not, is an answer in PP, which is why $`Q_s`$ counts refused answers too. The exact test is now followed by one check only, $`\delta''`$. It reads all of the nonce's openings and also $`b - 1`$ as an error, under weights hashed after the last report, and step 11's cover is retained. The $`3T`$ sums of step 15 become the coordinator's seeds, and if no valid signature results, the coordinator moves on to the next nonce. No list of the test on blank kits (row 41 of PP's tables of inputs) holds $`\beta`$ or a kept product with it.

A refused response is now sent too, hidden only under its seed. Hence, as part of answering, a party erases the seed together with its bytes, the nonce, the front, the search, a spent spare and all shares the run formed from them, and after the call the party's caller erases the copy of the bytes it keeps. Nothing among these is ever opened except the seeds that open on a pass. To an honest coordinator, a blind error by a corrupt signer is indistinguishable from a refusal. The coordinator's sole recourse is to drop a signer set whose refusals come at a higher rate than the row's, and doing so singles out no signer.

## 2. A coarse first test

A *cell* is 256 units, and the *gap* is $`\mathsf{g} = 538`$ units. The front holds a coarse kit in place of a step and its cover.

*Coarse kit.* A mask $`\rho = 2^8\mathsf{U}\rho_{\rm hi} + \rho_{\rm lo}`$, where $`\rho_{\rm hi}`$ has bits $`b_0, \dots, b_7`$ and $`\rho_{\rm lo}`$ is $`2^4\mathsf{U}`$ times four bits plus a low input on $`[0, 2^4\mathsf{U})`$. A multiplier $`t = s^2\nu^{b_7}`$. Shared with MACs: $`\rho`$ in two parts, $`t`$, $`tb_0, \dots, tb_6`$. In the same kit, with no MAC: $`\phi`$ with four keys and their products, and $`\phi^\circ \in \mathbb{F}_{P^2}`$ with two further keys $`\hat\Delta^\circ_j`$ and the products $`\hat\Delta^\circ_j\phi^\circ_j`$ and $`\hat\Delta^\circ_j\Delta_j`$.

- *Round (a).* Open $`\mathsf{v} = 2(u - S_K - \mathsf{g}) + \rho`$, and $`\Delta\mathsf{v} - \phi^\circ`$, and $`\delta - \phi`$. Here $`\delta`$ reads all openings of step 9, with weights hashed after the last of them was reported.
- *Round (b).* Let $`\mathsf{v}'`$ be the report, and $`\varepsilon'`$ be $`\phi^\circ`$ plus its reported sum less $`\Delta\mathsf{v}'`$. Open $`y + \sum_j\hat\Delta_j\delta'_j + \sum_j\hat\Delta^\circ_j\varepsilon'_j`$, where $`y`$ is $`t`$ times the form for the seven low bits of $`\lfloor\mathsf{v}'/2^8\mathsf{U}\rfloor`$ with the carry 0. Refuse $`\mathsf{v}' = P - 1`$ and a reported zero.

When the character and the top bit point to *above*, the nonce ends high. If they do not, the search proceeds as in step 10, with the guard beside its first step, and $`k = K`$ whenever $`u`$ lies above $`S_{K-1}`$. In a wider search the guard accompanies the first level and no radix is below 2, which guarantees that this level has a test. The gap is added by the coarse test and by no other. The reports on $`\mathsf{v}`$ and $`y`$ feed into each check that follows. A row must have $`S_K \ge 246`$ units for all scores.

**Lemma B.** Lemma 3 holds for this test with $`2^8\mathsf{U}`$ for $`\mathsf{U}`$, so *above* holds exactly if $`u - S_K \gt x_K`$ for a shift $`x_K \in (0, \mathsf{g}]`$ that $`\mathsf{v}`$ and the low inputs fix. Lemma 4 holds with this $`x_K`$, with $`S_K + \mathsf{g}`$ for $`S_K`$ in its conditions, and with $`2R - 541`$ units in the mass of guarded. Lemma 7 holds, with two guesses at $`\Delta`$ for this test.<sup>proof; [checked on a grid](../code/calc/variants/pooled_levers_lemmas.py)</sup>

*Proof.* The mask has the shape of Lemma 3. Its range asks $`u - S_K - \mathsf{g} \lt R - 768`$ units, and $`u \lt R + 16`$ units gives this from $`S_K \ge 246`$ units. The shift of Lemma 3 lies in $`(-2.1, 0]`$ cells, and the gap lifts it over zero. So the last interval keeps its whole length, and the excess $`x_K`$ joins the mass of (fail, $`K`$), where it is known to the cheaters and linear. If the test says not above, then $`S_K - u \lt R - x_K`$, or $`S_K - u`$ lies in $`(2R - \mathsf{g}, 3R)`$. In the first case no later step wraps and the guard passes, and in the second it fails. In round (a) each sum carries a mask of its own. If an opening of step 9 was false, $`\delta' \ne 0`$ but for a guess. If $`\mathsf{v}' \ne \mathsf{v}`$, then $`\varepsilon'`$ is $`\Delta(\mathsf{v} - \mathsf{v}')`$ plus the error of a report that was made with only $`\Delta\mathsf{v} - \phi^\circ`$ in view, so it is nonzero but for a guess. Either way a fresh key hides $`y`$. The two sets of keys are independent, so no error in one sum can be fitted to the other. $`\square`$

The condition of 246 units is needed solely for the printed range of Lemma 3, because at $`T \le 17`$ no point reaches the wrap.

In the bounds on PP's games, $`\ell_0`$, $`\ell_{\rm g}`$ and the abort of Game 7 read $`S_K + \mathsf{g}`$ (the abort is at $`S_K \gt 4R - \mathsf{g}`$), which scales $`R`$ up by the factor $`1/(1 - \mathsf{g}/R)`$, or 1.7%. In the term for a wrap of the exact test, $`P_K`$ becomes $`P_K + \mathsf{g}`$. The new $`x_K`$ goes into the ideal mass of (fail, $`K`$) and is fixed at Reveal, as are the other shifts. PP's figures for $`\mu`$, the mean on edge views, the chance of the abort and the chance at $`2R`$, with the $`\mathsf{b}^3`$ patterns of a first level, are conditions on the row at $`S_K + \mathsf{g}`$. So are the premises of Lemma 5 on $`\omega^2`$, $`\bar{m}`$ and $`v_k`$, and its bound $`\sum_nn!\lvert a_n\rvert \le 11`$ on the envelope. A row's length, gap included, has to keep within Lemma 8's $`R \le 600`$, and at that length its envelope must meet PP's two bounds, as on [rows 11 to 17 of the specification](../specs/glaze-pooled-pick.md#6-the-fast-form).<sup>[computed](../code/calc/variants/pooled_pick_certified.py)</sup>

The coarse mask is one structured mask and falls under the cap of ten per nonce, which a party tests at the start of a pool and when it takes the pool (rows 15 and 40 of PP's tables of inputs), and from which $`Q_{\rm m} \le 10Q_a`$ and $`\Lambda_{\rm m} \lt 0.63`$ follow. PP's $`2^{-72.6}`$ for the checks charges one guess at $`\Delta`$ to a check and its travel together. Lemma B's count is one guess for each check and one for each travel; under it, the fullest pools with radices up to 8 allow 14 guesses per nonce and the term does not reach $`2^{-72.1}`$.<sup>[computed](../code/calc/variants/pooled_engine_checks_toy.py)</sup> For $`K \le 128`$, under the cap on masks, with halving or with one to three radices from 2 to 16 whose product is $`K`$ or more, the mass of the lists of the test on blank kits is at most $`161P^{-2}`$ per nonce.<sup>[computed](../code/calc/variants/pooled_levers_inputs_toy.py)</sup>

*What dropped rules give away.* Table 1 lists, for each rule of the two changes, what shows or passes when that rule is dropped. [A toy](../code/calc/variants/pooled_levers_inputs_toy.py) plays the attacks among three signers, with dealt kits and inputs, an ideal final check, scores as inputs and a number for a response. Some plays run in forms of [the idea page](../ideas/test-hidden/glaze-pooled-levers.md), on the larger circle or with the response directly after the exact test, where the dropped rule is the same.

| Change | Rule dropped | What showed or passed |
|-|-|-|
| coarse first test | the gap | a point under $`S_K`$ ends high,‡ so the last interval is clipped (its size on the grid only) |
| coarse first test | the end at a coarse high | verdicts out of order on a true run, beside a guard that passes |
| coarse first test | cover; travel; late weights | a verdict of a false nonce |
| coarse first test | the verdict of the guard | a response from a false interval |
| coarse first test | each radix is 2 or more | a first level with no test skips the guard, and a response from a false interval opens |
| both | the task is formed | a response from a false interval, on a line that the coordinator names short |
| both | the cap on masks | a pool past it answers |
| no round for the verdict | $`b_{48}`$ in the last multiplier; its secret bit | a refused response; verdicts of shifted exact tests |
| no round for the verdict | no list of blank kits reads $`\beta`$ | $`\beta`$, beside zero shares |
| no round for the verdict | the cover of step 11 | $`\mathsf{y}`$ after a false verdict |
| no round for the verdict | this cover and the whole list in $`\delta''`$ | a response after a false verdict |
| no round for the verdict | late weights in $`\delta''`$ | a response after errors that cancel |
| no round for the verdict | $`b - 1`$ in $`\delta''`$, with no verdict | a refused response |
| no round for the verdict | the bytes, the search and the front are wiped | a later read opens a refused response, twice; it gives point and scores |

**Table 1.** What shows or passes when a rule is dropped. At ‡ the point is moved to a place that a uniform point meets rarely.<sup>[measured](../code/calc/variants/pooled_levers_inputs_toy.py)</sup>

## Credit

A check that travels with an opening is that of [Moulin's three rounds](moulin-unaided-three-rounds.md). The margin absorbing the error of a truncated comparison is taken from PP.
