# Earned responses on a menu: further properties

The prerequisites are [the five changes](rime-earned-nearer.md) (file A), [the further properties of the base](rime-earned-properties.md) (file P) and [their join](rime-earned-together.md) (file J), whose notation, steps and games this file borrows. E is [the base](rime-earned.md). As there, the first, second and third file are the proofs for [one signer set](rime-capped.md), for [any set](rime-capped-any.md) and for [the levers](rime-capped-levers.md).

The five changes of Earned responses on a menu gain five further properties:

- an adversary that queries the hash in superposition;
- the strong form, with responses counted;
- a party that repeats bytes, or whose state is reset or cloned;
- adaptive corruption;
- one long-term seed that serves several descriptions.

Results here are short lists of edits to a proof that already holds for the base or for one menu, and each stops at the solvers and instances of the proof that it edits.

Theorem 1 is set in the model of quantum queries, static corruption and one description, whether the seeds are made in runs of the holders or come from a deal. With a deal comes a new premise, (F), about what is visible of a try before its hand-out. Theorem 3 reaches the strong form, the guards and adaptive corruption, for classical and quantum queries and one description. It adds a rule, (U5), and against quantum queries a dealer again needs premise (F). Section 4 has the attack that (U5) blocks. Theorem 4 permits one long-term seed to back several descriptions, under static corruption and classical queries.

## 1. Results

| Property | Statement | Change | What the proof pays |
|-|-|-|-|
| quantum queries | Theorem 1 | none; the padded opening (Q1) spares a database | $`B((1 + w')R, 256)`$ for the chain |
| strong form, counted by responses | Theorem 3 | none; a void coin against quantum queries | $`\log_2e(n_{\rm rel} + 1)`$ bits on SelfTargetMSIS in place of the flip, or the bits of the coin |
| repeated bytes, state reset or cloning | Theorem 3 | a local guard; under (C23) a token for each row and set | nothing, or a term for cloned credits under (C22) |
| adaptive corruption with quantum queries | Theorem 3 | none | the guess of P |
| several descriptions on one seed | Theorem 4 | four rules of the host | a bit for each doubling of the lists, as in P |

**Table 1.** What each property changes and costs.

## 2. Setting

A *menu* meets the conditions of [Theorem A8](rime-earned-nearer.md#the-join), and all statements take the premises of that theorem. A row of a menu is a parameter set. As in A, sessions hash gid, which is kid, a view also hashes the number of its row, and samples hash the salt. The link of a dealer is ideal.

Let $`\mathsf{G}`$, $`m`$, $`K`$ and $`e_1`$ be the largest values over the menu, and put $`w' = \sum_{z=2}^{h}\binom{g-2}{z-2}`$. This is the number of groups of holders that hold two given holders: 99 at $`h = 6`$ and 128 at $`h = 9`$. *Tries* of a deal are [those of the file on the link](rime-earned-deal.md#1-the-two-games), with the chain and the checks of step 6 added, and $`p`$ is the chance that all draws, tests and checks of a try pass on uniform strings. A try ends at a verdict that fails or at the hand-out. Deals that are given up and started again add their bounds.

*Silent calls* are those under store, drawn and guard for the stores and runs of holders, and the dealer's calls under guard. Their values never leave, and their tests pass on own values. The test of the stored list of cm against sid passes too. So a game may drop these calls and tests, which only raises the chance of a win. The digest under source has no use, since the rest of item 2 in section 5 of E stays under a check. Tags and values Drawn in the stores of $`C^\ast`$ are not silent. They read seeds of groups that meet $`C^\ast`$.

## 3. Quantum queries

The model and the terms $`B`$, $`\varepsilon_{\rm col}`$, $`x_{\rm sr}`$, $`\varepsilon_{\rm ses}`$, $`x_{\rm ses}`$ and $`\varepsilon_{\rm rp}`$ are as in [section 7 of P](rime-earned-properties.md#7-quantum-queries), at the largest values above, with $`Q_c`$ and $`Q_a`$ counted over all rows. The count $`n`$ is widened to include the calls of chains, links and checks. Set $`x_{\rm run} = \sqrt{s2^{-512}}`$, with or without a deal. The new premise is (F).

(F) None of the strings $`\rho`$, sid and salt of a try is visible, even in part, before its hand-out. What is visible is a function of its other draws and of the answers to calls that contain these strings: verdicts, faults, samples with their tries, the places of refused values and the like.

(F) is a duty of the dealer, as (D3) is in the file on the link. We know no attack without (F).

**Theorem 1.** For both wins, Theorem Q holds for a menu, where $`Z`$ is formed from the sum that $`Q_g`$ multiplies in Theorem A8, by the four changes there, and the terms of the key are those of Table 2. For a deal take (F), let lists of sets be fixed at set-up with the menu, put $`Q_g = 1`$, and multiply the whole bound by $`1/p`$. Solvers, instances, the strong win of Theorem Q and the first sum of the second file's Corollary 1 stay. With the padded opening (Q1), under a version byte of its own, Theorems A2 and A8 keep their terms, and $`\mathsf{Adv}_{\rm ST}`$ stands for $`\mathsf{ST}^+`$, with pointwise solvers.<sup>proof, as changes to the proofs of Theorem Q and Corollary Q2; static, one description</sup>

| Line of Table Q1 | a deal | runs |
|-|-|-|
| $`\varepsilon_{\rm once}`$, $`j`$ in $`B(j, 256)`$; in $`B(j, 512)`$ | 1; 2, 2, 2 | 1, $`(1 + w')R`$; $`g`$, $`gR`$, $`gR`$ |
| $`x_{\rm run}`$ | as above | as above |
| $`\varepsilon_{\rm run}`$, $`j`$ in $`B(j, 256)`$; in $`B(j, 512)`$ | $`h`$, 1; 1 | 1; none |
| $`\varepsilon_{\rm run}`$, rest | $`x_{\rm run}^2 + N^32^{-256}`$ | $`x_{\rm run}^2 + N^32^{-255} + 2^{-200}`$ |

**Table 2.** Terms on a chained class. All other entries of Table Q1 for kind 3 stay. With no chain read $`wR`$ for $`(1 + w')R`$ and 1 for $`h`$. At $`\rho_1 = 0.6`$ read $`2^{-144}`$ for $`2^{-200}`$.

*Proof.* We follow the proof of Theorem Q step by step. Drop the silent calls before any secret is hidden.

**Runs on a chain.** Take the paragraph *Runs* up to the stop at the test (G2). Boxes between holders are now uniform strings, and each own seed is a private entry. Call a group *inner* if it lies in $`H^\ast`$. A chain stays inside its group and has one dealer, so all seeds below an inner seed are inner. Hide the seeds of inner groups by size, $`z = 1, \dots, h`$, under chain, root and link.

*Step $`z`$.* Assume that the seed which a run of the dealer $`d`$ forms for an inner group $`G`$ of size $`z`$ is a private entry at an input of its own, that honest code reads it under these three labels alone, and that each run or process which holds it lists the cm of this run at the place $`d`$. This is true for own seeds. A dealer has $`R`$ runs, so draw a list of $`R`$ strings for each such $`G`$, and give them out as these entries are first read.

Rename an input under chain whose last field holds a listed string of Up of the group that it names, and one under root whose last field holds a listed string of its group. Rename an input under link if the field of *some* inner group of size $`z`$ holds a listed string of this group, since a holder forms its links before (G4), when other fields may hold strings of the adversary. In each renamed input, also in those that earlier steps renamed, read each field as a symbol where it can be. An input under chain or root meets $`R`$ strings. One under link meets $`\binom{g-2}{z-2}R`$, and none at $`z = 1`$. Each string in use comes from a call that $`n`$ counts. So the step costs $`B(R, 256)`$ at $`z = 1`$ and $`B(\binom{g-2}{z-2}R, 256)`$ above. $`B`$ is linear in $`j`$, so the steps sum to $`B((1 + w')R, 256)`$.

The assumption passes to $`z + 1`$. Let $`G'`$ have Up($`G'`$) $`= G`$. All calls under chain on the symbol of $`G`$ name did, $`G'`$ and the one cm, so they read one private entry. If $`G'`$ is inner, this is its seed. It travels only in the box from $`d`$ to Out($`G'`$), which passes it on by its symbol, and by the stop at (G2) a run takes this box only beside the cm that pad and tag hash. If $`G'`$ sends out a party of $`C^\ast`$, the entry is a value of the game, which is sent and used as a string.

Now hide the renamed links under same, point, cover, mask, agree and pair, the renamed roots under copy and the secrets under centre, in one step. An input has one label and names its pair, window or party, and a list holds one string for each run of a member. So it meets at most $`gR`$ strings, as in P. The stops at (G4) and (G6) stay.

**Lemma 2 (links are no marks).** Up to a stop, let a run of a holder $`j`$ pass (G4) on sid. Then each other holder $`l`$ has a run on sid whose link with $`j`$ is the same renamed input. So both hold equal seeds for all common groups, and each inner seed of $`j`$ is the symbol of its dealer's run on sid.<sup>proof</sup>

*Proof.* The value same from $`l`$ is a private entry under the hidden key of the ciphertext of $`j`$. By the stop it passes only if a run of $`l`$ sent this entry, so on the same sid and the same field for the link. The dealer of the pair $`\lbrace j, l\rbrace`$ is one of the two, and it forms the seed of the pair from its own seed. So its link has a symbol in this field and is renamed, and its value is a symbol. The other end holds the same symbol, short of a hit, and a symbol names one input. Take an inner $`G`$ that holds $`j`$, with dealer $`d`$. If $`d = j`$, its run formed the seed from its own. Else $`G`$ holds $`d`$ and $`j`$, and the field of $`G`$ in their link is equal at both ends. ∎

Roots are formed after (G4), on sid and one seed. So holders read one root for each common group, a symbol if it is inner. This stands for the paragraph on roots in P. The steps on coins, openings and pair keys read the link where they read the root of a pair, and no other value of the chain. A process takes seeds and names from the store of its run, so it reads the same entries.

**Salt and samples.** After S3, P draws the salt at the numbering and writes fresh values at all cells under copy and centre that hold it. Add the cells under check. The mass stays $`2^{-512}`$, so [Reprogram lists](quantum-lift.md#53-reprogramming) costs $`x_{\rm run}`$ beside the root and under $`x_{\rm run}^2`$ below it. All inputs of roots are fixed at the numbering. So the draws Copy at distinct inputs and the samples are private entries or written values, uniform and independent, whoever dealt the seeds. This is what Lemma A3, the union in Theorem A2 and the bound on (E3) in Theorem A7 read. Each bounds the chance of an event on these values and changes no answer of an oracle. Forced runs move the one verdict of each holder to $`\tau_0`$, which is exact, and Game 12 drops it.

**A deal.** Fix the adversary $`\mathcal{A}_0`$. Hide the dealer's bytes and its key, and split the win by the first try.

- *The try fails.* Hide its $`\rho`$, sid and salt under all labels that read them, chain and check among them. By (F) none of these strings shows. The try now reads private tables alone, at entries that nothing has read, whichever did was named. So it fails with chance $`1 - p`$ given the past, and what it shows has one distribution for all did, which reads no oracle. Let $`\mathcal{A}_1`$ hold a draw from it as advice and run $`\mathcal{A}_0`$ on it. The rest is the same game for $`\mathcal{A}_1`$, so this case adds $`1 - p`$ times its chance of a win to the terms for hiding.
- *The try passes.* Let the game draw the try, count a failure as a loss and treat failed draws as E does. Seeds on a chain read did, which the adversary names after its first queries. So draw the salt when the try starts, where it is an unread private entry, and write at the salt as above. Then draws and samples are independent of did and of all roots. $`\rho`$ is drawn ahead and unread until the deal shows, so $`\mathbf{A}`$ is planted with no term. Hide the inner seeds by size under chain and root, with sid for the cm and one string for each group, at $`B(1, 256)`$ for each of $`h`$ steps. No message holds an inner seed, since the link is ideal. Roots, secrets of parts and pair keys follow as in P.

Repeat this for $`\mathcal{A}_1, \mathcal{A}_2, \dots`$, at most $`n`$ times. The chance of a win is at most $`\sum_k(1 - p)^k\mathsf{B}_1(\mathcal{A}_k)`$, where $`\mathsf{B}_1`$ is the bound at $`Q_g = 1`$. Read each advantage at the largest of its values over $`k`$.

**Sessions.** A state has one row, and a joined or complete view fixes this row by the marks, through its number.

- *S1.* Labels of tokens hash gid and fresh bytes. A multiplier, the words of a coded grid and their coins are streams under draw, so they are private entries too.
- *S2, S3, Lemma Q.* Lists of seeds go by holder and read no row. A cell under low or high holds one stream, as long as the longest row asks, and the row of the view decodes it. *Well-formed* is read at the size of this row. A set of any size has at most $`T - 1`$ places in $`C^\ast`$, so a query still reads at most $`f`$ cells. On a coded grid each index and each reply fix one pair of pads, by Lemma A5, so an entry can be set when its seed opens.
- *S4.* The aborts read tables and the game's draws, those on (E3) and on $`2^{10}`$ refused draws among them. Beside a multiplier Commit runs Keys, whose verdict follows from the request and known values after Game 4. Its reply is still a uniform string while the seeds are unopened, and Game 5 draws $`\alpha`$ with the nonce at Open. Masks are values of the random $`F`$ and reach the adversary in messages.
- *S5.* Offsets are named before Reveal and read low indices alone, so $`J`$ does not enter. Part (d) of the first file's Lemma 2 holds at each real centre, so for each $`\alpha`$, and on coded grids by Lemma A5. An attempt that is live on a complete view takes a state of a holder, so there are at most $`gQ_a`$ over all rows, and the masses sum to at most $`\omega`$.
- *S6.* Row, set and $`t`$ are fixed before the draws at the Open of $`l_\ast`$. Lemmas A1 and A6 and the supermartingale of Theorem A2 compare masses of nonces, multipliers and coins. These reach an oracle only through points that have opened, which the base reads in the same way. So the shadow carries them. A ranked score is a function of $`I`$, the values of the list and the row.
- *S7.* Game 9 and later games read no multiplier, the joint process draws one point of the grid of the row, and arming and flip read $`t`$ and the row of one attempt.

**The padded opening.** (Q1) changes the labels commit, opener, seal and list and the messages that carry op. The chain changes seeds, boxes and links, and the check the test (G5). The proof of Corollary Q2 reads run strings, sid, the one list and the openings, and Lemma A4 keeps steps 3 and 6 of its base. So both proofs apply one after the other, for classical and for quantum queries. ∎

## 4. The strong form, guards and adaptive corruption

The model, options, counts, wins and events are those of [J](rime-earned-together.md#1-model) in kind 3, with these readings. All rows of a menu take a void coin or none does, each $`\ell_{\rm v}`$ stands in the record that cd hashes, and $`\ell`$ is the largest. An Open counts at the $`K`$ of its row, and under (C23) a credit is filed under row and $`\gamma`$. A party is also corrupted once it breaks a premise that [Corollary A4 of P](rime-earned-properties.md#the-five-changes-under-falls) lists, and a dealer keeps these and, against quantum queries, (F). $`Q_a`$, $`Q_c`$ and $`Q_{\rm cp}`$ count over all rows, and $`Q_{\rm cp} = 0`$ unless some party takes (C22). One rule joins (U1) to (U3).

- (U5) Under (C23) the label of a token also hashes the row and, on a row with a multiplier, $`S`$.

Put

```math
n_{\rm rel} = g\max_{\mathsf{r}}\frac{Q_a}{D_{\mathsf{r}}t_{\mathsf{r}}} + g\max_{\mathsf{r}}\frac{Q_{\rm cp}C_{\mathsf{r}}}{D_{\mathsf{r}}t_{\mathsf{r}}}, \qquad \Lambda^{\rm cp} = \Lambda + gQ_{\rm cp}\max_{\mathsf{r}}\frac{C_{\mathsf{r}}\Gamma_{0,\mathsf{r}}}{D_{\mathsf{r}}} .
```

**Theorem 3.** Theorems 1 and 2 of J hold for a menu. Here $`B_{\mathsf{w}}`$ is the bound of Theorem A8, or of our Theorem 1 against quantum queries, with $`\Lambda^{\rm cp}`$ for $`\Lambda`$, $`\varepsilon_2`$ at the largest $`\mathsf{G}`$ and $`m`$, and the $`Y`$ of Table 1 of J, where $`n_{\rm rel}`$ stands for $`gQ`$, $`\ell`$ for $`\ell_{\rm v}`$, and $`\phi`$, $`\varepsilon_A`$, $`\varepsilon_3`$ and $`\Lambda_1`$ are those of Theorem A8.<sup>proof, as changes to the proofs in J, on (U5) and (F); one description</sup>

*Proof. The bare game.* Beside $`Q_c`$, its counts now read: on each path, if $`A_{\mathsf{r}}`$ attempts pass Open and $`P_{\mathsf{r}}`$ pass Respond at holders on row $`\mathsf{r}`$, then $`\sum_{\mathsf{r}}A_{\mathsf{r}} \le gQ_a`$ and $`D_{\mathsf{r}}P_{\mathsf{r}} \le A_{\mathsf{r}} + C_{\mathsf{r}}Q_{\mathsf{r}}`$ with $`\sum_{\mathsf{r}}Q_{\mathsf{r}} \le gQ_{\rm cp}`$.

*Lemmas 1 and 2 of J.* The first reads the count, the date and the names. A process has one count, and it takes up all rows of a key at one date. The second reads states, credits and the order of acts, and that one string $`\beta`$ has one reply. The request of Commit now names a row and, beside a multiplier, $`S`$. With no guard, under (C21) and under (C22) each $`\beta`$ comes from one step on one request. Under (C23) it holds row and set by (U5), and tokens on unlike strings are apart. So a token meets one row, one rest and one centre, and a state has one row. Beside a multiplier Commit runs Keys before its reads, so let the bare game show the verdict of Keys on an approved row and set when asked. It follows from known values after Game 4. A credit lies under one row, starts at 0 or at a cloned value of at most $`C_{\mathsf{r}}`$, gains at most $`K_{\mathsf{r}}`$ at an act of rise and pays $`D_{\mathsf{r}}`$ for a response. Under (C23) each act of rise on the history of (I2) belongs to an Open on a state with a string $`\beta`$ of its own, by (I1) and (V11), and else an act of rise is a pass. This gives the counts above. Rests and values that a process keeps for a set are functions of store, row and set, so each clone holds the values that it would form.

*The moment.* A release on row $`\mathsf{r}`$ with $`t`$ holders takes $`t`$ passes of Respond. So the sure factor in the proof of Theorem A2 is at most $`\exp R\sum_{\mathsf{r}}(P_{\mathsf{r}}\Gamma_{0,\mathsf{r}} + A_{\mathsf{r}}\lambda_{\mathsf{r}})`$, at the split $`R`$ and the rates $`\lambda_{\mathsf{r}}`$ of that theorem, which gives $`\Lambda^{\rm cp}`$, and a path has at most $`\sum_{\mathsf{r}}P_{\mathsf{r}}/t_{\mathsf{r}} \le n_{\rm rel}`$ releases.

*The answered win.* Lemmas A1 and A6 change the price of the step to Game 9 and not this game. So Game $`9^\circ`$ and the game $`\mathsf{X}^\circ`$ are defined as in P and J: a release draws $`\bar{\mathbf{z}}`$ with weight $`\varphi_{t\Sigma(I)}(\bar{\mathbf{z}} + c'\mathbf{d}_S)`$, at the $`\Sigma`$ of its row, and no step reads a multiplier. Lemma 4 of the second and of the third file compare a blank and an armed attempt one at a time, at the row and the $`t`$ of its view, where $`(\mathsf{g}/\mathsf{k})M^{-t} \le 1`$ by item 5 of the menu. The abort on old inputs, or the stop of S5, runs over all rows, so one attempt at most has the forged input among its candidates. With no coin make each attempt blank with chance $`1/(n_{\rm rel} + 1)`$. With the coin, the unread coin of the least holder that has not passed Respond on $`j^\dagger`$ is 1 with chance at least $`2^{-\ell}`$. A solver for MSIS plants $`\mathbf{A}`$ and draws seeds, chains and checks itself.

*Events.* Lemmas 3 and 4 of J read the first stop or Game 1, the guess of a tag, Lemma Q or the aborts on late preimages, and the step on old inputs. All stand in Theorem A8 and in section 3. A view hashes its row, so it has one row and one pick. Twins may lie on two rows, which $`\varepsilon_2`$ and $`\omega`$ cover at the largest $`\mathsf{G}`$ and $`m`$. In a deal the split by the first try holds for each event, since a try that fails has no key.

*The guess.* The proof of Corollary A4 of P shows that $`\mathcal{A}_U`$ serves each corruption inside $`U`$ from real values, also on a chain, under a check and beside multipliers. Its calls are classical and count in $`Q_h`$ or $`n`$. The counting in J reads tags, complete views and $`\lvert S\rvert \ge T \gt \lvert U\rvert`$. ∎

*What (U5) is for.* Under (C23) a Commit whose state never opens may share its $`\mathit{st}`$ and bytes with one whose state does. In the tick of its date, clone a process between its reads of $`\gamma`$ and of the clock, let it end, start another under the same names, and resume the clone later. With no (U5) the two Commits may name two rows and read one token. If these rows share $`V_1`$ and differ in the coarse grid, both draw one $`\mathbf{y}`$ where they keep the same try, about three times in ten. The seeds of the state that opens also open the other reply, a second rounding of $`\mathbf{A}\mathbf{y}`$ that no test reads. Take two rows for 17 of 25 with the coarse steps $`2\gamma_2/31`$ and $`2\gamma_2/32`$, the variances $`V_A = 2^{40}/10{,}109`$ and $`2^{40}/10{,}596`$, and $`D = 85`$. About $`2^{29}`$ releases on such pairs, in under $`2^{37}`$ attempts, give $`\mathbf{s}_2`$ on the scored rows beside $`T - 1`$ stores, and $`\mathbf{t}`$ then gives $`\mathbf{s}_1`$.<sup>[estimated](../code/calc/variants/earned_nearer_twin_toy.py)</sup> The same script measures the attack on a toy that plays neither clones nor pads. For unlike $`V_1`$, and for two sets beside a multiplier, we know no attack, and there the rule is what the proof needs.

[Proposition C4 of P](rime-earned-properties.md#what-stays-lost) holds on a row of size $`T`$, where a set can have one honest signer: with no value from outside the process, one clone of a state from between Commit and Reveal gives the key beside $`T - 1`$ corrupt parties, once both lines flag one attempt on unlike challenges and each holds a credit of $`D`$.

## 5. Several descriptions

Take the game, the family $`\mathfrak{L}`$, the counts and Table K1 of [section 6.1 of P](rime-earned-properties.md#61-several-descriptions-on-one-lasting-seed) in kind 3. A long-term seed serves descriptions of this version and nothing else. All lists of $`\mathfrak{L}`$ have one pair of widths and are read at one order $`a`$ and one split, and constants are the worst over their menus.

**Theorem 4.** Theorem K1 holds with Theorem A8 in place of Theorem 4 of E: $`Q_g \le R_1`$ for runs, key generation costs $`\varepsilon'_{\rm gen}`$ of [the corollary for five rounds](glaze-keygen.md#4-several-descriptions) at $`(N - 1)n_{\rm run}`$ decapsulations for the largest $`N`$ of all rows, and the bounds of protected deals add, each at $`Q_g = 1/p`$ for the least $`p`$, where the cap on these deals counts give-ups too.<sup>proof, as changes to the proofs of Theorem K1 and Lemma A4; static, classical</sup>

*Proof.* Fix $`H^\ast`$ when a fit list is named, so before its salt, as the levels by holders ask. Read *inner* and *hidden* for this set, and add the labels description and link to (B1). The proof of Lemma A4 of A needs two facts for each such list.

*A query meets at most two hidden strings.* Under chain it names did and the cm of a dealer. A cm hashes did and the place, so by (B1) and (B3) it names one run among the runs on all lists, and the query meets one input with a hidden seed. Under link and root it names sid, under copy, point, cover, mask, agree, centre and check the salt, and under pair kid. Each of these fixes did by (B1).

*No run on another list holds a hidden seed.* An own seed is a draw under the string of its run, which hashes did. Each other hidden seed is an output under chain on a hidden seed, and it travels in one box, whose pad and tag hash did and both places. On another list the test (G2) reads another did, so its output is fresh, and (B6) (b) covers the tests of all runs.

So the events of Lemma A4 cost what the corollary charges. Sessions read no long-term secret. A process under another kid reads its own store, and its gid differs off a collision, so its tokens, views, tags, masks and credits are apart. A value of a deal is an output under its key, which hashes did and fresh bytes, or an output under chain on such values, with did and sid. So it is drawn after the list and $`C^\ast`$ are fixed. False deals, notes and approvals read did and kid alone, as in P. ∎

## 6. Figures

- *Terms in queries.* At $`\mathsf{Q} = 2^{128}`$, $`n = 2^{104}`$, $`Q_c = 2^{68}`$ and one run they sum to $`\mathsf{DQ}2^{-256}`$ times 420 on sixes and 536 on nines, against 160 with no chain, and to 32 to 54 for a deal. At $`\mathsf{D} = 2^{64}`$ this is $`2^{-54.9}`$ at most, and void from $`2^{182.9}`$ queries.<sup>[computed](../code/calc/variants/earned_menu_terms.py)</sup>
- *The coin.* A coin of 12 bits voids at most 0.61% of the attempts that are asked for.<sup>[computed](../code/calc/variants/earned_menu_terms.py)</sup>

## 7. Limits

- Under (K3) a long-term seed is not deleted until each of its descriptions has its key, and paired with a recording it opens the boxes of all runs of its party. [On a chain this weighs more](rime-earned-nearer.md#larger-groups-on-chained-seeds): combined with $`T - 1`$ stores it can yield the key at once.
- Theorem 4 is static and classical, and Theorems 1 and 3 are confined to one description. Theorems 1 and 3 extend to deals against quantum queries only when the lists of sets are fixed with the menu. Bound sessions are not moved to menus.
- The premises on samplers, programs and fit challenges are those of Theorem A8. [Corollary F3](rime-earned-premises.md#the-share-of-fit-challenges) does away with the third of these on rows that fulfil (F0). This file shares the limits of A, of section 7 of P and of J.
- A solver carries out the checks of the parties it plays. Their calls are counted in $`n`$ or $`Q_h`$, and each party makes under $`2^{40}`$ of them in each run.<sup>[computed](../code/calc/variants/earned_menu_terms.py)</sup> Against quantum queries, the solvers for a deal get what is visible of failed tries as advice, and that advice is computed without access to any instance.
- Neither [the specification of the base](../specs/rime-earned.md) nor its crate takes the forms here, and Lean checks none of these theorems.
