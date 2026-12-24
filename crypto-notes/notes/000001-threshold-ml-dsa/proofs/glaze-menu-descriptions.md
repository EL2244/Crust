# Glaze on small groups: several descriptions and the pick loops

*Two steps for [the joined form](glaze-joined.md) and [its key on small groups](glaze-groups.md): letting many descriptions share one seed, and doing without any premise on the share of admissible challenges. Start with these two files and [the five rounds](glaze-keygen.md#2-the-model-and-the-lemma).*

The theorems on small groups bound a forgery for one description of a group. Yet a party holds on to one long-term seed and may be a member of many groups at the same time. For that setting this file settles two points:

- Any number of descriptions may share one long-term seed. The bound is unchanged in form and picks up a term $`R_\kappa\mathsf{B}_\kappa`$ for each kind of description (Lemma 1, Theorem 2).
- No premise on the share of admissible challenges enters the reductions. The pick loops get a joint cap instead of separate ones. With $`Q_a`$ attempts, all loops taken together run more than $`1.26 \cdot 2^{10}Q_a + 2^{47}`$ rounds with chance smaller than $`2^{-222}`$ (Lemma 4, Corollary 5).

The model is unchanged from the five rounds. Corruption is static, queries are classical, and keys are made by key generation with no dealer. Nothing new is assumed. The proof is a reduction to hedged ML-DSA-87 and ML-KEM-1024 (the two keys behind a party's long-term seed) and to the $`\mathsf{B}`$ terms of Corollary H1 on small groups. Written for the joined form on small groups, it also reaches other cases:

- Corollary 3 brings the first result to the key on small groups with shares modulo $`q`$.
- Corollary 5 derives the second result for Corollary H1 and Theorem 2, then takes it on to Theorem A of the joined form with Corollaries A1 to A3 and to Theorem H, also on dealt keys.
- The files cited after Corollaries 3 and 5 take both results over to [Glaze on a lasting engine key](glaze-lasting-bound.md), whose engine sticks to one key and so needs no pools for a fixed set.

The *host* of a party is the machine that runs it, with all parties and processes that use its store. Said of a key, *lasting* means long-term.

## 1. Setting and results

J is the file on the joined form, with its Lemmas A and Theorem A. G is [the key on small groups](glaze-group-keys.md), whose Lemmas 3 and 4 we call G3 and G4, and H is the join of both. Lemma G′ is that of the five rounds, Lemma N3 and Theorem N are those of [the centred row](glaze-centred.md#2-lemmas), and Lemmas F and 10 are [Glaze's](glaze.md). PK is [the file on Pingo's keys](pingo-keys.md#4-proof-views-seeds-and-order), with the events (B1) to (B6) and its Lemma 1 on views. A *row* is a parameter set, and a *long-term seed* is the seed of 64 bytes behind the identity key and the ML-KEM key of a party. Put $`m = N - T + 1`$. Corruption is static and queries are classical. No assumption is added.

[Corollary H1](glaze-groups.md#4-the-theorem) has the form $`\Pr[\text{win}] \le \varepsilon'_{\rm gen} + \varepsilon_{\rm once} + \mathsf{Chan} + R\,\mathsf{B}`$, where $`R`$ counts the numbered names of one description and $`\mathsf{B}`$ collects all that stands under this factor. Lemma 1 and Theorem 2 give the same form for many descriptions, with a seed for each or one seed for all, and with one term $`R_\kappa\mathsf{B}_\kappa`$ for each kind of description. Lemma 4 and Corollary 5 cap all pick loops of a reduction together.

## 2. Keys beside other descriptions

**The game.** The adversary corrupts machines before the game, and it may add honest or corrupt ones later. At its request an honest machine draws a long-term seed and shows both keys. The adversary names descriptions, which we call *lists*, with any keys on their lines, and hands them to honest machines. These act by [Table A on hosts](glaze-keygen.md#the-host), except that a seed may serve any number of lists. A line is *honest* if both its keys come from one seed of an honest machine, and else *foreign*. A list is *fit* if at most $`T - 1`$ of its lines are foreign. A rule that is read when a list is named fixes the family $`\mathfrak{L}`$ of protected lists, all of them fit. On each list the adversary plays the game of the five rounds. It wins with a signature that the stock verifier accepts under the public key of a record that passes (G8) under a list of $`\mathfrak{L}`$, on a message that no honest place of this list approved for this record. The string of a trial counts as approved.

The rounds of a list of $`\mathfrak{L}`$ are those of [section 2 of G](glaze-group-keys.md#2-the-key), with or without the changes of Corollary H1, which give version 3 of key generation. The *kind* $`\kappa`$ of such a list is its version and its format with the widths. Lists of one kind may name different classes and rows. Each use of a long-term seed or of its two keys meets this premise.

- **(L)** Only enrolment and runs of key generation read the seed and its secret keys. The seed is read under the labels enrol-identity, enrol-kem and run, where it stands beside did, the place, a count and fresh bytes, and by the tests that it is not zero and differs from the bytes of a run. The identity key signs only kid and the place, in the context of step 13, for a record that a run at this place has formed, that begins with did and whose $`\rho`$ is the output of the run's own call under toss. A secret that the ML-KEM key returns enters only pad, tag and same, beside did or sid, both places and the ciphertext. Under each label of (B6) an honest input holds the did, sid, salt, kid or value run of its own run, at a place that the label fixes.

The steps of versions 1 to 3 of [the specification of key generation](../specs/glaze-keygen.md#4-the-rounds) and of section 2 of G meet (L). A host may also hold keys that none of its runs made, such as dealt ones, under the rows on $`g`$ of Table A. By (L), as in Table B of G, no key of such a seed signs or opens in a deal.

**Counts.** $`n_{\rm id}`$ caps the seeds of honest machines, $`n_{\rm run}`$ their runs of key generation on all lists, $`N^\ast`$ the size of a list that an honest machine takes, and $`R_1`$ the sum, over the lists of $`\mathfrak{L}`$, of the most runs that one honest place starts there. *Number* a name sid on a list of $`\mathfrak{L}`$ when each honest place has a run on it and the last of these runs is about to send its coin, after (G2). Names are numbered within their kind, and $`R_\kappa \le R_1`$ caps the numbers of kind $`\kappa`$. Put

```math
\begin{aligned}
\varepsilon^\ast_{\rm gen} = {} & n_{\rm id}\mathsf{Adv}_{\rm EUF} + n_{\rm id}(N - 1)R_1(\mathsf{Adv}_{\rm CCA} + 2^{-174}) + Q_h2^{-255} + Q_h^22^{-511} + n_{\rm id}N^2R_1^22^{-256} \\
& + (n_{\rm id} + n_{\rm run})Q_h2^{-512} + (n_{\rm id} + n_{\rm run})^22^{-512},
\end{aligned}
```

for hedged ML-DSA-87 at $`n_{\rm run}`$ signatures and ML-KEM-1024 at $`(N^\ast - 1)n_{\rm run}`$ decapsulations, with the largest $`N`$ in $`\mathfrak{L}`$.

**Lemma 1 (the key of a run among many lists).** When a list of $`\mathfrak{L}`$ is named, let a fixed rule pick $`m`$ of its honest places as $`H^\ast`$, and call the other places $`U^\ast`$. At the cost $`\varepsilon^\ast_{\rm gen}`$, Game 1 may begin with steps 0 and 1 below. Its chance of a win is then at most the sum, over $`\kappa`$ and $`r \le R_\kappa`$, of $`Q_h2^{-255} + N^22^{-512}`$ and the chance in a game $`(\kappa, r)`$. This game counts wins under the $`r`$-th name of kind $`\kappa`$ only. For this name, its list, $`H^\ast`$ and $`U^\ast`$ it has parts (a) to (e) and (g) of Lemma G4, in version 3 as Corollary H1 carries them, where the last claim of (a) reads: no honest machine, on any list, holds this $`\rho`$ under the record of a run on another name, and if the name has a certificate, all honest runs on it hold the certified record. It runs all other names and lists on values that are independent of its hidden draws and of the pair keys inside $`H^\ast`$.<sup>proof</sup>

*Proof.* We follow the proof of [Lemma G′](glaze-keygen.md#2-the-model-and-the-lemma) with the changes of Lemma G4 and Corollary H1. Honest places of $`U^\ast`$ and all runs on other lists keep their code, the game runs them, and their calls count in $`Q_h`$.

*Step 0* reads $`n_{\rm id}`$ seeds and $`n_{\rm run}`$ values run. By (L) two runs on one seed differ in did, place or count. This gives the second line.

*Step 1.* An encapsulation is *inner* if a run at a place of $`H^\ast`$ makes it toward another place of $`H^\ast`$ of the same list. Seeds, roots and the keys of (f) are *hidden* as in the single proofs, each for the $`H^\ast`$ of its list. Add the label description to (B1). Then did fixes the list, and sid, salt and kid fix did. Read (B2) at each place of $`U^\ast`$, honest or not, (B5) for all $`n_{\rm id}`$ keys, (B6) (a) for each did, at the slots of the key on the receiver's line of the list that the query names, (B6) (b) for each test of an honest run under an inner secret or a hidden root, and the coins of (B3) and (B6) (e) at all honest places of lists of $`\mathfrak{L}`$.

For (B5) guess the seed, and sign through the oracle in each run on it. A list shows a key once, so a key receives at most $`(N - 1)R_1`$ inner ciphertexts. Draw these *slots* for each key at the start, let all runs look them up, and replace their secrets slot by slot. The reduction makes all other ciphertexts itself and sends them to its oracle, and by (L) it needs the returned secret only as an input of hashes. Two slots of one key agree with the chance in the last term of the first line.

A run on another list may be handed an inner ciphertext. Its test under tag holds another did, so off (a) it compares a fresh output, and (b) covers a pass. Hence no such run opens the box, and none holds a hidden seed or a value below one. A query under a label of (B6) names one list by (L) and (B1). Under pad, tag and same it meets one secret, by the key and the ciphertext. Under the other labels it meets just the hidden inputs that it meets in the single proof: under commit one string, and under root, copy, point, cover, mask, agree, pair and the digest of all seeds those that Lemma G4 and Corollary H1 count. It meets at most $`2^{20}`$ or $`N`$ coins, by (G1), and under centre $`n_{\rm run}`$ keys, all of 64 bytes. So a query still costs $`2 \cdot 2^{-256}`$ at most. A run accepts $`2(T - 1)`$ digests at places of $`U^\ast`$ after more than $`2N - 1`$ calls, so (B2) keeps its price.

*Views.* Parts (i) to (iii) of Lemma 1 of PK hold for $`H^\ast`$, but for the claim on the number in (ii), and (i) holds for each honest place. Part (iv) holds for each honest place: by (B5) a run on its seed signed kid and this place, and by (L) and (B1) it ran on this list, at this place, with this record. So it passed (G2) and (G3) on the sid of the record and sent its coin there.

*Step 2.* So the name of a certified record has a number. Split the win by kind and number. Until the numbering one listed cm has an unsent coin, since its run sends the coin on this sid and on no other. So by (B1) and (B6) (e) no run has passed (G3) on this name, and the input under toss is new. Each run $`\Pi_l`$ of $`H^\ast`$ has passed (G2). Keep the free aborts of this step, at unequal seeds inside $`H^\ast`$ and, by (B2), at a place of $`U^\ast`$ whose coin is missing from the log or malformed. The log holds honest calls too. Now fix $`\rho`$ and the salt, with both aborts on $`\rho`$. The second reads the calls under toss of all runs, so by (L) no honest machine stores this $`\rho`$ from a run on another name. A run on this name at an honest place of $`U^\ast`$ may be led to another record. Then (i) and (iv) leave the name with no certificate, and no Load passes. List, class and rows precede the numbering, so $`\mathbf{A}`$ is independent of them.

*Steps 3 to 6* read the runs $`\Pi_l`$, their replies and the log, and they stand as in Lemma G4 and Corollary H1. Each hidden string of the counted name is an output at an input with its did, sid, salt or kid and a hidden value, which only the $`\Pi_l`$ and processes on their stores call. This gives the last claim. $`\square`$

## 3. The theorem on several descriptions

**Theorem 2.** Let each list of $`\mathfrak{L}`$ have version 3 and the plain form. On the premises of Corollary H1, but for the one description,

```math
\Pr[\text{win}] \le \varepsilon^\ast_{\rm gen} + \varepsilon_{\rm once} + \mathsf{Chan} + \sum_\kappa R_\kappa\mathsf{B}_\kappa .
```

Here $`\mathsf{B}_\kappa`$ is the $`\mathsf{B}`$ of Corollary H1, with each constant at the worst row that lists of kind $`\kappa`$ name. $`Q_h`$ counts all calls. $`\mathsf{Chan}`$ reads $`Q_{\rm run} \le 2^{64}`$ over all records of $`\mathfrak{L}`$, and in $`\mathsf{B}_\kappa`$ the counts $`Q_{\rm run}`$, $`Q_a`$ and $`Q_s`$ are caps under one key. Instances and rungs stay.<sup>proof, at the mark and premises of Corollary H1</sup>

*Proof.* *Game 1* follows steps 0 and 1. It reads *honest* for processes at places of $`H^\ast`$ under records of lists of $`\mathfrak{L}`$, and it reads no bound of a list. Lemma F prices nonces, coins, commitments and the first call of each pool by $`\mathsf{Chan}`$. Collisions and late preimages of 64 bytes count calls alone, at $`\varepsilon_{\rm once}`$. The other stops of Game 1 are paid inside $`\mathsf{B}`$. The bytes of a call, a seed or salt of a block and the values of a closed leaf stand beside sid, which holds a fresh nonce, so a query names one process. Collisions and late preimages of 48 bytes, and held strings of 48 or 64 bytes, count calls alone, by the proof of Lemma A3. So these stops cost their parts of $`\varepsilon_1`$ and $`\varepsilon_{\rm P}`$ once. Each key that a process holds has a numbered name, so its kind has $`R_\kappa \ge 1`$ and pays, and a stop that is counted for each run or attempt sums to $`R_\kappa`$ times the count under one key.

*The split* is that of Lemma 1, whose cost for a number lies under $`\varepsilon_{\rm run}`$. Fix a game $`(\kappa, r)`$. The proofs of Theorem H and Corollary H1 read key generation through the parts that Lemma 1 gives. From Game 2 on, each hop changes only processes at places of $`H^\ast`$ that hold the counted record, so each term in $`Q_{\rm run}`$ counts their runs. All else is a caller of the oracles that the game runs on its code, as these proofs already run other names. Such a process reads its own store, fresh bytes, the oracles and the state of Table 1. It holds no pair key inside $`H^\ast`$, so its runs are not served, and each tag, pad, stream and link of the counted key reads such a key, the own key of the record or draws of its own runs. Public constants serve all keys, such as those of the engine. A reduction writes its challenge there before the first query, and other processes read a uniform value.

*One bound for a kind.* Class and rows are a part of the past when the name is numbered. Each statistical step holds given this past, at the constants of these rows. The events of Game 4 read the format alone. The step of Hölder in Lemma 10 bounds ratios path by path, so one order $`\alpha'`$ and the worst factor serve. Lists of one kind share shape, widths and the instances of the engine. So one solver serves each hop: it reads the class from the list at the numbering, and it draws the offsets $`\mathbf{y}`$ of Lemma G3 there. A win at the true corrupt set is a win at $`U^\ast`$. $`\square`$

| State that a host keeps over lists | Who reads it | Why the counted key is not touched |
|-|-|-|
| long-term seed | key generation only | Lemma 1; Load, Keys and all later steps read the store |
| key of the tag | the calls that tag a string of a run or a deal, and their tests | a tag stays on the disk, and the test passes on an unchanged string, so the games leave both out |
| descriptions, keys of channels, certificates; entries of deals | the rows of Table A that take, name or load a key | public values, or values that the adversary may hold, as in Theorem 9.2 |
| counts of runs and of starts; the name of the last pool; locks | tests at a start and at the taking of a pool; run and the hedge, as a further input | they follow from requests, approvals and verdicts that show, so a refusal acts as a dropped request |
| records of $`g`$, notes, approvals, marks of a drop | step 13, Load, Reveal | by Lemma 1 each run that gives this $`g`$ holds the certified record; for other keys the rows on $`g`$ give [the proof of Theorem 9.2](second-committees.md#glaze); a note reads did in the own string |
| kept passes of Rate | Install | a pass names bd, record and build; Lemmas N3 and A9 hold for each file and each pd |
| marks of a stop | Load, Keys | they name kid and party; by part (g) Keys passes on the counted record |
| wipes, giving up, erasure of a seed | none | they end runs or drop strings on public events |

**Table 1.** Shared state.

The proof therefore calls for (L), not for a seed limited to one description. Giving each description a separate seed helps erasure. A seed that is kept on for a further list opens, with the help of recordings, all the runs it served before.

**Corollary 3 (shares modulo $`q`$).** [Theorem 5 (a) of G](glaze-group-keys.md#4-the-theorem) holds in the same way for families whose lists have its version, with $`\varepsilon^\ast_{\rm gen}`$, one term for each kind, each constant at the worst row and level of the kind, and the terms for the hedge as in [the corollary on five rounds](glaze-keygen.md#4-several-descriptions).<sup>proof, at the mark of that theorem</sup>

*Proof.* Its pools read the store of a record and fresh bytes, so the proof above stands, with Theorem 5 (a) for Theorem H and Corollary H1 and with [Lemma N2](glaze-centred.md#2-lemmas) for Lemma A9. Its Game 1 costs $`\varepsilon_{\rm once}`$ and $`\mathsf{Chan}`$ alone, which keeps pool ids apart over all records. In part (b) of Glaze's Corollary 4, Games 0 and 1 follow the split. $`\square`$

In [the file on second committees](glaze-lasting-second.md#2-keys-among-many-lists), Lemma 1 reaches version 2 and the tossed form, and the bound reaches a lasting engine key.

For the concrete level, only the terms of key generation grow at fixed $`R_\kappa`$. Numbered names do cost bits. Thirty-two lists of one kind, with one numbered name on each, multiply $`\mathsf{B}_\kappa`$ by 32. This costs five bits on the core and on the errors of the proofs for each hash call, which then lead the bound in gates. [Table 1 on second committees](glaze-lasting-second.md#1-game-and-theorem) gives the margins on a lasting engine key. For 32 lists of 25 new seeds and $`2^{20}`$ starts at each place, the hybrid on ML-KEM-1024 has $`2^{39.2}`$ slots. This leaves 19 of [its 58.6 bits of reserve](../security/margins.md#reserves) in gates, and failed decapsulations cost $`2^{-134.8}`$.<sup>[computed](../code/calc/variants/glaze_lasting_second.py), on an estimated price</sup>

## 4. The pick loops

In the second half of [Game 8 of J](glaze-joined.md#6-the-tilted-draw) the game draws the pick $`\tilde{c}`$ of each attempt when its list completes, with the distribution $`\pi = \pi_F`$ of Lemma A9. For each attempt of a complete block whose pick is not void it then runs a loop whose rounds put $`\tilde{c}`$ at one of $`2^{10}`$ inputs and stop if the image lies in $`\mathcal{G}`$ and the rule picks this input. Lemma A12 (d) caps each loop, from a lower bound on $`\pi`$ that takes the share of admissible values to be at most 0.208, or at three more bits with no share. A rare pick needs a long loop, but it is rare. So we cap the sum of all loops in place of each, which needs no share and far less work. Let $`\kappa_c`$ be the bits of $`\tilde{c}`$, and $`\mathcal{G}`$ the set of images of a nonce. An attempt is *listed* once its list completes, so the $`Q_a`$ of Theorem A bounds the listed attempts. Put

```math
n_{\rm L} = 1.26 \cdot 2^{10}Q_a + 2^{47} .
```

**Lemma 4 (one budget).** Take a good $`\mathbf{A}`$, any table of SampleInBall and any file. For a pick $`x`$ with $`\pi(x) \gt 0`$ that starts a loop put $`s(x) = 0.9997\,\pi(x)2^{\kappa_c - 10}`$. (a) Each round of its loop stops with chance $`s(x)`$ or more, given the past. (b) $`s(x) \ge 2^{-19}`$. (c) The sum of $`\pi(x)/s(x)`$ over these picks is at most $`a = 2^{10}/0.9997`$. (d) All loops together pass $`n_{\rm L}`$ rounds with chance under $`2^{-222}`$.<sup>proof; constants [computed](../code/calc/variants/glaze_lasting_bound.py)</sup>

*Proof.* (a) Row, file and key are fixed when the list completes, by Lemma N3, and $`\pi`$ reads nothing else but the table. A round has new coins. Its last image takes each value in $`\mathcal{G}`$ with at least $`(1 - 1/q)^{256k}/e_{\rm s} \gt 0.9997`$ times the uniform mass on $`\mathcal{G}`$, by [Rime's Lemma 3 (a)](rime.md#62-game-4-brings-smoothing), with [its constants on ML-DSA-87](rime-variants.md#2-the-ml-dsa-87-parameter-set). *Good* is defined there, and $`e_{\rm s} = (1 + 2^{-110})/(1 - 2^{-110})`$. A shift by the cheaters keeps the sum uniform. For a uniform sum add up over the drawn input $`j`$, which has chance $`2^{-10}`$: the chance that the pick is input $`j`$ given its value $`\tilde{c}`$ is $`2^{\kappa_c}`$ times the chance of both events, and these add up to $`\pi(x)`$.

(b) The eight low bits of the first cell vanish with chance $`2^{-8}`$ or more, and the value at the first point is $`\tilde{c}`$ with chance $`2^{-\kappa_c}`$. Then the rule stops at this admissible point, so $`2^{\kappa_c}\pi \ge 2^{-8}`$. (c) Each term is $`2^{10 - \kappa_c}/0.9997`$, and there are $`2^{\kappa_c}`$ picks at most.

(d) Put $`u = 2^{-37}/5`$, so that $`s(x) \ge 5u`$ by (b), and $`\gamma(s) = s(1 + u)/(1 - (1 - s)(1 + u))`$, the mean of $`(1 + u)^t`$ for a geometric count $`t`$ with the chance $`s`$ to stop. It does not grow with $`s`$, and $`1 \le \gamma(s) \le 1 + u/(s - u) \le 1 + 1.25u/s`$ for $`s \ge 5u`$. Let loops run to their end. Keep a product with one factor for each listed attempt $`k`$: $`\gamma(s(x_k))e^{-1.25ua}`$ from the draw of its pick on, with 1 for $`\gamma`$ at a void pick, and $`(1 + u)^{t_k}`$ in place of $`\gamma`$ once its loop has run $`t_k`$ rounds to the end. By (c) a draw does not raise the mean of the product. By (a) a loop does not, whichever blocks the adversary completes after what it has seen, and an attempt has one loop at most. So the final product has a mean of at most 1. Each path lists $`Q_a`$ attempts at most. Markov's inequality gives $`\sum_kt_k\ln(1 + u) \lt 1.25uaQ_a + 154`$ but for $`e^{-154}`$, and then $`\sum_kt_k \lt n_{\rm L}`$, since $`1.25ua/\ln(1 + u) \lt 1.26 \cdot 2^{10}`$ and $`154/\ln(1 + u) \lt 2^{46.6}`$. $`\square`$

**Corollary 5.** Theorem A with Corollaries A1 to A3 and [D2 (a)](glaze-narrower-key.md#2-the-levelled-map), Theorem H, Corollary H1 and Theorem 2 here hold with no premise on the share. Read $`2^{-221}`$ for $`Q_a2^{-221}`$ in $`\varepsilon_{\rm post}`$. Each reduction runs $`n_{\rm L} + Q_a`$ rounds of the pick at most, and the solver for ST makes at most $`Q_h + 2^{11}(n_{\rm L} + Q_a)`$ queries.<sup>proof, at their other marks</sup>

*Proof.* Part (c) of Lemma A12 compares the two halves for loops that run to their end and reads no share. In part (d) stop the game when the loops pass $`n_{\rm L}`$ rounds. The stop reads a counter, so each reduction makes it. A pick is drawn by one forward trial, which costs a round and, if it is void, is kept whole, so inadmissible values are never searched for. Like a kept round it enters the table of the hash when its block completes, under an approved message, so the end of the proof stands. A round reads $`2^{10}`$ values, each at two calls of the solver. No other step reads the share: the key check and Lemmas A2 (c) and A11 hold for each admissible challenge, Lemma A8 (e) reads the upper bound $`2^{10 - \kappa_c}`$ on $`\pi`$, and the test of a file serves progress. $`\square`$

Neither Glaze's theorem nor Theorem N involves the share, by [Lemma 4 on calls](glaze-calls.md#3-the-pick-loop). [Lemma 2 on the bound for a lasting engine key](glaze-lasting-bound.md#4-the-pick-loops) takes Lemma 4 on to Theorems S, B, Q1 and Q6.

## 5. Limits

- Corruption is static. From the start, a machine is corrupt in all lists or in none. Once a long-term seed is read, all recorded runs on all its lists are open. For Theorem 2, adaptive corruption costs [a guess](glaze-lasting-second.md#4-proof-of-theorem-1) (Corollaries 4 and 5 there). For Corollary 3 the adaptive case has not been settled.
- The caps $`R_\kappa`$ enter as premises. No step tallies names across lists, and a lone coordinator can spend one by gathering all the coins of a run and dropping the run. When a host erases a shared seed for one list, runs end on all the lists that share it, which costs progress only.
- Any host of Table A that also takes dealt keys is subject to the rows on $`g`$. In their absence, an approval for a false deal under the same public key gets spent on the key, as after [Theorem 9.2](second-committees.md#glaze).
- A shared seed is for runs of the versions listed in section 2, and not for a deal, a renewal or any other version. A renewal does not change $`\rho`$ and so breaks (L). Lemma 1 deals with the named changes of the rounds and no others.

## Credit

Lemma 1 is proved along the lines of [Lemma G′ on the five rounds](glaze-keygen.md#2-the-model-and-the-lemma). It borrows the views of Lemma 1 in [the file on Pingo's keys](pingo-keys.md#4-proof-views-seeds-and-order), along with the events (B1) to (B6) defined there. Section 4 swaps the loop caps of [Lemma A12 (d)](glaze-joined.md#6-the-tilted-draw) for one budget shared by all loops.
