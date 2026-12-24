# Graupel beside committees that the adversary holds, with a standard PRF

[Theorem 6 on such committees](second-committees-moulin-graupel.md#8-graupel-under-static-corruption-with-a-standard-prf) (T6) establishes that Graupel's static bounds hold when, alongside the protected key, the adversary runs further committees of its own, with KMAC modelled as a standard PRF. Here that result is extended to quantum queries, strong forgery, late-named committees and the count at the release, for every value of the ciphertext cap. The extension also applies to a dealt key that moves, including under the dealer as specified. The proofs draw on T6 and on [the quantum proof](graupel-quantum.md) (Q).

We work in the setting of T6 and use its model, terminology, games and facts (P1) to (P3). Corruption is static and queries may be classical or quantum. The key is produced either by dealerless key generation (Theorem 1) or by a dealer (Theorem 2). Each theorem reduces to the single-committee bounds already proved, with the cost of the channels, $`\mathsf{Chan}_0`$, taken in. In the dealerless case, the small part $`\varepsilon_{\rm ch}`$ of that cost takes the place of the term $`2^{-146}`$ in those bounds. For a dealt key all of $`\mathsf{Chan}_0`$ is added to those bounds. Under the dealer as specified it appears inside the same factors as those bounds do. The exact forms are given in section 2. By the single-committee bounds we mean those of the proofs of key generation, late naming, quantum queries, the strong form and the release, together with those of the signing proof and the dealer's proof for a dealt key.

The extension adds neither a step nor a rule to the protocol. Runs for other committees interact with the protected key at just two points, under channel keys and at the oracles. Because the step that makes channels ideal reads no query, it holds for every run simultaneously. With channels ideal, these runs become classical code holding no secret of the key, and they are absorbed into the adversary. This raises the number of classical calls and the number of ciphertexts, while every formula stays the same.

We write SK for [the proof for key generation](graupel-keygen.md), SG for [the signing proof](graupel.md), UM for [the proof for unaided Moulin](moulin-unaided.md), ST for [the strong form](graupel-strong.md), LN for [late naming](late-key-generation.md), RL for [the count at the release](graupel-release.md), DL for [the dealer as specified](graupel-dealer.md), and *the lift* for [the file of rules](quantum-lift.md).

*Words.* The *host* is the machine or program that runs a party and keeps its records, as in T6.

## 1. Model and counts

Take the model of T6, with its tags, duties and counts, and these readings.

- *Queries* are classical as in SK, or those of [section 1 of Q](graupel-quantum.md#1-model-and-notation): $`Q`$ queries in $`D`$ layers, and $`n`$ classical calls. The number $`n`$, like $`Q_h`$, covers all runs and batches of honest hosts, on handed records too. Against quantum queries each advantage is that of a quantum reduction, which calls its PRF, decapsulation or sample oracle classically.
- *Keys.* Each cap on slots is at least 1 and is set before its key is shown. Once an honest run has started on a list, or the true dealer is told it, no later draw shows a key of this list. This is [the last rule of LN](late-key-generation.md#1-the-game), read from the start of a run, where each proof first uses it. So the honest lines of a list are fixed from then on. Section 6 prices a breach.
- *Naming ahead* is the act of T6. Against quantum queries it comes before the first query.
- *Late naming* drops this act and covers each key generation on a fit list. A *leading run* is a run of key generation at the least honest index $`i_0`$ of a fit list. $`Q_{\rm kg}`$ caps these runs, and $`\bar{T} \le 128`$ caps the thresholds of their lists. Other lists have no bound.
- $`Q_{\rm ct}`$ may take any value, so the limit $`2^{38}`$ of SK goes. Let $`n_{\rm ek} \le Q_{\rm ct}`$ cap the keys that honest hosts draw, and $`n_{\rm ct} \le \min(Q_{\rm ct}, 255Q_{\rm run})`$ the slots that are made.

The adversary loses if it passes a cap or breaks the rule on keys. Put

```math
\mathsf{Chan}_0 = \mathsf{CR} + Q_{\rm ct}(\mathsf{KEM} + 2^{-174.8}) + 5\mathsf{PRF} + \varepsilon_{\rm ch}, \qquad
\varepsilon_{\rm ch} = 255Q_{\rm run}n_{\rm ct}2^{-256} + (n_{\rm ct}^2 + n_{\rm ek}^2)2^{-257} + 2^{-182} .
```

At $`Q_{\rm run} \le 2^{64}`$ the term $`\varepsilon_{\rm ch}`$ is under $`2^{-146}`$ for $`Q_{\rm ct} \le 2^{38}`$, and under $`2^{-111}`$ for each $`Q_{\rm ct}`$ while $`n_{\rm ek} \le 2^{72}`$. In this range the term $`Q_{\rm ct}2^{-174.8}`$ for failures to decapsulate is always the larger. It reaches $`2^{-128.8}`$, the bound of SK for one key generation with all advantages at zero, at $`Q_{\rm ct} = 2^{46}`$, and it is $`2^{-102.8}`$ at $`Q_{\rm ct} = 2^{72}`$.<sup>[computed](../code/calc/terms/graupel_long.py)</sup>

## 2. The theorems

**Theorem 1 (no dealer).** Take the correct-evaluation assumption as in SK. Each bound of Table 1 holds in $`\mathsf{G}^{\mathrm{sc}}`$ with agreement at $`T`$, with up to $`Q_{\rm rs}`$ moves and with $`\varepsilon_{\rm ch}`$ for the term $`2^{-146}`$. *Answered*, *released* and *picked* read attempts on holdings of $`\mathcal{H}_\iota`$, and the claims of row 2 read as in part 2 of T6. So against quantum queries, with naming ahead and the terms of Theorem 2 of Q,

```math
\Pr[\text{win}] \le \mathsf{Chan}_0 + \big(\sqrt{Q_{\rm kg}U + e_1} + x_1\big)^2 .
```

Outside the bounds of rows 1 and 2, while the committees of the key are fit, a valid key file names a holding of $`\mathcal{H}_\iota`$ at which each honest party has stored.<sup>[proof](#4-no-dealer)</sup>

| | Event | Naming | Classical queries | Quantum queries |
|-|-|-|-|-|
| 1 | forgery on a message that is not answered; strong forgery in [form (i)](graupel-strong.md#6-with-no-dealer) | ahead | 1 and 3(a) of SK; 2(i) of ST | [2 of Q](graupel-quantum.md#2-the-theorems) |
| | | late | [1(a) of LN](late-key-generation.md#2-the-theorems) | 1(c) of LN |
| 2 | a false mark or share | ahead | 2 of SK | [3 of Q](graupel-quantum.md#7-resharing-and-true-shares) |
| | | late | 1(b) of LN | 1(c) of LN |
| 3 | the events of row 1 [at the release](graupel-release.md#1-the-notion) | ahead | row 1 plus $`2^{-344} + 2^{12}\mathsf{MLWE}_6`$ | the same |
| | | late | row 1 plus $`2^{-344}`$ | the same |

**Table 1.** The theorems whose bounds carry over. Plain forgery and row 2, for classical queries, naming ahead and $`Q_{\rm ct} \le 2^{38}`$, are parts 1 and 2 of T6, read with the rule on keys.

**Theorem 2 (a dealt key).** In the setting of part 3 of T6, forgery has chance at most $`\mathsf{Chan}_0 + B`$. Here $`B`$ is the bound for this dealer, with no $`\mathsf{Adv}_{\rm prf}`$, of Theorem 1 of SG for classical queries and of Theorem 1 of Q for quantum ones. This holds for both notions and both endings, and strong forgery adds $`\mathsf{Adv}_{\rm msis}`$ to the bound for released attempts. Let $`B'`$ be the same bound for direct draws, in the reading of [section 2 of DL](graupel-dealer.md#2-the-theorems), with $`\mathsf{Adv}_{\rm msis}`$ inside it for strong forgery. Under the premises and with the terms there, the reference dealer gives at most $`\Sigma + 2^{-160} + \exp(2^{-37})(\mathsf{Chan}_0 + B')`$, and a near dealer $`\varepsilon + F(1 + 2^{-122})(\mathsf{Chan}_0 + B' + 2^{-370})`$.<sup>[proof](#5-a-dealt-key)</sup>

Both theorems bear [one key at several places](second-committees-moulin-graupel.md#7-one-key-at-several-places), as T6 does.

The extension affects nothing but the counts. The last column of Table 2 of Q, at $`n = 2^{90}`$ and $`Q_{\rm ct} = 2^{38}`$, also holds in this setting, provided ciphertexts between honest hosts on any list are counted towards $`Q_{\rm ct}`$. For $`2^{38}`$ ciphertexts, ML-KEM-1024 supplies the binding term at depth $`2^{64}`$.<sup>[estimated](../security/margins-games.md#premises-that-move-a-level)</sup>

## 3. The steps before the index

Call an event *open* if it is decided in polynomial time from messages, words, the adversary's output, oracle values at classical calls, the draws of honest code and the values that this code reads under keys. It may read no secret key of $`\mathsf{PRF}`$ or ML-KEM, and no $`\mathsf{rnd}`$ before its opening. The events of rows 1 and 2 and of Theorem 2 are open. So are the history, the fitness of a list and whether a run is plain.

**Lemma 1 (channels).** Take Game 1 of T6 without its step on commitments. For each open event this game costs $`\mathsf{Chan}_0`$, for classical and for quantum queries.<sup>proof</sup>

*Proof.* Take the hops of T6 in their order. Against quantum queries the caps on streams of $`G`$ stay, as in [section 5 of Q](graupel-quantum.md#5-sessions-and-the-engine).

*Reductions.* The five uses of $`\mathsf{PRF}`$, the hybrid over slots and the search for a collision run all honest hosts as classical code at messages, and call their own oracle only there. A handed run or batch reads KMAC under strings of the adversary and under keys that the game forms. KMAC is a fixed function, so the reduction computes these values itself. A handed run also decapsulates under the key of its place and reads KMAC under secrets of slots. These reads go to the oracle of the reduction, at a message, and T6 counts them. The reduction for a slot passes $`H`$ and $`\mathsf{Xof}`$ on, where nothing is written yet, and all other oracles are private random functions of the reduction. So each reduction is pointwise, decides the event, and is a quantum algorithm by [Lemma 2 of the lift](quantum-lift.md#3-pointwise-reductions).

*Small terms.* Each bounds an event on draws, messages and tables, and we bound it against [the shadow](quantum-lift.md#2-the-shadow). A failure to decapsulate is a union over the $`Q_{\rm ct}`$ numbers of slots. The seeds of key and slot are drawn apart from the tables and the past, so each number fails at the mean rate over tables, whichever draw the adversary gives it. Equal errors of two keys go the same way. With no failure a ciphertext fixes its seed. So given all tables, equal and early ciphertexts are unions over the slots that are made, and equal seeds of keys over the keys that are drawn. These are the first two terms of $`\varepsilon_{\rm ch}`$.

The hop for a number compares only paths on which its slot is made with no early copy, since the two hybrids agree on all others. So its reduction stops when a host gets the challenge early. False tags cost $`255Q_{\rm run}2^{-256}`$, zero keys that runs make $`Q_{\rm run}2^{-248}`$, and the abort on $`\mathit{kid}`$ in section 5 $`(Q_{\rm run} + 128)2^{-256}`$. All other terms add under $`2^{-250}`$, so the sum is below $`2^{-182}`$. $`\square`$

**Lemma 2 (commitments).** For each open event, the step to ideal commitments of sessions costs $`Q_h^22^{-513} + Q_h2^{-512}`$ for classical queries and has the pair $`(x_1, e_1)`$ of Q for quantum ones. After it Hiding holds for all honest runs and Extraction at the corrupt lines of each list, and honest tests under one label meet no two inputs with one $`\mathsf{fp}`$.<sup>proof</sup>

*Proof.* The classical case is part of T6. Only key generations use these commitments, and their runs are plain, so each $`\mathsf{rnd}`$ is fresh. A label holds $`\mathsf{sid}`$, a number and a name. Two runs under one $`\mathsf{sid}`$ and number have found equal nonces at this place, which ends the game. So each label serves once, on lists of any kind, and Lemma 1 of Q applies with $`m = 1`$. It draws its strings for all labels, and Small range and Collide treat all inputs alike, so no step asks which lines are honest. Tests of openings in all runs are classical calls that $`n`$ counts. The game writes under $`\mathsf{sid}`$ and $`j`$ only for a run at line $`j`$ of the list that $`\mathsf{sid}`$ names, and this line is honest. $`\square`$

## 4. No dealer

We prove the rows for naming ahead, and then change the index and the event.

*The index.* The union over targets is over classical events, and the one write precedes the first query. Whether a run is inner, the stop at an unfit target and (P1) to (P3) read messages, words and honest states. Their proofs use only the aborts and the rule on tags of section 3. So they hold on each path, and all games stay still.

*Outer runs up to Game 8.* By (P3) an outer run meets the inner ones only in messages and at the oracles. In each rule of the lift it joins the host of the player, and calls the oracle as shown. Where a value is uniform given the state and all tables, its state joins the state. We check the steps of sections 5 and 6 of Q.

1. The five keys for draws of the target run come from a function that only this run reads. So Theorem 10 of the lift applies, and a call of an outer run on such a key is one of the $`n`$.
2. A piece of $`i_0`$ is unread until its opening, or for the early challenge until Commit. Its share of a coin $`\omega_k`$ is unread until the round is complete on its digest, its shares of the MAC keys enter its check share alone, and this share is unread until it opens. No run outside the target session reads one of these. Lemma 2 of Q speaks of tables alone, so no read of a stream changes it.
3. The reductions of the engine write the reference string before the first query, and outer key generations read it as public bytes. They may also be handed the value of $`\omega_1`$, and then read $`\mathbf{A}`$ and the halves of the target by ordinary calls.
4. Games 6 to 8 compare masses of draws of $`i_0`$, given all else.

*The adversary* $`\mathcal{B}`$ of T6 plays all outer runs by classical code. It answers the labels of sessions, of the engine and of the checks from its tables and its list of writes, for all values of $`\mathsf{sid}`$, and passes all other queries on. So it keeps $`Q`$ and $`D`$, and $`n`$ counts its calls.

*Moves and signing.* It remains to bound the win of $`\mathcal{B}`$ in $`\mathsf{KG}^\ast`$ with moves by $`\mathsf{win}^\ast`$. No query reaches the functions under keys, so the split of their entries between the game and $`\mathcal{B}`$ and the rewriting in Theorem 3(a) of SK are exact against the shadow. Weights enter by their range, and [Corollary 1 of DL](graupel-dealer.md#blinds-of-a-resharing) prices the chains of the blinds. [Lemma 3 of LN](late-key-generation.md#4-graupel) gives the signing games in their classical, strong and quantum forms, with each target taken as it is named. *Honest code* there means inner batches and moves. So a label of round P1 serves at most $`Q_b`$ honest batches, and only inner calls must keep one value at a written point. These games ask nothing of the calls of $`\mathcal{B}`$ but their number. Lemmas 1 and 2 and the chain of SK or Q give plain forgery.

*Strong forgery.* A picked point stands in the view of an honest signer of an inner attempt, so the event is open, and it lies inside strong forgery after $`\mathsf{KG}^\ast`$. The solver for MSIS starts there, and plays this game and $`\mathcal{B}`$.

*Row 2.* Work up to Game 5, with no stop, as T6 does. Items 1 and 2 speak of values that only the target session reads, and item 3 of public ones, so they need none. The claim on marks is the rule on tags of Lemma 1, and claims (i) and (iii) are Game 5. For claim (ii) against quantum queries follow the proof of Theorem 3 of Q over all moves. New runs are plain on each list and for each source, so their 64 bytes are fresh, and at most $`Q_{\rm run}`$ calls write weights, each of mass $`2^{-512}`$. A place has at most one run under $`\mathit{rid}`$, and all honest new runs under it hold one table, whose hash the request fixes.

Let $`T'`$ or more new lines be honest. A mark follows tags of all of them on one view, so take an input that holds the bytes of all, at the draw of the last. Their shares and blinds are fixed by then. Let $`\mathbf{x}`$ list the phases of the zero rows under $`\mathsf{ok}'`$, and call a value bad in two cases. On its weights the honest lists lie on one polynomial of degree below $`T'`$, while some distance $`y_i`$ is not 0. Or the 40 values at 0 through the lowest $`T'`$ honest lists are below $`2^{85}`$ in size, while no $`\nu \le 64`$ makes all entries of $`\nu\mathbf{x}`$ smaller than $`2^{92}`$. This reads the table, shares and blinds of these runs, and neither $`\mathsf{ok}`$ nor the source. The first case has chance at most $`2^{-8}`$ for each vector by the loader's test on the three halves, and the second at most $`133/8192`$ by [Lemma 8 of SK](graupel-keygen.md#9-true-shares). Both hold for each table that loads. Over 40 vectors and at most 127 distances, the measure is at most $`(133/8192)^{40} + 127 \cdot 2^{-320} \lt 2^{-237.7}`$ given the past, and the search on bad values stands. The rest of claim (ii) and the claim on key files go as in T6.

*Late naming.* Put Game 2° and the cells of [section 3 of LN](late-key-generation.md#3-two-lemmas-on-the-reference-string) in the place of the index. A store on a fit list follows tags of $`i_0`$ by Lemma 2(b) of UM, so the cells cover each event that names a covered key. The cap on trapdoors reads no list. A cell knows at the start of its target the list, $`C`$ and $`i_0`$, and up to then all runs keep their code. Code reads trapdoors only at $`C`$ and from this start on, while outer runs read each $`\mathsf{V}_p`$ as a public matrix, and each reduction runs them. So Lemmas 1 and 2 there hold, and parts (a) to (c) of its proof of Theorem 1 take the place of the chain of SK or Q in the paragraphs above.

*The release.* Take [Lemma 4 of RL](graupel-release.md#4-candidates) first. Its hops 1 and 4 compare tables, its hop 3 holds on each path, and the reduction of its hop 2 plays all honest hosts on their code, so it decides histories and fitness. Let $`X`$ hold the candidates of runs of $`i_0`$ on covered lists, each with $`J = C`$. By (X1) the event $`W_X`$ is open once trapdoors count as draws, which each reduction of section 3 makes itself. An answered attempt on a holding of $`\mathcal{H}_\iota`$ has an honest sender with a record of this holding. Its place stored it in the session of $`\iota`$, or in a move whose request names a holding that an honest old party holds. So by induction the attempt lies on a sharing of this session, its senders hold the table of the session by C0, and no excuse is lost. By (P2) the signing games simulate exactly these attempts. Sections 5 and 6 of RL then run on the games above. $`\blacksquare`$

## 5. A dealt key

*Proof of Theorem 2.* Draw all values of the dealing at the start, but for the sharing, the pair keys and the coin keys, and show the public output at the dealing. Seeds of the signing key are never shown, and leave first, at their added term in SG or in section 4 of Q. Then $`\rho`$ and the table's seed are uniform and apart from the oracles. As in sections 5.1 and 13 of SG, drop the test on zero keys of true records, which $`\epsilon_E`$ pays, and the reports of honest holders. Drop their checksums as part 3 of T6 does.

Apply Lemma 1, with the keys of true records in the second and fifth uses of $`\mathsf{PRF}`$, and with the abort of part 3 of T6 at a started run, or a record at a place of the committee, that names the dealt $`\mathit{kid}`$ before the dealing. Its host has hashed a group key to this value, and a group key holds $`\rho`$, so outside collisions each such run or record has guessed $`\rho`$. Each reduction draws the dealing, so it reads $`v`$ and $`b`$ in the clear. All key generations are outer, so no commitment of a session needs to be ideal. Facts (P2) and (P3) of T6 hold on each path, as in its part 3.

Let $`\mathcal{B}'`$ be the adversary together with all outer runs and all batches on handed records. It meets the signing game with moves as $`\mathcal{B}`$ does in section 4, and passes all queries on. A batch on a handed record under the dealt $`\mathit{kid}`$ shares labels with inner batches. Its opener is a string of $`\mathcal{B}'`$ and its calls are among the $`n`$, so Lemma 1 of Q, the search for a second opener and Small range price it as they price each foreign commitment. Run the games of SG, ST and section 4 of Q, with the shares of section 5.2 of SG. The proof of Lemma 3 of LN speaks of these games: it lists all that they draw ahead, $`\mathbf{A}`$ and the halves among it, and shows that none of it reads the committee. Moves go as in *Moves and signing* above. Their shift needs the errors of the zero rows within 42,200, which [Table 4 of the specification](../specs/graupel.md#7-the-table-and-the-dealer) keeps, as a condition up to Game 4. The solver for MSIS plays this game and $`\mathcal{B}'`$.

The steps of DL act on the draws of the dealer and come before all others, with the calls of outer runs in $`Q_h`$ or $`n`$. The hops of Lemma 1 read pair keys, coin keys and $`\rho`$, which the ideal dealer draws uniformly, and their reductions test its condition on the table. All later games are those that section 5 of DL treats. $`\blacksquare`$

*One key at several places.* Lemma 1 reads such a key as the last step of T6 does, with its cap over all lists. Later steps read no $`\mathsf{hk}_i`$. They read an ML-KEM key only to decapsulate ciphertexts that are no slots, which $`\mathcal{B}`$ or $`\mathcal{B}'`$ does with keys that it draws.

## 6. Limits

- The corruption model is static. Adaptive corruption and retired committees are handled in [Theorem 5.1](second-committees.md#5-graupel), which models the PRF as a random oracle.
- The caps $`Q_{\rm ct}`$, $`Q_{\rm run}`$ and $`Q_{\rm kg}`$ are premises left unenforced by any step. So is any value of $`n_{\rm ek}`$, $`n_{\rm ct}`$ or $`\bar{T}`$ that is taken below its limit in section 1. The caps on runs, keys and slots apply jointly to all committees. [Duties of the operators](caps-at-birth.md#6-duties-of-operators-give-a-cap) supply the per-key cap on slots, provided no process is cloned. Batches on other records are uncapped. Their calls are counted in $`Q_h`$ or $`n`$, and each reduction performs the batches' work.
- The rule on keys is another premise that no step enforces. Breaking it requires the adversary to guess a fresh ML-KEM key. Let $`E`$ be the number $`2^{256}`$ of ML-KEM's seeds $`d`$ less the number of keys that they give. A fresh key lies among $`L`$ listed keys with probability at most $`(L + E)2^{-256}`$, so a breach has probability at most $`(255Q_{\rm run} + 128 + E)n_{\rm ek}2^{-256}`$, a term the bounds omit. Two seeds give one key only through one value of SHA3-512 or through equal errors, at $`2^{-1449}`$ a pair as in Lemma 1 of UM. If ML-KEM's hashes are random functions, $`E`$ is above 0 with probability about 0.39, but it is at most the number of such pairs, whose mean is under 1. The term is then below $`2^{-146}`$ for $`n_{\rm ek} \le 2^{38}`$ and below $`2^{-112}`$ for $`n_{\rm ek} \le 2^{72}`$.<sup>[computed](../code/calc/terms/graupel_long.py)</sup>
- The duty (K) and the tables for hosts and deals are binding on the caller of [the code](../code/graupel), which stores nothing on disk.
- As in part 3 of T6, a host that accepts a false record of the dealt holding, or whose true record reaches the adversary, is treated as corrupt from the start. The true dealer's links are ideal in both directions, and the bounds contain no term for real ones.
- The theorems do not cover a party whose state is reset or cloned, nor the options of section 10 of Q. The limits that Q and RL set on time remain in force.
- No statement of this file is in Lean.
