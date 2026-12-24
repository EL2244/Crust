# Graupel under copies and bad randomness

We extend [the proof of unforgeability](graupel.md) of Graupel, referred to here as the static proof, and reuse its symbols, games and lemma numbers.

A signer's process can be copied and run twice, restarted from a record on disk, or fed a random string that repeats or is chosen by the adversary. We prove that none of this weakens Graupel, provided that each batch contains one good signer and that the dealer and each place draw their keys from a sound source. When there is a dealer, the static proof's bound holds with every term unchanged (Theorem 1). If key generation replaces the dealer, the bound of [its proof](graupel-keygen.md) holds with a factor $`T`$ when one uploader is good, under the specification as it stands (form A). Adding two echo rounds makes any good party sufficient, at a factor $`N`$ (form B, Theorem 2). Resharing adds no factor (Theorem 3). We assume static corruption and classical queries. [A second file](resets-lift-graupel.md) lifts both restrictions, except for form B under adaptive corruption, and section 8 lists what stays out of scope. We use the events of [bad randomness and copied state](../security/randomness.md). [The attacks outside the budget](../security/randomness-moulin-unaided-graupel.md#graupel) are described there.

The smallest case is enough to show the mechanism: two honest signers, one good and one whose process has been copied, so that the adversary can run the same step of the copied one on two different views. The [specification](../specs/graupel.md) imposes two rules. Each coin, pad and mask is derived from the view at its step. Consequently a single view produces a single message, and two views receive unrelated pads. Every secret-dependent message is sent under a pad or a gate that requires all other signers to be on the same view. Because a good signer answers each step once and on a single view, that view is the only one that can open. On any other view the copied signer's messages are uniformly random bytes.

## 1. Results

- Theorem 1 counts the cap on blocks over distinct steps. At any time, the adversary may choose which processes to copy or to give a repeated string. Guessing a gate key contributes no separate term, because it shares one with guessing an unlock string.<sup>[proof](#4-the-games)</sup>
- During key generation and resharing, a copy can be induced to store a shifted share under the true handle. Were both shares to use the same coin key, 144 resumptions would recover the key at full parameter sizes, even with a good party in every session. For this reason the coin key is derived from a hash of the stored record (section 5).<sup>[measured](../code/calc/security/randomness-graupel-two-records.py)</sup>
- For Theorem 2, copies additionally multiply the number of PRF keys.<sup>[proof](#6-key-generation)</sup> Up to $`2^{64}`$ keys on one input cut a generic search from 256 bits to 192,<sup>[computed](#5-one-coin-key-one-record)</sup> and a key found in this way can expose the signing key.<sup>[proof](graupel-long-keys.md#1-the-searches)</sup> This loss disappears with 64-byte keys, which the specification does not prescribe.<sup>[proof](graupel-long-keys.md#3-the-theorem)</sup> The loss from many ciphertexts to one ML-KEM key is not removed. The cap $`Q_{\rm ct}`$ bounds it.
- Theorem 3 (resharing) requires one good new party and sound draws of the keys of every place.<sup>[proof](#7-resharing)</sup>

## 2. The game

*Words.* A party *falls* when it is corrupted adaptively; a *copy* is a second process made from the state of a process, while a restart on a record is another move; the *host* is the machine that runs a party and keeps its store. A duty of the host covers all programs, places and runs on it. The count of encapsulations (section 6) sums its caps per place, that is per ML-KEM key, not per host.

Take the model of section 1 of the static proof. A *record* is what a party stores (section 12.1 of the specification). A *process* runs an honest party's code on one record and holds one batch. The adversary gets three more moves.

- *Supply.* It chooses the 48-byte string of a process in P1, from what it has seen. A sound, known, biased or repeated source is a special case.
- *Copy.* It copies a process between two steps, and may run both.
- *Restart.* It starts a new process on a record. Signing writes nothing to the record, so a restored disk is a restart. If the host rebuilds a process from a log on this disk, it is a copy, and no test shows it.

Steps run whole. All processes of one party run one deterministic program, while two parties may differ as the static proof allows. An approval that is given to one process counts for its party. In *opened*, *answered* and *released*, "all of $`S_h`$ have sent" now means that some process of each honest signer has sent.

A *start* is a tuple of a party, a record, a string and a task. The *history* of a process lists the inputs since its start that changed its state or ended it, an order to abandon a session among them. A *list* $`L`$ is a task with its list of coin commitments. An honest signer *keeps* $`L`$ when one of its processes passes check C2 on it, and $`L`$ is *joined* once every signer in $`S_h`$ has kept it. A signer $`g \in S_h`$ is *good* for $`L`$ if it keeps $`L`$ from a start whose histories form one chain: of any two, one is the beginning of the other.

**The budget.** At the end of the game each joined list has a good signer. An adversary that breaks the budget loses.

An honest signer that is not good is *hit*. A party whose string serves one process, which is never resumed twice, is good. So is a party whose process moves to another machine and stops for good on the first. So is a party whose process is replayed on all inputs that processes of its start have taken so far, and on no other before their end, if these processes take no more, the new one takes the same requests for R1, and the string starts no other process. A lapsed or late approval, a record with no [mark](../specs/graupel-keygen.md#7-store-round-32), a stored key file or an order to abandon that the log lacks can break this, so a host that replays keeps two rows of Table A (section 6). A list that some honest signer never keeps asks for nothing.

**Counts.** A block counts once for each pair of a start and a list that it keeps, and once for a start that keeps none. With no copy and no repeat this is the static count. An attempt counts at its first honest R1, as before. $`Q_h`$ also counts the messages that are handed to honest processes. The caps $`Q_b \le 2^{64}`$ and $`Q_s \le 2^{60}`$ stay.

The proof reads the budget through two facts alone. Call a list *fresh* once an honest process keeps it while one of its entries is the commitment of an honest start, on this task and at its party's place, whose opener has not left.

**Lemma A (what a good signer gives).** Let no two starts of one party and task share a commitment, and let honest processes meet no collision of $`\mathsf{Hash}`$. Within the budget, at every time:

- (B1) each joined list is fresh;
- (B2) for each attempt and each of R1, R2 and R3, all of $`S_h`$ have sent on at most one view.

*Proof.* A signer that is good at the end was good at all earlier times. Let $`g`$ be good for $`L`$. The entry of $`g`$ in $`L`$ names one start. Its histories form a chain, so each of its processes that ran P2 took the list $`L`$, and the first did so before the opener left. This is (B1). A view hashes $`\mathsf{bid}`$, which hashes $`L`$. So a view on which all of $`S_h`$ have sent lies above a joined list. The processes of $`g`$ above $`L`$ act as one process, which runs each of the three rounds once on an attempt (C8 and the order of steps). $`\square`$

Hence the theorems below apply to every adversary that respects (B1) and (B2). Hits at different signers do not accumulate provided that, at P2 and at every round of every attempt, one of those signers answered once.

## 3. The theorem

**Theorem 1.** Take the game of section 2 and Hypothesis E. Then Theorem 1 of the static proof holds with all its terms unchanged:

```math
\Pr[\text{forgery}] \le \mathsf{Adv}_{\rm cr} + \mathsf{Adv}_{\rm prf} + \epsilon_0 + (F_1 Z)^{1 - 1/4096},
```

with $`Z`$, $`Y`$, $`F_1, \dots, F_5`$ as there, $`\epsilon_0 = \epsilon_E + Q_h^22^{-511} + 2^{-250.9}`$ and $`\epsilon_1 = Q_h(2^{-256} + 2^{-316}) + Q_h^22^{-513} + 2^{-256.9}`$. This covers both notions of a signed message, both endings, the seeded dealer and the tampered output of its section 8, under the premise there on Hypothesis E. The sample counts of the lattice problems stay, and each reduction still runs at most $`Q_b`$ evaluations.<sup>[proof](#4-the-games), on the static proof; [Lean](../lean/Graupel/Resets/Main.lean#L4 "Graupel.Resets.unforgeable") in a coarser form</sup>

One limit bears on what these terms mean. As the reductions are written, the solvers scan their records. At the caps, [one call of the commitment oracle](../lean/Graupel/Resets/Statement/Costs.lean) scans up to $`2^{66.8}`$ openers. Once the call count exceeds around $`2^{114}`$, these scans become more expensive than the $`2^{181}`$ that the core-SVP model assigns to breaking ML-DSA-65. Above that count, the terms apply only to solvers that keep their records indexed.<sup>[estimated](../code/calc/security/adaptive-graupel-work.py)</sup>

Theorem 1 is the sole result in this file that is checked in Lean. Lean proves that the bound [is below](../lean/Graupel/Resets/Witness/Bound.lean#L40 "Graupel.Resets.Sizes.claims") $`2^{-125.8}`$ when all advantages are zero, $`Q_h = 2^{128}`$, and there are $`2^{64}`$ other moves. The pen-and-paper bound is $`2^{-127.7}`$, matching the static proof. The gap arises because the reductions on paper are not the same as those in Lean. The Lean statement is classical. It covers the budget as printed, and not an adversary that breaks the budget while it keeps (B1) and (B2). It lacks an order to abandon, which is covered by its several open runs. It includes [both endings](../lean/Graupel/Resets/Main.lean#L7 "Graupel.Resets.from_standard"), with $`F_5`$ on the entire key term, [a dealer on seeds](../lean/Graupel/Resets/Main.lean#L8 "Graupel.Resets.with_seeds") through two additional oracles, the release in the clear at $`2\epsilon_E`$, and [the tampered output](../lean/Graupel/Resets/Keys/Main.lean#L5 "Graupel.Resets.unforgeable_after_tampering") for direct draws, $`\Gamma`$ at width 2 and one record per party. An evaluator that passes no block satisfies its premise, no witness plays the last two steps, and work is not counted. The limitations of [the signing model](graupel.md#10-what-does-lean-cover) also apply here, including one evaluation and one sampler at all parties. Without the budget, [a control](../lean/Graupel/Resets/Witness/Copy.lean#L181 "Graupel.Resets.Copy.claims") forges through copies of all signers, with no rate.

Table 1 lists each message. It leaves out the verdicts of C0 to C2, C5, C7, C8 and C10, which read the request, the history and bytes that have left. Its third column is the content of Lemma 1′ below, and its last column that of Games 2, 6 and 9. A *closed* view is a view of R1 on which all of $`S_h`$ have sent.

**Table 1.** The messages of honest signer $`i`$.

| Round | Message | A function of | Leaves under | What a second branch shows |
|-|-|-|-|-|
| P1 | $`\mathit{cm}`$ | the start | nothing | the same bytes, or for another start an independent value |
| P2 | the coin opener | the start | nothing | the same bytes on every list. A list that is first kept after all its honest openers left is not fresh, so it is never joined |
| P3 | $`\mathsf{bid}`$; the verdicts of C3, C4 | the table and the two lists | nothing | public values; C3 may test a guess at a coin opener that has not left |
| P3 | $`\mathit{cm}_j`$ | $`i`$, $`\mathsf{bid}`$, $`j`$ | nothing | the same bytes, or uniform ones on another $`\mathsf{bid}`$ |
| P3 | the body | $`i`$, $`\mathsf{bid}`$, $`j`$ | the stream of a hidden opener; the pad on $`\mathsf{bid}`$ | as the row above |
| End | none; the verdict of C6 | the reply | | a public value |
| R1 | the masked opener of $`\mathbf{w}^{(i)}`$ | $`i`$, $`\mathit{view}_1`$, $`j`$; the opener is that of $`\mathsf{bid}`$ | the gate on $`\mathit{view}_1`$ | uniform bytes: the gate key needs a value of an honest signer that never sends on that view |
| R1 | gate values | $`i`$, $`\mathit{view}_1`$ | nothing | uniform values that serve that view only |
| R2 | the verdict of C9; the pick, by the length | $`\mathit{view}_1`$ and the list of openers | nothing | a refusal until each listed attempt lies in a closed view, then public values |
| R2 | the share of $`v`$ | $`i`$, $`\mathit{view}_2`$, $`j`$ | noise and pad on $`\mathit{view}_2`$ and $`\mathsf{ct}_v`$ | uniform |
| R3 | the lock share with $`\mathsf{uk}_i`$ | $`i`$, $`\mathit{view}_3`$, $`j`$ | noise, string and pad on $`\mathit{view}_3`$ and $`\mathsf{LockHash}`$, the hash of $`\mathsf{ct}_v`$ and the switched ciphertexts | uniform |
| R3 | the share of $`\mathbf{z}`$ | $`i`$, $`\mathit{view}_3`$, $`j`$; it reads $`\mathbf{y}^{(i)}`$ of $`\mathsf{bid}`$ | the stream of $`\mathsf{uk}_i`$; noise and pad on $`\mathit{view}_3`$ and $`\mathsf{ct}_z`$ | uniform, so the nonce share meets other challenges unseen |

## 4. The games

The games are those of the static proof, taken in the same order. Each paragraph below describes what is different. Table 2 collects the changes.

**Table 2.** The games beside the static proof.

| Game | Static lemma | What changes | Cost |
|-|-|-|-|
| 1 | | supplied strings are inputs of the PRF; the gate stays shut | the same |
| 2 | 1, 2 | no abort on equal strings; aborts at (B1) and (B2); messages are computed once and repeated (Lemma 1′) | $`Q_h2^{-360}`$ more, inside the power |
| 3 | Hypothesis E | nothing | the same |
| 6, first part | 5(i) | openers of $`\mathbf{w}`$ are drawn when a view closes; a query at a gate key ends the game as a win (Lemma 5′) | $`Q_h2^{-499}`$ more |
| 4, 5 | 3, 4 | nothing | the same |
| 6, second part; 7 | 5(ii), (iii) | no split views are left | the same |
| 8 | 6(a), (b) | nothing | the same |
| 9 | 6(c) | the query at a gate key is paid together with the unlock strings (Lemma 6′) | the same |
| 10 | 7, 9 | coins are programmed for fresh lists (Lemma 7′) | the same |
| 11 to 13 | 8, 10, Theorems 2, 3 | nothing | the same |

### 4.1 Views and pads (Games 1 to 3)

Game 1 replaces the PRF under coin keys and under the keys of honest pairs by random functions. A supplied string is a part of an input, chosen from the adversary's view, so the reduction passes it to its oracle. The static proof opens the gate at this point. We keep it shut.

Game 2 has the static aborts, but none on equal strings. The abort on equal openers compares openers from distinct inputs of $`\mathsf{Draw}`$. A start and a list admit one list of openers that passes C3, since commitments do not collide, and so one $`\mathsf{bid}`$. Hence there are at most $`Q_b`$ coin openers and $`7Q_b`$ others, which gives $`2^{-251}`$ as before. Two more aborts stop a step before its message leaves: when it would join a list that is not fresh, and when it would complete a second view for one attempt and round. By Lemma A these two fire only outside the budget, so they are free.

**Lemma 1′ (views).** In Game 2: (a) if a process of honest $`i`$ holds $`\mathsf{bid}`$, then $`\mathsf{bid}`$ fixes its start. (b) Each message is a function of the values in the third column of Table 1. (c) Coins at distinct inputs of $`\mathsf{Draw}`$ are independent and uniform, and each input of a pad carries one value of each party. (d) An attempt has at most one closed view, and at most one agreed input for each of the pads of $`v`$, the lock and $`\mathbf{z}`$. There all of $`S_h`$ hold one view, one $`\tilde{\mathbf{w}}`$, one $`\tilde{c}`$, the same ciphertexts and, in R3, one $`v'`$. An agreed lock gives an agreed $`\mathbf{z}`$.

*Proof.* (a) The digest $`\mathsf{bid}`$ hashes $`L`$, which holds $`i`$'s own commitment (C2). Distinct starts on one task have distinct openers and commitments. (b) A view hashes $`\mathsf{bid}`$, the task with $`S`$, each reply so far, the attempts and $`\mu`$. With the start, this is all that the step reads, and all processes of $`i`$ run one program. (c) Encodings are injective, each purpose has its own label, and a pad input names the view and the attempt. (d) The first claim is the abort at (B2), since by (b) a party has one $`\mathsf{ct}_v`$, one $`\mathsf{LockHash}`$ and one $`\mathsf{ct}_z`$ on a view. The rest is the static proof of Lemma 1. $`\square`$

So the game computes a message when it is first sent, and repeats the bytes later. From here on *sends* means *first sends*. The static Lemma 2 then holds word for word: while some $`j \in S_h`$ has not sent on an input, the function of the pair $`(i, j)`$ is unread there. A pad is uniform but for the cut on dropped reads (section 2 of the specification). Copies can send up to $`Q_h`$ messages. Each reads at most $`56 \cdot 127`$ values for the pads on $`v`$, which lead, at $`2^{-373}`$ each. So this cut now costs under $`Q_h2^{-360}`$. We count it with Game 6, inside the power. One consequence of the lemma carries the rest of the proof. On an input that is never agreed all values are uniform, and the game forms no noise, lock or share for them. It forms an unlock string only at an agreed input of $`\mathbf{z}`$.

Game 3 is unchanged. Hypothesis E speaks of each block that passes its test, whatever coin named it.

### 4.2 Late openers and the gate (Game 6, first part)

As in the static proof, this step comes before Game 4 and its cost is counted inside the power. Write $`e_{ij}^{\to l}`$ for the gate values and $`\mathsf{vk}_i = \bigoplus_j e_{ij}^{\to i}`$ for the gate key of $`i`$ on a view.

**Lemma 5′ (openings).** The game may draw a coin opener at the first P2 of its start, and the openers of an attempt, with $`\bar{\mathbf{y}}_h`$, when a view with this attempt closes. Until then commitments, bodies and masked openers are uniform, and check C9 refuses. The new game equals the old one until one of the static aborts or the event $`\mathsf{guess}`$: a party $`i`$ sends R1 on a view that its message does not close, and some query of the adversary, made before this view closes, names the view, $`i`$ and $`\mathsf{vk}_i`$. The aborts cost $`Q_h2^{-499}`$ more than in the static Lemma 5(i).

*Proof.* Let $`i`$ send R1 on a view that its message does not close. Until the view closes, some honest $`j \ne i`$ has not sent there. So $`e_{ij}^{\to i}`$ is unread but for this mask, and $`\mathsf{vk}_i`$ is uniform given all that is shown. Answer the mask privately: the message is uniform. Now an opener of $`\mathbf{w}^{(i)}`$ stands only in its own queries, and tool (c) applies with $`n = 384`$ and $`m \le 2^{67}`$. The comparison with the own opener in C9 counts as a query.

When a view closes, draw the openers of all of $`S_h`$ for its attempts, and program commitments and streams as in the static proof. For each earlier sender program the mask at its gate key to the message plus the opener. The last sender, whose gate key is known by then, reads its mask from $`G`$. By Lemma 1′(d) an attempt lies in one closed view, so each opener is drawn once. Masks on views that never close are never programmed, also after their openers have shown on another view. All of $`S_h`$ ran P3 on $`\mathsf{bid}`$, so the static argument makes each opened $`\mathbf{w}^{(i)}`$ uniform but one, which is $`\bar{\mathbf{A}}\bar{\mathbf{y}}_h`$ plus a vector fixed before.

A coin opener is drawn once and then repeated. The abort on drawn commitments compares under $`2^{134}`$ pairs as before, and also each entry of a reply to P3 with the one commitment that is drawn under its label. A reply has under $`2^{13}`$ entries, which gives $`Q_h2^{13}2^{-512}`$. $`\square`$

The terms of $`\epsilon_1`$ that are linear in $`Q_h`$, other than $`Q_h2^{-256}`$, sum to less than $`Q_h2^{-316.67}`$,<sup>[computed](../code/calc/graupel/proof-numbers.py)</sup> so the two new ones fit under $`Q_h2^{-316}`$. We do not pay for $`\mathsf{guess}`$ here. Up to Game 8 the game ends at this event, as a win, so no later abort undoes it. Each game and reduction can test it, since it draws the gate values itself.

After a view has closed, a process on another view can pass C9. It then runs the pick on public values, by plain oracle queries, and sends uniform values of public lengths.

### 4.3 Smudging, table, challenge and lock (Games 4 to 9)

*Game 4.* Lemma 3 sums its shifts and ratios over agreed inputs. There is at most one for each value of an attempt, and at most $`Q_s`$ attempts have one. All honest draws of a value happen at the message that completes its input. Noise on other views is never formed, so nothing averages. The Rényi bound holds for each event, and so for a win or $`\mathsf{guess}`$.

*Game 5.* Steps on other views read the table through public functions only. Lemma 4 stands.

*Games 6 and 7.* Parts (ii) and (iii) of Lemma 5 stand, with the closing of a view as the last opening. There all of $`S_h`$ hold one view, and no opener showed before. So the case of split views is empty, here and in Lemma 8.

*Game 8.* The reductions plant the matrices for all false digits when the view closes. An attempt has one agreed lock, and the game reads no matrix for any other R3. The proof of Lemma 6(b) and its count of samples stand.

**Lemma 6′ (strings and gate keys).** Making the agreed sums of $`\mathbf{z}`$ uniform on shut attempts, and ending the count of $`\mathsf{guess}`$ as a win, cost $`Q_h2^{-256}`$ together.

*Proof.* Processes of one party draw different unlock strings on different views of an attempt, but the game forms only those at the agreed input of $`\mathbf{z}`$. Let $`i`$ complete this input. Each honest signer sent its lock with $`\mathbf{z}`$, on the one input, $`\mathsf{LockHash}`$ included, that Lemma 1′(b) gives it on this view. So it is settled whether the attempt is released, and later messages on other views are uniform. On a shut attempt the lock values of $`i`$ hide $`\mathsf{uk}_i`$, as in Lemma 6(c). Game 9 answers its stream privately, which shows only at the event $`\mathsf{guess}'`$ that a query names $`\mathsf{uk}_i`$. It ends at either event, as a loss. Hence

```math
\Pr\nolimits_8[\mathsf{win} \vee \mathsf{guess}] \le \Pr\nolimits_9[\mathsf{win}] + \Pr\nolimits_9[\mathsf{guess} \vee \mathsf{guess}'] .
```

In Game 9 each hidden string has 256 uniform bits that nothing reads before it is shown. A query has one label, and names one view and party or one attempt and party. So it meets at most one such string. $`\square`$

### 4.4 Fresh blocks and the end (Games 10 to 13)

**Lemma 7′ (generator).** After Game 9, each block on the coin of a fresh list may read uniform and independent residues, at the cost of the static Lemma 7. No plaintext of any other block is read.

*Proof.* A fresh list is *complete* once each honest commitment in it is open. This happens at the first opening of a coin piece, at or after the step that made the list fresh. Its other pieces are then fixed (Lemma 5(ii)), and an honest process forms the coin only later.

One opening can complete several lists. Each has a point of its own, since the coin's input names the list. So tool (b) applies three times as in Lemma 7, and the count of section 2 bounds the lists and their blocks by $`Q_b`$. Each secret of the generator serves at most $`2^{10}Q_b`$ times, as Lemma 9 asks. A plaintext is read only at a closed view or an agreed input. These lie above a joined list, which is fresh by the abort at (B1). $`\square`$

The step names no good signer. It programs each fresh list, whoever turns out to be good there, so late hits cost no factor.

*Games 11 to 13.* A list has one coin and, for each party, one $`\mathsf{bid}`$. So a position of a block meets at most one closed view, and each nonce serves once in Theorem 2. Programmed points of $`H`$ start with the $`\mu`$ of an opened attempt, and picks on other views are plain queries, which the last reduction forwards. In the lazy game of Lemma 10 only an agreed lock with $`\delta = 0`$ reads the accept bit: messages on other views are uniform, and their lengths and verdicts read public values. So Lemmas 8 and 10 and Theorems 2 and 3 apply unchanged.

*Aborts and time.* The new aborts, the budget and the counts read messages, strings and histories, which each reduction sees. A reduction keeps a table of first messages and of evaluated blocks. The sums are those of the static proof. $`\blacksquare`$

## 5. One coin key, one record

Under a dealer, every party holds a single record. Key generation and resharing write the record when they finish. As a result copies can write several records, and Lemma 1′ requires coins that tell them apart.

**The attack.** Dealt points travel under one-time pads, as private parts of a reply, and no digest covers them. Take a copy of honest party $`i`$, with its disk, before its points arrive. Resume it after the coin of the test on shares has opened. Add a chosen vector $`\pmb\delta`$ to its points on $`\mathsf{ok}`$, and move the masks of the test so that its list stays the same. On the recorded replies and tags it passes all checks, and stores its share plus $`\pmb\delta`$ under the true handle and pair keys.

Let the coin key depend on the handle alone, and supply the string of an earlier batch. The new process then sends R3 on the recorded view, under the same pads and the same noise, on a shifted value. $`\mathsf{Noisy}`$ is a step function of its input, so bisection on $`\pmb\delta`$ finds the place of a step, for all values of a message at once. This place fixes the share value $`X`$ behind a coefficient of $`\mathbf{y}^{(i)}`$ modulo $`Q/(2^{43}q)`$. Beside $`T - 1`$ corrupt shares, $`X`$ is the phase times a ratio of small integers, plus a known term. So the nonce follows, then $`X`$ itself, and 15,360 independent such values, from twelve attempts of one session, give $`\mathsf{ok}`$. On messages at full size, 144 resumptions of one session of twelve attempts give all 15,360 values, $`\mathsf{ok}`$ and a forgery.<sup>[measured](../code/calc/security/randomness-graupel-two-records.py)</sup> That run reads the values as the engine does in the clear, so independence under the true read-out weights is untested.

The attack needs a party whose points travel, so $`N \gt T`$, one approved message, and a batch of the corrupt parties with $`i`$ and one good signer. Each good party runs each step once. The table below shows the attack on a model with the true moduli, scales and sampler, and the ring of $`\mathsf{ok}`$ cut to degree 256, at 3 of 4 on three seeds each.<sup>[measured](../code/calc/security/randomness-graupel-records.py)</sup> The model has the dealing and test of key generation. After a resharing the first, third, fourth and fifth results are the same. At full size on one key, moved from 2 of 3 to 3 of 4, 144 resumptions give $`\mathsf{ok}`$ and a forgery, 60 give nothing, and a new string or a hashed record stops in the same places.<sup>[measured](../code/calc/security/randomness-graupel-two-records.py)</sup> On the ring of degree 256, on three seeds, 144 resumptions give $`\mathbf{s}_1`$, 60 give nothing, and new strings or a coin key that hashes the record stop at C2, or at C9 on a new list.<sup>[measured](../code/calc/security/randomness-graupel-records-reshare.py)</sup>

| Form | Resumptions | Result |
|-|-|-|
| one coin key for each handle; the centre of $`\mathsf{Noisy}`$ as specified | 144 | $`\mathbf{s}_1`$ |
| the same with the 128-bit fractions of the reference code | 92; 1,000 | the nonce; $`\mathbf{s}_1`$ |
| bisection stopped early | 60 | nothing |
| new strings | | stops at C2, or at C9 on a new list |
| the coin key hashes the record | | stops at C2, or at C9 on a new list |

Consequently, a value shifted by a public term under a single pad and a single noise is harmless only if the step is linear. The [specification](../specs/graupel-keygen.md#7-store-round-32) computes the coin key from the handle together with a hash of the share and the stored pair keys. This adds neither rounds nor bytes. With a coin key derived solely from the handle, Theorems 2 and 3 below hold only while no party writes two records under one handle.

**Lemma B (several records).** Let honest shares have the form $`\Phi_0(i)\mathsf{ok} + \mathsf{kn}`$. Let the adversary give an honest party a further record at any time, under any handle: it names a key-free vector $`\mathsf{kn}`$ and the keys toward corrupt parties. All records name the one public key and table, and the threshold and size of their committee. All records under one handle agree in the handle of the sharing that they came from, and have one key for each honest pair and one committee, which has fewer corrupt parties than its threshold and fixes $`\Phi_0`$. Several handles may share these. Each distinct triple of handle, share and pair keys has a coin key of its own. Records of one party with one triple count as one record, whatever their marks and stored tags. Then Theorem 1 holds, with $`\mathsf{Adv}_{\rm prf}`$ over all these keys.<sup>proof</sup>

*Proof.* A start names its record, and after Game 1 distinct records have independent functions. Records that count as one form one report at a request for the key file. So Lemma 1′(a) stands, and $`\mathsf{bid}`$ fixes the record of each honest signer. A view hashes the handle, so pad inputs under two handles differ. In Lemma 3 the term $`\mathsf{kn}`$ takes in the vectors of the records at the agreed input, which are fixed before it. No other step reads a share, and the mark only gates an approval. $`\square`$

This advantage grows with the records. A supplied string gives all $`n_{\rm rec}`$ records of one party under one handle the same inputs. So a search by $`Q_h`$ calls of KMAC, or a collision of keys, succeeds with chance about $`(Q_hn_{\rm rec} + n_{\rm rec}^2/2)2^{-256}`$. At $`n_{\rm rec} = 2^{64}`$ a search meets 192 bits, and a collision has chance $`2^{-129}`$. A key that such a search finds gives the signing key (Proposition 2 of the proof linked here), and a coin key of 64 bytes would remove this loss.<sup>[proof](graupel-long-keys.md#3-the-theorem)</sup>

## 6. Key generation

We keep the symbols, games and lemma numbers of [the proof for key generation](graupel-keygen.md), and call it the printed proof. It hides all secrets behind one honest uploader $`i_0`$, and gives the adversary the draws of all other honest parties. This is nearly what copies need, since a copied party shows at most its own draws. The guess of one party that stays sound, with trapdoors at all other positions, is that of [Theorem B for adaptive corruption](adaptive-graupel.md#6-key-generation-and-resharing).

**The game.** A process runs on a host's ML-KEM key and the secret $`\mathsf{hk}_i`$ of its place, and on a store. The key and the secret were drawn once, from a sound source. The adversary supplies the string of round 0, copies processes between steps, and starts a process on any earlier store. So a spent consent and the check that no share stands for the committee can be undone. Each record that any process writes may serve in signing. An honest party $`g`$ is *good* for $`\mathsf{sid}`$ if the histories of its processes that hold $`\mathsf{sid}`$ form one chain, with the private parts of replies. A repeated string with another list of nonces gives another $`\mathsf{sid}`$ and does no harm. We treat two forms.

- **Form A** is the specification. Its budget: each $`\mathsf{sid}`$ on which an honest process stores has a good uploader. Put $`n_{\rm g} = T`$.
- **Form B** adds two rounds, 23a before round 24 and 25a before round 26. Each is an empty Echo under a name of its own from all parties to the uploaders. The task names the form. Its budget asks for a good party of any kind. Put $`n_{\rm g} = N`$.

These are forms of key generation. The form of signing stays unnamed, and operators fix it with the committee, as section 13 of its specification says.

**Table A.** The inputs that the games of this file and form B change, read by [the rule for such tables](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The bases are the specifications of [signing](../specs/graupel.md#12-the-protocol) and of [keys](../specs/graupel-keygen.md), written K, and their steps and tests stand for the rest. A failed test ends the run at the process. It changes nothing where the base says so: at a request for R1 and at an offer of stored tags. The host drops a message out of order, which then changes nothing. A copy can try again, and the counts take in each refused try. For a host that replays, the two rows on its log stand in place of the duties in section 13 of signing on batches on disk and on steps that are cut short. The duty on strings yields only at the P1 that a rebuild repeats.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| *A place:* draw keys | ML-KEM seed; $`\mathsf{hk}_i`$; keys of a dealer's link | trusted | a sound source, once for this place, also at a place that appears later, and for a link once for each handing; not the source of the strings; a place whose draw is known or repeats counts as corrupt |
| take a dealt record | record | as the base | section 13 of signing |
| start a process | program | trusted | one deterministic program for all processes of a party; else the party counts as corrupt (section 8) |
| | keys, record, table | as the base | its own store, of any earlier time; no run, batch or string comes back, and a log for replays is no part of this store |
| | note on a run, binding, consent, mark, stored tags, key file, whether a share stands | as the base | the tests stand, and an earlier store can undo them |
| *Signing:* P1 | string | free | 48 bytes; each draw reads it under the coin key |
| R1 | approval; mark | trusted; as the base | C7, or the test in its place, at this process; an approval counts for the party; a host may also refuse a request for the key file once it holds one (section 14 of signing), and this is a part of the verdict |
| between rounds | order to abandon a session | free | the host, its timer or the coordinator; it is an input of the history |
| rebuild a process by replay, or move it | string, messages, orders to abandon | trusted | the one log of this start, **which holds the inputs of all its processes so far, whole and in order. Each input is durable there before its step runs. The log is authentic. Each entry ends with a checksum over all entries so far, and the count of entries stands apart, with a checksum of its own, and is raised in the same act. A failed checksum or another count drops the batch. The log never comes from an earlier store or from a machine that the batch has left. A move leaves one copy: each other copy, that on the first machine among them, is erased for good before the new process takes an input beyond the log. A rebuild first ends all earlier processes of this start, takes no other input before the end of the log, an order of a timer among them, and then writes on in this log.** Record and program are the same, and an act that ends the batch drops its log |
| | verdict on each logged request for R1 | formed | **from the log, written in one act with the request, with no new question to the application or the store**; a yes on a message is written after the application has recorded it as signed (section 13 of signing); a party whose host breaks this row or the one above is hit |
| *Key generation:* admission | committee, state of the place | as the base | section 10 of K |
| | form | trusted | **its operator, with the committee**; it counts for good once given |
| | task | formed | **its first part is the eight bytes graupelB in form B**, and graupel1 in form A; the copy is equal |
| | string | free | 64 bytes; the nonce reads $`\mathsf{hk}_i`$, string and task, and the keys of coins read $`\mathsf{hk}_i`$, string and $`\mathsf{sid}`$ |
| rounds 0 to 23 | replies | as the base | round 23 follows the last echo of the engine; both bits are 1; the digest takes in each reply |
| 23a and 25a (form B), send | none | formed | **each party, once it has taken the reply to round 23 or 25: one tag for each other uploader, on the digest after this reply**, named upload or project; nothing else leaves; the note of section 9 of K comes before the tags of 23a, and section 11 there reads this point for round 24 |
| reply, at an uploader | tags | tested | **one from each of the $`N - 1`$ other parties, uploader or not**; C4, on its own digest |
| reply, at each party | common part | formed | empty; **the digest takes it in, also at a party that does not upload**, whose reply holds no tags |
| 24, at an uploader | none | formed | **in form B only after the test of 23a**; the errors' key reads the digest after round 23, and streams and Encrypt read the digest on which round 24 is sent (after 23a in form B), at both ends, so a receiver reads it before the reply to round 24 enters |
| 26 | none | formed | **at an uploader in form B, the test of widths and the projections only after the test of 25a**; pads read the current digest |
| 24 to 31 | replies | as the base | rounds keep their numbers, in pads too |
| 32 | state of the place, tags | as the base | the coin key hashes handle, share and stored pair keys (section 5) |
| *Resharing:* start | string | free | 48 bytes; each draw reads it under the coin key, or under $`\mathsf{hk}_i`$ at a new party, with $`\mathit{tid}`$ or $`\mathit{rid}`$ |
| steps 1 to 7 | request, table, replies | as the base | sections 8 to 10 of K; a resharing is the same after both forms |
| *The dealer* | seed; its store, reports | trusted; as the base | a sound source; it is never copied or restored; links and store as in [the definitions](../specs/definitions.md#dealt-and-imported-keys) and section 13 of signing |
| *A user* | reports of $`T`$ parties | as the base | section 11 of K; a report does not name the form, so **the budget of form B alone serves a committee only if one honest party was never given form A**, as when $`T`$ parties never were |
| *The coordinator* | committee, form; all messages | trusted; free | it holds no secret; its digest takes in the empty replies |

The code covers form A without copies, except for the duties it leaves to the caller.

Batches keep the budget of section 2. $`Q_{\rm kg}`$ sums, over committees, a cap on the values of $`\mathsf{sid}`$ that the processes of any one party hold. $`Q_{\rm run} \le 2^{64}`$ counts the histories of honest processes that no other history extends, and each later offer of stored tags, which can fail and leave no history. $`Q_{\rm ct} \le 2^{38}`$ counts the distinct honest encapsulations, as a sum of caps for each host, and $`Q_h \le 2^{180}`$ stays ([a further theorem](hash-query-cap.md#2-unaided-moulin-and-graupel) carries Theorems 2 and 3 to $`Q_h \lt 2^{256}`$ classical queries, with $`2^{-293} + 5Q_h2^{-512}`$ in place of $`2^{-293}`$). With no copy and no repeat $`Q_{\rm run}`$ and $`Q_{\rm ct}`$ are the printed counts, and $`Q_h`$ adds the handed messages of section 2. With several committees or forms, each $`\mathsf{sid}`$ keeps the budget of its form, and $`n_{\rm g}`$ is the largest value.

**Theorem 2.** In either form, within its budget,

```math
\Pr[\text{win}] \le \mathsf{Chan} + n_{\rm g}Q_{\rm kg}\Bigl(\mathsf{Trap}' + 2^{-130.7} + F_{\rm eng}\bigl(\mathsf{Eng} + \epsilon_{\rm chk} + F_{\rm sp}\bigl(F_{\rm sh}(\mathsf{win}^\ast + \epsilon_\Gamma)\bigr)^{639/640}\bigr)\Bigr),
```

with $`\mathsf{Trap}' = 2^{12}\mathsf{MLWE}_6 + 2^{-293}`$, all other terms as in the printed Theorem 1, with $`\mathsf{PRF}`$ over the keys that Game 1 below counts, and $`\mathsf{win}^\ast`$ the bound of its Lemma 0, which holds here by Theorem 1 and Lemma B.<sup>proof, on the printed proof and [Theorem C](moulin-unaided-engine.md#1-setting-and-statement) of the engine</sup>

The factor pays for a guess of the good party. It costs 1.6, 4.1 and 6.1 bits in form A at 3 of 5, 17 of 25 and 67 of 100, and 2.3, 4.6 and 6.6 bits in form B. It multiplies $`Q_{\rm kg}`$, which [grows with copies](graupel-long-keys.md#5-limits) within the budget. With all advantages at zero and few queries, form A at 17 of 25 gives $`2^{-124.7}`$ at $`Q_{\rm kg} = 1`$. On each $`\mathsf{sid}`$ a party sends a new ciphertext to each honest peer. So if each committee has two honest parties, $`Q_{\rm kg}`$ may be taken at most $`Q_{\rm ct}`$, and $`2^{38}`$ gives $`2^{-86.7}`$.<sup>[computed](../code/calc/terms/graupel.py)</sup> The factor counts honest candidates only, and is 1 if the adversary names ahead a party that it will not hit, an uploader in form A. Form B has 35 rounds, and each party sends at most $`64T`$ bytes more.

The proof splits the role of $`i_0`$ in two. The good party $`g`$ hides the values of the MPC and fixes one chain of digests. An honest uploader $`u`$ hides the secrets under its masks and errors. If $`g`$ uploads, as always in form A, then $`u = g`$. Otherwise $`u`$ is the least honest uploader, and it may be hit.

**Table 3.** The messages of an honest party $`i \ne g`$ on the $`\mathsf{sid}`$ of $`g`$. *Known* means a function of messages and of values that the proof hands to the adversary.

| Round | Message | A function of | Leaves under | What a second branch shows |
|-|-|-|-|-|
| 0 | nonce | $`\mathsf{hk}_i`$, string, task | nothing | the same bytes, or independent ones |
| 1 | upload, commitments to tosses, ML-KEM ciphertexts | $`i`$, $`\mathsf{sid}`$ | nothing | the same bytes |
| 2 to 22 | the engine's steps, openings and own checks | engine draws on $`\mathsf{sid}`$, the digest, hidden slots | pads on the digest; echoes at the tosses | at most its engine draws, which are known |
| 23 | shares less masks | engine shares; masks on $`\mathsf{sid}`$ | the pad on the digest, after the last echo of the engine | one digest; other hidden slots move it by a known term |
| 23a, 25a | tags | pair keys, the digest | nothing | tags on a digest that $`g`$ does not hold |
| 24 | rows and $`\mathbf{t}^{(i)}`$ | masks; errors on the digest; $`\omega_1`$ | A: nothing. B: an echo | A: its masks and errors, which are known. B: the same bytes |
| 24 | dealt points | its masks; streams on the digest | streams and Encrypt, on the digest | another key with a corrupt peer moves the polynomial by a known one |
| 25, 27, 29 | shares of coins | engine shares | pads | known |
| 26 | projections; the check of widths | errors, masks, $`\omega_2`$ | A: nothing. B: an echo | as in round 24 |
| 26, 28 | shares for K2, K3; digit sums | engine shares, public weights | pads | known |
| 29 | the list | its points, $`\omega_3`$ | the echo of round 28 | one $`\omega_3`$; shifted points move it by a known term |
| 30, 31 | commitment to the check share; opening | the digest and the share | echoes | known |
| 32 | the record; tags | handle, points, pair keys | | a second record, with a coin key of its own |

*Game 1 (channels).* We follow Lemmas 1 to 3 of [unaided Moulin](moulin-unaided.md#4-channels-games-1-and-2), at the printed cost $`\mathsf{Chan}`$. The first use of $`\mathsf{PRF}`$ makes the function under each $`\mathsf{hk}_i`$ random. Distinct pairs of string and task give independent nonces, and the game aborts if two are equal. So $`\mathsf{sid}`$ fixes the string of each honest party that holds it, and its keys of coins belong to the pair $`(i, \mathsf{sid})`$. The second use makes the streams random functions of their inputs, and a stream that is read again gives the same bytes. It also covers one coin key for each record, so up to $`Q_{\rm run}`$ such keys, at the price named after Lemma B. Distinct records differ in the handle or in the hash, so from here the game looks up a coin key by the record and computes no hash of it.

The seed of an encapsulation is a function of sender, $`\mathsf{sid}`$ and receiver, so copies repeat their ciphertexts. The hybrid runs over the $`Q_{\rm ct}`$ distinct ones, and its oracle decapsulates all others. The origin of a pair key holds the party's own ciphertext, which fixes $`\mathsf{sid}`$ at its end. The third use stands. A copy that takes another ciphertext at the place of an honest peer makes a new origin. So the fourth use has up to $`255Q_{\rm run}`$ keys, and up to $`Q_{\rm run}`$ of them meet one input, [as for unaided Moulin](resets-moulin-unaided.md#2-the-theorem). The price is that named after Lemma B. A longer coin key does not remove it, and [the rule on keys of 64 bytes](graupel-long-keys.md#3-the-theorem), which lengthens pair keys too, does.<sup>proof</sup> The game then refuses each tag under these keys that no process of its honest sender has sent. The reduction for the fifth use does not hold the stored keys of honest pairs. By the fact on paths below the handle fixes them, so it looks up a coin key by the handle, the share and the keys toward corrupt parties.

A history takes at most 255 ciphertexts, and a history or an offer tests at most 255 unsent tags before a failure ends it. So the small terms stay under $`255Q_{\rm run}(Q_{\rm ct} + 1)2^{-256} + 2^{-179} \lt 2^{-146}`$. At each input of a commitment the pad is read from $`\Gamma_{\rm com}`$, at $`Q_h^22^{-513}`$. One fact on paths remains: a process that passes an echo holds, for each honest sender, a key and a digest on which a process of that sender made its tag.

*Game 2 (the target).* Fix a committee, a party $`g`$ that the budget allows, and a number within the cap. Number the values of $`\mathsf{sid}`$ that processes of $`g`$ hold, in order of time. Count a win only under a key that some honest process stored on the $`\mathsf{sid}`$ with this number, and abort when the histories of $`g`$ there branch. If $`g`$ does not upload, count no win on a $`\mathsf{sid}`$ of form A. A store follows tags of all honest parties, so its good party holds its $`\mathsf{sid}`$, and a union bound gives the factor $`n_{\rm g}Q_{\rm kg}`$. The processes of $`g`$ on this $`\mathsf{sid}`$ are now one run.

Before the first query write trapdoors at all positions but that of $`g`$. The bound $`\mathsf{Trap}`$ and its cap on length already count 127 positions. Make the four commitments of this run ideal, at $`5Q_h2^{-512} \lt 2^{-329}`$: a query meets a secret input, or another input gives the first half of one of them. All other commitments are read by $`\Gamma_{\rm com}`$. Other sessions share only oracles and the reference string with the target, and keep their real code.

Now hand the adversary, as oracles, all coins of the other honest parties on this $`\mathsf{sid}`$, their keys toward corrupt parties and all streams of honest pairs, with these exceptions. The seeds of encapsulations, tags that have not left, the streams of points from $`u`$ to honest parties, stored pair keys and coin keys stay hidden. If $`u \ne g`$, so do the masks and errors of $`u`$ and the pad of the pair $`(g, u)`$ in round 23.

**Lemma C (what the others show).** Leave aside ML-KEM ciphertexts and tags, which read no share, mask or error. Each other message and verdict of an honest process on this $`\mathsf{sid}`$ outside the run of $`g`$ is known, but for the lists of round 29 and, if $`u \ne g`$, the fields of $`u`$ in rounds 23, 24 and 26 and its test of widths, which read its masks and errors. Each of these follows a tag of $`g`$ (the last echo of the engine, 23a, 25a or 28) and reads no later common part but an empty one. Two of them above one tagged digest differ by a known term. An honest store follows the tags of $`g`$ in rounds 28, 30 and 31, and there is one handle.

*Proof.* Read Table 3. A list follows the echo of round 28, which holds a tag of $`g`$ and one of $`u`$. So the process holds their digest and keys, and $`u`$ has dealt. The process read the stream of $`(u, i)`$ on that digest, so its point is that of $`u`$ plus the change that the coordinator made, and the list is linear in it. For $`i = u`$ the point is its own.

Round 23 follows the last echo of the engine. If $`u \ne g`$ the form is B at each honest process on this $`\mathsf{sid}`$, which hashes the task. So rounds 24 and 26 follow the new echoes, and each of these holds a tag of $`g`$ on the digest after the reply with $`\omega_1`$ or $`\omega_2`$. On one digest the masks are fixed by $`\mathsf{sid}`$ and the errors by the digest. Hidden slots enter linearly. Another key with a corrupt follower adds a known multiple of a Lagrange polynomial to the dealing. Last, C5 admits one list of openings in round 31 for the commitments that $`g`$ tagged. $`\square`$

*Free fields.* A string enters only inputs under $`\mathsf{hk}_i`$ or a coin key. An earlier store gives back keys and records that an honest process wrote, which Lemma B bears, and no game reads the note, a binding, whether a consent is spent, an order number or the test that no share stands. A consent counts for good once given, as an approval does, since an earlier store brings it back. An order to abandon sends nothing, enters no view and leaves its attempts used, so Lemma A bears it. At $`g`$, false replies are those that the printed proof bears. At another process a false common part moves the digest off the run of $`g`$, and a false private part is one of Lemma C.

*Game 3 (the engine).* Apply Theorem C with $`g`$ as the only honest party, to the adversary that is made of the real one, all honest processes outside the run of $`g`$ (those of $`g`$ on other values of $`\mathsf{sid}`$ too) and the random functions of Game 1, less the coins of this run other than its ML-KEM seeds. In the game of that theorem $`g`$ gets its pair keys by ML-KEM and draws a new nonce. Its proof reads pair keys only as functions, at tags and pads, and with one run it needs no new nonce. So it also holds when the adversary supplies these functions and the nonce. The program has no private output, so no threshold enters. Facts (F1), (F2) and (F4) of that theorem ask nothing of one honest party with one run, and Game 2 gives (F3) and (F5). Its simulator reads pair keys only at the engine's pads, so the hidden values stay unread. The printed Lemma 1 holds at the pass of $`g`$. Between its last tag and this pass no step reads a share of $`g`$.

*Game 4 (coins and forms).* The aborts now watch the run of $`g`$ alone, so false coins on other branches end nothing. If $`u \ne g`$ the game shows, at the pass of $`g`$, the sum of the unpadded messages of $`g`$ and $`u`$ in round 23, which is the shares of $`g`$ less the integers of $`u`$, up to known terms. This can only help the adversary, and the hidden pad makes the two messages uniform with this sum. From here the printed $`i_0`$ is the pair of the MPC shares of $`g`$ and the integers of $`u`$. In Lemma 2 the keys are the shares of $`g`$. All other check shares are fixed by the list that $`g`$ holds after round 30, and by Lemma C each store passes K6 on this list.

*Game 5 (checks).* Items (i) to (iv) speak of the replies to $`g`$, which passed K1 to K4 before its tag of round 30. Each store holds the table, $`\mathbf{t}`$ and handle of that digest. Item (v) is left out: no later step reads it, and section 5 shows that it fails under copies. The corrupt parties see at most $`T - 1`$ points of the dealing of $`u`$, up to known terms. So each record of an honest party holds $`\Phi_0(i)\mathsf{ok}`$ plus a key-free vector, which the game forms from known values and the free coefficients of this dealing. Two records of a party are equal exactly if these vectors and their keys are, so the game finds the coin key of a record with no share.

*Games 6 to 8.* These change only draws of $`i_0`$ after round 22. The game makes them all at the pass of $`g`$, in the printed order. The matrices $`\Pi`$ and $`\mathbf{V}`$ follow from the coins that Game 4 drew at the start, and by Lemma C each message that reads these draws uses these coins. So each hint is formed once, and Lemmas 5 to 7 stand. The adversary $`\mathcal{B}`$ names the table, the move and the handle at the first store, and one vector $`\mathsf{kn}`$ for each record when it is written, as Lemma B allows. $`\blacksquare`$

Form A requires a good uploader. The rows and parts of $`\mathbf{t}`$ in round 24 and the projections in round 26 go out unpadded and do not follow an echo. When every honest uploader is copied, the true $`\omega_1`$ and a false one reveal an uploader's mask on $`\mathbf{s}`$, while the first run nevertheless stores ([the attacks](../security/randomness-moulin-unaided-graupel.md#graupel)).<sup>[measured](../code/calc/security/randomness-graupel-keygen.py)</sup> In a toy instance with an ideal engine, plays that follow every rule of form A recover $`\mathbf{s}_1`$ in 3 of 3, and all parties store with a mark.<sup>[measured](../code/calc/variants/graupel_echoes_inputs.py)</sup>

The guarantee of true shares does not extend to copies. A run at 2 of 3 with two good parties shows that a copied party can store a false share without detection.<sup>[measured](../code/calc/security/randomness-graupel-keygen.py)</sup> A mark, and therefore a key file, continues to show that some process of each honest party stored a record under the group key. That process, however, may be a copy on a disk that is lost later.

## 7. Resharing

An honest new party $`g`$ is *good* for $`\mathit{rid}`$ if its processes that hold $`\mathit{rid}`$ take one list in step 4. The budget asks for a good new party on each $`\mathit{rid}`$ on which an honest new party lists. No old party has to be good. Each place draws its ML-KEM key, and a new place its $`\mathsf{hk}_i`$, from a sound source, and a place whose draw is known or repeats counts as corrupt.

**Theorem 3.** Theorem 2 holds with resharings as in the printed Theorem 3(a), within this budget. $`Q_{\rm rs}`$ counts the values of $`\mathit{rid}`$ on which an honest party lists, and no term is added. For a dealt key, Theorem 1 holds in the same way, with $`\mathsf{Chan}`$ for $`\mathsf{Adv}_{\rm cr} + \mathsf{Adv}_{\rm prf}`$.<sup>proof, on the printed proof</sup>

*Proof.* Game 1 is as above, with nonces and encapsulations as functions of the party's key of coins, its string and $`\mathit{tid}`$. So one pair key can serve several values of $`\mathit{rid}`$, and each tag, stream and stored key names $`\mathit{rid}`$. Each party finds its own nonce in $`\mathit{rid}`$, so $`\mathit{rid}`$ fixes its string and, at an old party, its record. A dealer passes a tag of each honest new party on $`\mathit{rid}`$, so all its processes that deal there hold one key with that party. They draw the same blinds, and their polynomials differ by known ones, as in Lemma C. An honest list follows a tag of $`g`$ on $`\mathit{rid}`$ and the view. So all honest lists under $`\mathit{rid}`$ read one set of weights, and the game aborts, for free, before a list on a second view.

The printed argument fixes the point that $`i`$ takes from dealer $`j`$ at the first read of their stream. A later process of $`i`$ or $`j`$ reads the same stream, so what it holds or sends is the first value plus a known term. A stream under a key that no dealing process holds is uniform. So each message of a dealer is key-free, each list is the printed one plus a known term, and each $`\mathit{rid}`$ pays one shift of the blinds, on ideal Gaussians ([Corollary 1 on chains](graupel-dealer.md#blinds-of-a-resharing)). A handle fixes $`\mathit{rid}`$, and with it the request and the keys of honest pairs. Each new record has the form of Lemma B and a coin key of its own. $`\square`$

The printed cap is $`Q_{\rm rs} \le 2^{22}`$, and copies can pass it within the budget: copies after step 1 that take another list of nonces hold another $`\mathit{rid}`$. The cap is not needed here. The proof reads $`Q_{\rm rs}`$ only in the shifts of the blinds, at $`2^{-68.87}`$ for each $`\mathit{rid}`$ at order 8,192, and in their chains, at $`2^{-92.8}`$ for each. These sums fit into $`F_1`$ up to $`Q_{\rm rs} = 2^{56}`$. A history holds one $`\mathit{rid}`$, so $`Q_{\rm rs} \le Q_{\rm run} \le 2^{64}`$, and there the theorem holds with $`\ln F_1 = 2^{-4.12}`$, which costs 0.05 bit more.<sup>proof, [computed](../code/calc/terms/graupel.py)</sup>

This case also requires the budget. Should every honest new party be copied before step 4, then beside one corrupt new party they can be led to list under many sets of weights on one set of blinds. The lists then provide exact equations on the errors of the zero rows. With real parameters, 40 of 40 such equations hold, and $`n/40`$ additional lists reveal the key on two smaller rings.<sup>[measured](../code/calc/security/attacks-graupel-reshare-lists.py)</sup> In a toy instance that follows every rule, a single false list recovers $`\mathbf{s}_1`$ in 2 of 2 plays.<sup>[measured](../code/calc/variants/graupel_echoes_inputs.py)</sup> For true sizes, counting equations yields 384 false lists.<sup>[computed](../code/calc/variants/graupel_echoes_inputs.py)</sup> Restoring a disk also restores an erased share. Against static corruption this is harmless, but it negates [the rule on old shares](adaptive-mobile.md).

## 8. Traps, limits and open points

[The general analysis](../security/randomness.md#4-compiler) catalogues the pitfalls that protocols face under copies. Table 4 indicates where each is handled in the proofs above.

**Table 4.** The traps.

| Trap | Here |
|-|-|
| fresh coins in later rounds | none is drawn; noise on a view that is not agreed never shows (Lemma 1′, Game 4) |
| draws with no label | each purpose has its own; in signing the coin opener is the only draw that is published before a gate opens |
| an abort in the clear | in signing each verdict and length reads public values or tests a guess (Table 1); the own checks of key generation give one verdict at $`g`$ and on the integers of $`u`$, and read known values elsewhere |
| a disclosure with no echo | openers of $`\mathbf{w}`$ leave under the gate, and unlock strings under the pad of the lock; gate values serve one view |
| a party that leaves early | each session needs all signers of its batch, so the good signer pads each round up to R3 |
| tags identify no cheater | these forms name nobody |
| later corruption | see below |

Without a good signer, one repeat or one copy [is enough to recover the key](../security/randomness-moulin-unaided-graupel.md#graupel): one copy of the sole honest signer yields $`\mathbf{s}_1`$ in 2 of 2 plays, through the test and the lock.<sup>[measured](../code/calc/variants/graupel_echoes_inputs.py)</sup> When $`\lvert S\rvert = T`$ and $`T - 1`$ signers are corrupt, the budget leaves room for no hit. The coordinator picks tasks and lists, which is why copies that can still run and sources that can still repeat are counted together.

The proofs use the gate. Without it, two signers open on two messages, after which a later copy completes either view. For that case we know of no attack and have no proof.

The processes of any one party must all run the same program. Under the specification, a sampler may move its centre by up to 2 fine steps. If two programs of a party differ on this point, they send values that differ under the same pad and the same noise, with probability under $`2^{-41}`$ per value ([section 10 of the specification](../specs/graupel.md#10-samplers)), and that difference depends on the share. A party of this kind is counted as corrupt ([Theorem 1 there](../security/randomness.md#3-model)).

For quantum queries, Theorems 1 to 3 hold with their factors. The gate keys need an extra root, which loses 2 bits in the small terms next to the PRF's, and that term grows with records and keys.<sup>[proof](resets-lift-graupel.md#3-a-fixed-corrupt-set)</sup>

When corruption comes later and the good party of each session never falls, the factors of [the adaptive proof](adaptive-graupel.md) hold in form A in the presence of copies, for both classical and quantum queries. When there is a dealer, its bounds also hold, and no new term is visible.<sup>[proof](resets-lift-graupel.md#4-falls-with-a-dealer)</sup> Without a dealer, the terms for 32-byte keys grow with records, keys and places,<sup>[proof](resets-lift-graupel.md#5-falls-with-no-dealer)</sup> unless the keys are 64 bytes long.<sup>[proof](graupel-long-keys.md#3-the-theorem)</sup> If the good signer falls at a later point, its pair keys open the recorded branches, and [a lock secret follows from four recorded answers](resets-lift-graupel.md#6-a-good-signer-that-falls-later).<sup>[measured](../code/calc/security/adaptive-graupel-later-falls.py)</sup>

[Graupel with disputes](../ideas/test-hidden/graupel-cheaters.md) fixes noise ahead of the view, and [robust Graupel](../ideas/test-hidden/graupel-robust.md) goes on without some signers. The theorems cover neither.

No count is kept of blocks, attempts or histories. Copies make these harder to bound. The model excludes timing and faults.

Lean proves Theorem 1 of this file, in the coarser form that section 3 describes, but none of the other results.

The argument reuses [the static proof](graupel.md), [the proof for key generation](graupel-keygen.md), the channel lemmas of [unaided Moulin](moulin-unaided.md#4-channels-games-1-and-2) and [Theorem C](moulin-unaided-engine.md#1-setting-and-statement) of its engine.

## 9. Attacks when a rule is dropped

Table B takes the rules of this file one at a time and sets out what a lying coordinator gains, with or without cheaters, when that rule is dropped. The last row holds the result of an honest run with the rule of that row dropped. We count an attack on the key only if all parties stored this key with a mark and the adversary computed $`\mathbf{s}_1`$.

The plays use a toy and range from 2 of 3 to 7 of 10. In the toy, the engine, ML-KEM, the evaluation of a block and the product by a lock secret are all ideal. The opening key has 16 values, on a table shaped as in smooth Graupel. No rounding is applied to $`\mathbf{w}`$, and the toy never assembles a stock signature. The value of R2, the test, the lock and the log operate on messages. Over 108 plays the script runs 41 cases, which the table arranges by rule. Under all rules each case fails, while with the rule of its row dropped it succeeds; 12 honest runs complete.<sup>[measured](../code/calc/variants/graupel_echoes_inputs.py)</sup>

**Table B.** Attacks by the rule that is dropped.

| Rule dropped | Move | Result |
|-|-|-|
| a sound ML-KEM key | a stand-in tags for the good party toward second processes of the others; stand-ins take $`T'`$ new places | the key, in 3 of 3 and 2 of 2 plays |
| a sound $`\mathsf{hk}_i`$ at the honest uploaders; a secret key under the draws of key generation or of a resharing | known strings give masks in key generation, or pair keys in a resharing, with no copy | the key |
| a secret key under the draws of a batch | known strings give noise, openers and unlock strings, not the nonce, which comes from the block. Rejected responses show, and one rejected attempt gives a lock secret on the toy. With nobody corrupt, plain least squares needs about $`2^{28}`$ responses<sup>[estimated](../code/calc/variants/graupel_echoes_inputs.py)</sup> (5,000 on narrow nonces, played in the same script). Beside $`T - 1`$ cheaters and two honest signers, the rounding of known noise gives $`\mathbf{s}_1`$ in 77 to 85 responses at 7 of 10 and 17 of 25, on the true moduli and sampler with the ring cut to degree 256, and nothing at 3 of 5 | the key at 7 of 10 and 17 of 25<sup>[measured](../code/calc/security/randomness-graupel-known-draws.py)</sup> |
| a sound $`\mathsf{hk}_i`$ at new places | with the strings of the new places known, copies before step 4 get the good party's tag on other weights; one false list serves on the toy, 384 at true sizes by a count of equations | the key, in 2 of 2 plays |
| both draws sound, at $`T'`$ new places | the strings of these places are known; the network only listens, and nobody is corrupt | the key, in 2 of 2 plays |
| verdicts from the log | a replay beside $`T - 1`$ cheaters, after a lapsed or late approval, on a record with no mark or beside a key file, answers a second challenge. A late approval does so where the framing of the host names the session; where it names the step alone, the logged $`v'`$ keeps the lock shut and only a second value of $`v`$ shows under one mask | the key, in 2 of 2 plays for each case |
| orders to abandon in the log; the write before the step; request and verdict in one act; the checksum, and its cover of all entries; the count; no log from an earlier store | the same, after a timer, a crash, zeros at a verdict, an entry replaced by a copy of the next one or two entries swapped, a lost tail, or a restored disk. The crash comes while the entry of R1, or its verdict, is still unwritten after R3 has left, and a missing verdict reads as no. A write one step late gives no second challenge, and R3 is then answered again on other values of $`v'`$ ([what further answers give](resets-lift-graupel.md#6-a-good-signer-that-falls-later)) | the key, in each play: 2 for each part, 4 for the cover of all entries |
| one log for a start; earlier processes end; no other input in a replay | the same, after a rebuild and a fall back on the first log, beside a second process, or with a live request in the replay. A timer in the replay does the same, with two orders in 2 of 2 plays, only at a host that logs a request before it tests the order, and nothing at one that drops it first | the key, in each play: 2 for one log, 4 for earlier processes, 2 for a live request |
| the form from the operator; one party that was never given form A | a run in form A, where all parties but one that does not upload are copied | the key, in 3 of 3 plays for each part |
| the form in the task | second processes are told form A, on their old strings | the key, in 3 of 3 plays |
| $`\mathsf{sid}`$ in the keys of coins; $`\mathit{rid}`$ in the blinds | the strings of uploaders or dealers serve further runs: one further run for uploaders; for dealers one on the toy and 384 at true sizes by a count of equations | the key, in 3 of 3 and 2 of 2 plays |
| in round 23a: the test; tags of all parties; the digest after the reply; round 24 after the test | copies take a false $`\omega_1`$ and send their parts of $`\mathbf{t}`$ under a second matrix | the key, in 3 of 3 plays for each of the four parts |
| in round 25a: the same four | copies take a false $`\omega_2`$, and the projections give the mask on $`\mathsf{ok}`$: eleven groups read this mask alone modulo $`q_{29}`$, and three copies give enough for linear algebra, six equations on 16 values each on the toy and 5,632 on 15,360 at true sizes, while two leave the linear system short | the key, in 3 of 3 plays for each of the four parts |
| the empty reply in each digest; one digest for points at both ends | none | nothing is stored, in 3 of 3 and 6 of 6 honest runs |

Section 5 discusses the rule on the coin key. The code implements form A without copies, except for the duties it leaves to its caller.
