# Wider Rime against quantum queries, with no database

[Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates) bounds forgery on a ramp, and [with group estimates](rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state) on the four specified rows, by solvers with no quantum database of the oracle's calls. The pad that each part of the key travels under makes this possible. This file works out what the pad saves and then turns to two other ways of doing without the database. The model, the counts and the numbered steps are those of Theorem QW, and sections 1 to 5 of [the quantum lift](quantum-lift.md) are put to use.

Corruption is static, the random oracle answers quantum queries, and key generation has no dealer. The specification adopts a padded opening. Round 5 carries each party's commitment and, under a pad, its two masked values. Round 7 carries only the 32 bytes that open both. This brings each part of the key forward into round 5 without adding a byte or a round, and the solver for SelfTargetMSIS (ST) can see the corrupt parts before the honest ones open and make the total equal to its own $`\mathbf{t}`$. This one step of Theorem QW then ends at ST with a pointwise solver, and its ending at stock ML-DSA stays (Theorem 1). This step does not serve a *bare commitment*, by which we mean the digest of a party's place, view, part and 32 fresh bytes, sent without any padded value. A digest of 64 bytes has no room for an opening of 8 kB: the solver would have to record every query. There are two other forms that avoid that record. With opened points the honest parties alone fix the key, if $`N - f \ge T`$ for the bound $`f`$ on corrupt parties (Theorem 2). For a bare commitment, the solver can run the toss of the key forward, read the openings, rewind it and toss again (Theorem 3). This leads to ST as well, but with the norm bound loosened from 724,481 to 762,000. That is rung 3 of our ladder, a problem of ML-DSA-65's kind at parameters other than the standard's. Section 5 puts a figure on the database itself.

| | protocol | the solver for ST | margin at depth $`2^{40}`$; $`2^{64}`$ | evidence |
|-|-|-|-|-|
| Theorems QW and 1 | padded opening, as specified | pointwise | −0.7; −2.8 | proof |
| Theorem 2 | opened points | pointwise | −0.7; −2.8 | proof |
| step 11′ of Theorem QW | bare commitment | holds a database | −0.7; −2.8 if it is free | proof |
| Theorem 3 | bare commitment | rewinds one round, and ends at the bound 762,000 | −2.8; −16.8, or −2.6; −5.5 with a time-out of an hour | proof, for honest loops with bounds; attackers that are circuits in that round; the time-out needs clocks that the game lacks |
| Lemma 4 | bare commitment | database under quantum addresses | −0.7 to −2.3; −2.8 to −3.0, or −2.5 to −7.5; −3.0 to −5.8 at a lower price of ST | proof; gates estimated, and charged to the lattice price alone by [the premise on searches](counted-premises.md#5-searches-and-calls) |
| section 5 | bare commitment | database in a circuit | −19 to −31; −41 to −53 at the rate of the margins, and no better than −9; −31 in a class of simulators | [proof](quantum-database.md#7-what-a-solver-pays) and estimated for the rate; [proof](extraction-cost.md#4-trees-and-openings) for the class |

**Table 1.** The results for the ramp at 17 of 25 with one run of key generation. Margins are in bits beside a stock key, and Table 2 gives their premises. With group estimates Theorem QW, its step 11′ and Theorems 1 to 3 hold on the four specified rows, under the same premises and with the core and the term for short streams of that form, by Theorem 2 (a) of [the file on group estimates](rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state),<sup>[proof](rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state)</sup> and Table 2 gives their margins at 3 of 25.<sup>[estimated](../code/calc/security/rime-wider-quantum.py)</sup>

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. What is kept

Counts and *steps 1 to 11* are those of Theorem QW, *classical* means [the proof on the ramp](rime-wider.md), and $`\delta_0 = 2^{-512}`$. Sections 2 and 5 define their own letters, and sections 4, 6 and 7 keep those of sections 3 and 4. Steps 1 to 10 hold no database, whichever way a party commits. They end in a game $`\mathsf{G}^\ast`$ for one numbered view, the *target*, in which $`\mathbf{t}_h`$ is uniform and independent of $`\pmb{\phi}_h`$ and all else. For the released win this is the game $`\mathsf{X}''`$ with no stop on $`\mathbf{A}`$. With a bare commitment, step 11′ there bounds a win in $`\mathsf{G}^\ast`$ by $`\mathsf{ST}^+`$, and each theorem below replaces this one term. The key is $`\mathbf{t} = \mathbf{t}_h + \Delta(\pmb{\phi}_h, \mathsf{op})`$, for the list op of the masked values of corrupt parties and a function $`\Delta`$ that the game knows. Corruption is static and no dealer takes part. For Theorems 2 and 3, the hash functions of ML-DSA-87 and ML-KEM-1024 are fixed functions: [the theorem on shared oracles](rime-carried.md#5-limits) does not carry these two.

Tables A and B follow [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They list the steps of key generation that a form adds or changes, and the *base* is [section 6 of the specification](../specs/rime-wider.md#6-key-generation) on its sections 2 to 5 and 10, with the duties of its section 8 and the cap on runs of its section 9, without Deal and bound sessions. Rounds, steps and tests keep their numbers there, and signing is as specified. The padded opening is the base itself. Sections 3, 5 and 6 are on games and solvers, and have no steps of a party.

## 2. Two forms with nothing to extract

The padded opening is specified and implemented. Opened points, the other form in this section, are neither.

### A padded opening

In [round 5](../specs/rime-wider.md#6-key-generation) a party draws 32 bytes sd from its run string and view_4. It sends com = H("contribution", [did, view_4, $`i`$, sd]) and its two masked values xor H("contribution-pad", [did, view_4, $`i`$, sd]). In round 7 it sends sd, and (V5) tests com, takes the pad off and tests the range. The record hashes the masked values and sd of each party. Beside a bare commitment no byte and no round is added: 7,936 bytes move from round 7 to round 5, or 4,416 with group estimates. This is how Rime sends its images, and rule (W2) of [Pingo](pingo-quantum.md#6-with-no-database).

**Theorem 1.** With the padded opening, classical Theorems 1 and 2 have the terms that they have with a bare commitment, and Theorem QW has $`\mathsf{Adv}_{\rm ST}`$ where a bare commitment has $`\mathsf{ST}^+`$, also with its ending at stock ML-DSA. All solvers are pointwise.<sup>proof</sup>

*Proof. Classical queries.* In Lemma 7(a) the preimage of a corrupt com gives sd, so the game reads the pad and the masked values. An honest entry is a uniform digest and a uniform string until sd opens, since sd is an output at an input that holds the secret of the run, and Game 2 aborts at a query that holds either. The game sets the pad at the opening. A corrupt entry may copy an honest string, but its com names its own place, so its masked values are that uniform string plus a pad that the game reads. Parts (b) and (c) follow as printed.

*Quantum queries.* These are steps 6, 7, 8 and 11 of Theorem QW. One cell holds com as its digest and the pad as its rest, and a query reads one such cell, so the price $`x`$ of hiding and of Small range is that of the coins and of signing. By [Lemma 1(a) of the lift](resets-lift-rime.md#3-steps-on-the-oracles-taken-once) the game reads op off view_5. $`\square`$

### Opened points

Let $`N - f \ge T`$ for the bound $`f`$ of the row, as on all printed rows of the ramp and of group estimates. Then each piece has an honest holder, and the honest parties can fix the key. We use the share conversion of [Cramer, Damgård and Ishai, 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf) (sections 3.1 and 4). Party $`i`$ has a point $`\alpha_i`$. For images it is $`i`$ in $`\mathbb{Z}_q`$. For fractions it lies in the Galois ring $`\mathbb{Z}_{2^{10}}[y]/(y^5 + y^2 + 1)`$, with bit $`k`$ of $`i`$ as the coordinate of $`y^k`$. So the points and their differences are units for $`N \le 31`$. Let $`\lambda_U`$ have degree $`T - 1`$, the value 1 at 0 and zeros at the points of $`U`$, the parties that do not hold $`\mathbf{s}_U`$.

On the ramp each set $`U'`$ of $`T - 2`$ parties has a seed too, held by the parties outside it, which gives a *mask* $`\mathbf{r}_{U'}`$. Rounds 2 to 4 deal and compare these seeds like those of pieces. One round replaces rounds 5 to 7. In it party $`i`$ sends, for images and for fractions, the value at $`\alpha_i`$ of

```math
\Phi(X) = \sum_U \mathsf{val}(\mathbf{s}_U)\, \lambda_U(X) + X \sum_{U'} \mathbf{r}_{U'} \prod_{j \in U'} (X - \alpha_j) ,
```

where val is the image or the fraction. It holds every term that does not vanish there. All test that the $`N`$ values lie on one polynomial of degree below $`T`$, and read the key from its value at 0. With group estimates the second sum and the fractions drop out.

| | Step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| 1 | each role | description, form | trusted | agreed together, on the channel of the base; no request, certificate or claim names the form, and a seed serves one form, as it serves one description, so a host stores the form with both |
| 2 | | did | formed | under a label of its own, which names the form, so CheckRecord refuses a certificate from other rounds |
| 3 | round 1 | row, enrolments | as the base | (V1), which also refuses a row with $`N - f \lt T`$, or a ramp with $`N \gt 31`$ |
| 4 | | ring, points, sets $`U'`$, places | formed | from the row, alike in all builds, and never from a message or from another input of the caller. A ramp has all holder sets of $`N - T + 2`$ parties, in the order of step 1 of Holders, at places after those of the pieces, from the next number on |
| 5 | | 32 bytes, draws | as the base | step 2 also draws the seed at each place of a mask whose least holder is $`i`$, and steps 7 and 9 seal, for each receiver, and digest the seeds of masks after those of pieces, each with its place |
| 6 | rounds 2, 3 | entries | as the base | (V2), on lengths that count the masks |
| 7 | | sealed seeds | free | 32 bytes for each held place that another party deals, from its least holder, under the pad of this place |
| 8 | round 4 | digests | tested | (V2), then (V3) on each seed that $`i`$ holds, of a piece or of a mask, and a failed (V3) ends the run. Digests of other seeds are free |
| 9 | round 5 | coins | as the base | (V2), (V4) and step 13 |
| 10 | | masks | formed | a stream under a label of its own, on the seed, the salt and the place. With a PRF as $`F`$ its key is the seed hashed once more under a label of this use, as in [Table B of the proof on the ramp](rime-wider.md#8-forms-with-no-code-inputs). Disjoint parts, in this order, give five values of 2 bytes modulo $`2^{10}`$ for each coefficient of a fraction, and 1,536 values of 10 bytes modulo $`q`$ for images, so that a mask is uniform in its ring, as those of step 16 are |
| 11 | | own values | formed | from all held seeds, with val as step 15 forms it for one piece; they are the body, signed as round 5 on view_4. The base's duty on builds holds at this round too, and covers ExpandA, images, masks and packing |
| 12 | round 8 | entries of round 5 | tested | (V2): $`N`$ bodies of 22,016 bytes, or 4,416 with group estimates, each signed on the own view_4, and the own body unchanged. A failure leaves the run as it was |
| 13 | | values | tested | images lie below $`q`$; all $`N`$ values lie on one polynomial of degree below $`T`$, for images over $`\mathbb{Z}_q`$ and for fractions over the ring, in each coefficient and on all five coordinates. A failure ends the run |
| 14 | | $`\pmb{\phi}`$, $`\mathbf{t}`$, record | formed | the coordinate of $`y^0`$ of the fractions at 0; step 21 on the images at 0; the digest of each body under opening. The rest is steps 22 and 23 |
| 15 | | seeds of masks, masks, val of a piece | formed | the seeds enter no key of a group, own key or Load. All three and each partial sum are never shown, also after round 5, are formed in constant time, and end with the run |
| 16 | last delivery, drop, restart, coordinator | all | as the base | no run comes back; the host's time covers the Load of the slowest party; the coordinator tests lengths; the group publishes the key only after all $`N`$ parties have reported a share under one gid, on the channel that they trust, since one withheld delivery leaves $`T - 1`$ honest shares where $`N - f = T`$ |
| 17 | CheckRecord | record, certificate | as the base | under the did of rows 1 and 2 |
| 18 | naming, by a party after row 13 or by a judge | keys, $`T`$, $`f`$, points | formed | by rows 1 to 4 |
| 19 | | view | free | 64 bytes; a party takes its view_4 |
| 20 | | entries | tested | $`N`$ bodies as in row 12, each signed as round 5 on this one view |
| 21 | | names | formed | the senders of values out of range; else, only if $`N \ge T + 2f`$ for the bound $`f`$ of the row, the places that miss the polynomials of degree below $`T`$ on which $`N - f`$ places lie; else nobody. A judge keeps no state and answers each claim |

**Table A.** Opened points, at party $`i`$ unless a row names another role. Each entry goes to all, so no string in Tables A and B names a receiver.

**Theorem 2.** Let $`N - f \ge T`$. With opened points, classical Theorems 1 and 2 hold with the hidden seeds of the sets $`U'`$ counted in $`n_{\rm hid}`$ and $`n_F`$, and Theorem QW holds as printed. Short of a forged signature or a collision, a certified key is the image of the integer part of the sum of all pieces, as their honest holders hold them. So once all honest parties hold their shares (row 16), no cheater can [spoil it unseen or keep a veto](../specs/rime-wider.md#9-limits).<sup>proof; [computed on toys](../code/calc/security/rime-wider-quantum.py)</sup>

*Proof.* An honest party sends its value after the entries of round 4 verify on its view_3. So all honest runs on the target hold one view_3 and have passed (V3), and all honest holders of a seed agree. By (V4) and the stop at equal digests they hold one salt, and by rows 4, 10 and 11 one list of points and one value for each term. Hence the honest values lie on $`\Phi`$. There are $`T`$ of them at least, so a list that passes the test is the list of values of $`\Phi`$. This gives Lemma 7(c), with $`\mathbf{K}`$ the sum of the pieces that have a corrupt holder, whose seeds the game reads from honest holders.

It remains to see that the values show $`\Phi(0)`$ alone, and here $`f`$ is $`\lvert C \rvert`$. Given $`\Phi(0)`$ and the seeds that have a corrupt holder, $`\Phi`$ is fixed up to $`X\prod_{j \in C}(X - \alpha_j)`$ times a polynomial of degree below $`T - 1 - f`$. Take $`T - 1 - f`$ honest parties, and the sets $`U'`$ that hold $`C`$ and all of these but one. Their seeds are hidden, and their products are a Lagrange basis of this space. So with these $`\mathbf{r}_{U'}`$ uniform the game draws the honest values from $`\pmb{\phi}`$, $`\mathbf{t}`$ and known pieces. Game 6 pays for fewer masks than before. With group estimates the game knows all pieces but that of $`C^\ast`$, so $`\Phi`$ follows from $`\mathbf{t}`$. For quantum queries, step 5 (iii) hides the new seeds by their places, steps 6 to 8 lose the contributions, step 9 takes $`\mathbf{K}`$ for $`\mathbf{K}_h`$, and step 11 plants $`\mathbf{t}`$ exactly.

*Free fields.* A corrupt dealer may send any seed: the salt comes later, (V3) makes the honest holders agree, and the game reads the seed from them. Digests of seeds that a party does not hold enter its view only. A refusal at (V2) reads public values, and each other failure ends the run. The four other coordinates at 0 need no test, since they are zero on $`\Phi`$. $`\square`$

Opened points take two rounds off. On the ramp they deal $`\binom{N}{T-2}`$ more seeds, 3.3 million at 17 of 25 on top of 2.0 million pieces or the family's 30,000, and the fractions on the wire are five times as long. Each of these seeds has 10 holders, so its seals and digests take 928 bytes, 3.0 GB in all, which go to every party, beside 1.7 GB for all pieces or 25 MB for the family's. A party expands 1.3 million masks of 43,520 bytes, 57 GB of stream in each run.<sup>[computed](../code/calc/terms/rime_wider.py)</sup> For group estimates the form adds neither a seed nor a byte.

A false value ends the run. Values out of range name their senders. If there are none and $`N \ge T + 2f`$ for the bound $`f`$ of the row, decoding names the sender of each false value, and else nobody decodes. No honest party is named, whatever view a claim holds, short of a forged signature or a collision. The honest signers on one view send values of one $`\Phi`$, as in the proof, and a polynomial of degree below $`T`$ on which $`N - f`$ places lie shares $`N - 2f \ge T`$ values with it.<sup>proof</sup> No row of the ramp in the specification has $`N \ge T + 2f`$, so there only the range names anyone.

## 3. Rewinding a window

Fix the tables of a still game, and let $`p`$ be the chance of a win. At a time $`\tau`$ that the history settles, the game draws $`r`$ uniformly from a finite set. The *window* runs from $`\tau`$ to a test O, a bit without which nobody wins. Write the window as a unitary $`\mathsf{U}`$ on a register for $`r`$, on the registers of adversary and game at $`\tau`$, and on fresh qubits. It has fixed widths, keeps each message and each outcome of a measurement in fresh qubits, reads $`r`$ as a control only, and ends by writing O. The *rest* measures $`r`$ and the kept values and plays the game to its end. Let $`\Pi_+`$ project on the uniform state $`\lvert + \rangle`$ for $`r`$ and on 0 in the fresh qubits, let $`\Pi_O`$ project on O $`= 1`$, and for odd $`m`$ let

```math
\mathsf{U}_m = \big(-\mathsf{U}(1 - 2\Pi_+)\mathsf{U}^\dagger(1 - 2\Pi_O)\big)^{(m-1)/2}\,\mathsf{U}, \qquad S_m = \Pi_O \mathsf{U}_m \Pi_+ .
```

This is amplitude amplification with $`m`$ *passes* through the window. *Game* $`\ell`$ takes $`m = 3^\ell`$. At $`\tau`$ it applies $`\mathsf{U}_m`$ and measures O, applies $`\mathsf{U}_m^\dagger`$ and measures $`\Pi_+`$, applies $`\mathsf{U}_m`$ and measures O again, and then runs the rest. It loses at each failed measurement. We call these its three *stages*, and $`p_\ell`$ its chance of a win.

**Lemma 1 (rewinding).** For each $`L \ge 0`$, $`\sqrt{p} \le \frac{4}{3}\sum_{\ell \lt L} 3^{-\ell}\sqrt{p_\ell} + 3^{-L}`$.<sup>proof; [computed on toys](../code/calc/security/rime-wider-quantum.py)</sup>

*Proof.* Write $`S_1 = \sum_j \sin\theta_j \lvert w_j \rangle\langle v_j \rvert`$ by singular values. By Jordan's lemma the two reflections act in planes, one for each $`j`$, and turn each by $`2\theta_j`$. So $`S_m = \sum_j \sin(m\theta_j) \lvert w_j \rangle\langle v_j \rvert`$ ([Brassard et al., 2002](https://arxiv.org/abs/quant-ph/0005055), equation 8, for one plane; [Gilyén et al., 2019](https://arxiv.org/abs/1806.01838), Lemma 9 and Theorem 17, for all singular values), and $`S_mS_m^\dagger S_m`$ has the cubes of these values. From $`\sin\varphi = \frac{4}{3}\sin^3\varphi + \frac{1}{3}\sin 3\varphi`$, used $`L`$ times,

```math
S_1 = \frac{4}{3}\sum_{\ell \lt L} 3^{-\ell}\, S_{3^\ell}S_{3^\ell}^\dagger S_{3^\ell} + 3^{-L} S_{3^L} .
```

Apply both sides to the state at $`\tau`$, then the rest and the projection on a win. The root of a probability is a norm over tables and branches, so the triangle inequality ends the proof. $`\square`$

Game $`\ell`$ is matched to an adversary whose probability of passing O is near $`9^{-\ell}`$. $`3^{\ell+1}`$ passes bring this probability up to a constant, and the weight $`3^{-\ell}`$ in Lemma 1 undoes the gain.

Now let O ask that calls at $`f`$ points, which a kept message names, return marks that are fixed at $`\tau`$. Let these calls go to a table of uniform values of 64 bytes that only queries read, let a mark be a stem with the value, and let the rest begin by making the $`f`$ calls again as logged calls. Let game $`\ell`$ make $`Q_\ell`$ queries in $`D_\ell`$ layers and $`n`$ classical calls, and put $`s_\ell = Q_\ell + n`$ and

```math
\xi_\ell = 16 s_\ell\sqrt{f\delta_0} + 2\big(\pi\sqrt{2D_\ell Q_\ell} + 2\sqrt{2}\,n\big)\sqrt{(s_\ell + f)\delta_0} + 4f\sqrt{\delta_0} .
```

**Lemma 2 (reading the points).** Let a *reading* game $`\ell`$ also measure the points after its first stage, and count a win only if the points of the last stage are the same. Its chance $`p_\ell'`$ has $`\sqrt{p_\ell} \le \sqrt{p_\ell'} + \xi_\ell`$.<sup>proof</sup>

*Proof.* Both games are players of [Theorem 12](quantum-lift.md#59-online-extraction), since to undo a layer is to negate the answers, apply it and negate them again. For the analysis alone, hold the table as a compressed database and extract a point $`\hat{x}_l`$ for each mark at $`\tau`$. By Gentle this moves $`\sqrt{p_\ell}`$ by at most $`8s_\ell\sqrt{f\delta_0}`$. After the first stage project on the messages that name $`\hat{x}`$. Take a player that stops here and makes the $`f`$ calls. For each table the range of $`S_m`$ lies in that of $`S_1`$, so O $`= 1`$ comes from a true pass. Hence the calls return the marks, unless a named cell is empty in the table. So Binding with depth bounds the part that is dropped, but for empty cells, whose weight has a root of at most $`2f\sqrt{\delta_0}`$ by the paragraph on moves after that theorem. Project in the same way after the last stage, since Binding holds for a player that reads $`\hat{x}`$. What is left is the branch of the reading game in which both lists equal $`\hat{x}`$. That game reads no extracted point, so a second use of Gentle leads back to the true table. $`\square`$

## 4. A bare commitment, by rewinding

This section is about the form with a bare commitment, where the openings themselves go out in round 7.

| | Step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| 22 | each role | description, form; did | trusted; formed | rows 1, 2 and 17; each form has a label of its own |
| 23 | round 5 | coins, val | as the base | steps 12 to 16, and val of step 17 |
| 24 | | 32 bytes sd | formed | DrawOn("commit-fresh", view_4); val and sd are secret until round 7 |
| 25 | | body, bare | formed | H("contribution", [did, view_4, $`i`$, val, sd]), on both parts of val |
| 26 | round 6 | entries of round 5 | as the base | (V2), on the lengths of the form |
| 27 | | bodies of the others | free | kept with view_5 |
| 28 | round 7 | echoes | as the base | (V2); the body is val ‖ sd |
| 29 | round 8 | entries of round 7 | as the base | (V2), on these lengths. A failure leaves the run as it was |
| 30 | | openings | tested | (V5) at each place $`j`$, the own too: row 25 on the opening gives the kept digest; the image lies below $`q`$. A failure ends the run |
| 31 | | record | formed | steps 21 to 23, with val ‖ sd as the opening |
| 32 | all other steps and roles | all | as the base | no run comes back at a restart; the host's time and the reports are as in row 16 |
| 33 | for Theorem 3 | loops, runs | trusted | the build gives each loop a fixed bound; a signature that meets it ends the run, and a verification that meets it fails. Its rows in Tables 1 and 2 also ask that the caller admit one run on the description (limit 3) |
| 34 | for the time-out | limit, clock | trusted | from the host of each honest party; no message sets them, and the clock counts while the process is suspended |
| 35 | round 7 | time | formed | one reading before the opening leaves, kept with its run, which no refused request and no other run renews |
| 36 | round 8 | time | formed | a reading after the last byte of each request has come; the run ends if the limit has passed. Once it has taken a request, only the time of the base holds, which the host sets to cover the Load of the slowest party and the last delivery |

**Table B.** A bare commitment, at party $`i`$. A free body does no harm: the game reads its opening from a preimage, and else no run passes row 30. A bare digest names its place, which Lemma 7(a) reads.

In $`\mathsf{G}^\ast`$ any $`h_0 - 1`$ honest openings are uniform and tell nothing on the sums. So draw $`\pmb{\phi}_h`$ and all coins of the game ahead, and let $`\tau`$ be the moment when the last honest run on the target opens, with $`r = \mathbf{t}_h`$. A run *refuses* a request that fails (V2), and stays as it was. It *takes* any other. The window ends at the first request of round 8 that an honest run on the target takes. O says that this request passes (V5), and it fails if no such request comes. None comes before $`\tau`$, since it would lack a signature (step 3). A win needs O, since each honest run on the target must certify, and a run that fails (V5) ends.<sup>[measured on a toy](../code/calc/security/rime-wider-quantum.py)</sup> The points are the inputs of (V5) at corrupt places in this request, which hold op, and the marks are their digests in view_5. By the stop of step 1 all honest runs that certify read the same op.

A classical call of the window is *kept*: its input is copied to fresh qubits, and a query on the copy writes the answer beside it. Let $`\mathsf{U}`$ make $`Q_w`$ queries in $`D_w`$ layers and $`n_w`$ kept calls in $`d_w`$ further layers, and let $`Q_o`$ and $`D_o`$ count the queries outside. Put $`Q_\ell = Q_o + 3^{\ell+1}(Q_w + n_w)`$ and $`D_\ell = D_o + 3^{\ell+1}(D_w + d_w)`$.

The window also holds the requests that are refused before its end, and no step caps their number. The test (V2) reads public values alone, so the adversary could run it itself, and we count it as the adversary's own work. Widths are fixed, so each place where a request may come adds $`N`$ kept calls under entry to $`n_w`$, one layer at most to $`d_w`$, which tests at other runs may share, and $`N`$ verifications to the gates of $`\mathsf{U}`$. A test writes no entry, and the stops of steps 1 and 3 wait for the rest, which reads the kept calls and messages.

One premise is new: *each loop of honest code has a fixed bound*, so that $`\mathsf{U}`$ is a circuit. With one run of each party the window holds one signature of ML-DSA-87, and $`N`$ verifications for each request. [Our code](../code/common/mldsa/README.md) stops these loops at bounds that FIPS 204 allows (appendix C), such as 1,000 turns of signing and 256 bytes for SampleInBall, so it meets the premise there.

**Theorem 3.** Let each loop of honest code have a fixed bound. For each $`L`$, Theorem QW holds for a bare commitment with $`\mathsf{ST}^\circ`$ for $`\mathsf{ST}^+`$, where

```math
\sqrt{\mathsf{ST}^\circ} = \frac{4}{3}\sum_{\ell \lt L} 3^{-\ell}\Big(\sqrt{1.07\,\mathsf{Adv}_\ell} + \xi_\ell\Big) + 3^{-L} + (1.4L + 1.5)\,2^{-109} .
```

Here $`\mathsf{Adv}_\ell`$ is the advantage of a solver $`\mathcal{B}_\ell`$ against ST at the bound 762,000 (rung 3), in place of 724,481. It holds no database, and answers the label contribution from a private function. It makes $`Q_\ell`$ queries in $`D_\ell`$ layers, runs the window $`3^{\ell+1}`$ times and all else once, and reads its $`\mathbf{t}`$ only for the last $`3^\ell`$ passes. There is no ending at stock ML-DSA. The term of Theorem QW for short streams stays, by [a step of its own](rime-carried.md#2-caps-on-streams) for bounded loops.<sup>proof</sup>

By Lemmas 1 and 2 the theorem follows from the next lemma, since $`\frac{4}{3}\sqrt{1.07} \lt 1.4`$ and the weights sum to less than 2.

**Lemma 3 (planting).** $`\sqrt{p_\ell'} \le \sqrt{1.07}\,\big(\sqrt{\mathsf{Adv}_\ell} + 3^\ell 2^{-109}\big) + 2^{-109.5}`$.

*Proof.* One value of $`r`$ cannot be amplified, so the solver needs many keys that all lead to its own $`\mathbf{t}^\ast`$. Let $`\Sigma'`$ have the diagonal $`(32 \cdot 1183^2, 1183^2)`$, at which a uniform $`\mathbf{A}`$ is good but for $`2^{-219}`$ ([Rime's Lemma 3](rime.md#62-game-4-brings-smoothing)). The solver plants $`\mathbf{A}`$ and plays the reading game. After the second stage the register for $`r`$ holds $`\lvert + \rangle`$ and is entangled with nothing. The solver drops it, and starts and reflects the last stage at

```math
\lvert \gamma \rangle = \sum_{\mathbf{v}} \sqrt{D_{\Sigma'}(\mathbf{v})}\; \lvert \mathbf{v} \rangle \, \lvert r = \mathbf{t}^\ast - \Delta(\pmb{\phi}_h, \mathsf{op}) + \bar{\mathbf{A}}\mathbf{v} \rangle ,
```

for the list op that it measured. At the end it measures $`\mathbf{v}`$ too.

Let $`\mathbf{A}`$ be good. Let the isometry $`J`$ join to each $`r`$ the Gaussian state on the vectors $`\mathbf{v}`$ that lead to $`r`$. Then $`\lvert \gamma \rangle = J\sum_r \sqrt{P(r)}\lvert r \rangle`$, where $`P`$ lies within $`e_{\rm s}`$ of uniform by part (a) of that lemma. So $`\gamma`$ lies within $`\sqrt{e_{\rm s}} - 1`$ of $`J\lvert + \rangle`$. All steps read $`r`$ as a control, so the run at $`J\lvert + \rangle`$ is the reading game, and in it $`\mathbf{v}`$ is a Gaussian on its coset that is independent of all else given $`r`$. A stage uses its state once and reflects about it $`(m - 1)/2`$ times, so an error $`\eta`$ of the state moves the run by $`m\eta`$. With each state prepared to $`2^{-120}`$, the three stages sum to under $`3^\ell 2^{-109}`$.

At a win the key is $`\mathbf{t}^\ast + \mathbf{A}\mathbf{v}_1 + \mathbf{v}_2`$. [Rime's extraction](rime.md#66-games-10-to-12-take-the-hidden-piece-out-of-signing) gives $`\mathbf{A}\mathbf{z} + \mathbf{e} - c\mathbf{t} = 2\gamma_2\mathbf{w}_1`$ with norms under 524,092 and at most 724,481. So $`(\mathbf{z} - c\mathbf{v}_1, \mathbf{e} - c\mathbf{v}_2)`$ meets the equation for $`\mathbf{t}^\ast`$ at the same input of the oracle. A coefficient of $`c\mathbf{v}`$ sums 49 signed coefficients of deviation $`\sigma`$, and part (a) at a moved centre bounds its moment generating function by $`e_{\rm s}e^{49\sigma^2\lambda^2/2}`$. A union of Chernoff bounds puts the chance of a norm above 762,000 under 0.057, and $`1/(1 - 0.057) \lt 1.07`$.<sup>[computed](../code/calc/security/rime-wider-quantum.py)</sup> $`\square`$

With group estimates the same steps hold with no fraction. The solvers for MLWE and MSIS are those of Theorem QW, which hold no database.

**The lattice price.** Let the adversary spend $`W`$ gates on each branch, and let $`\mathsf{U}`$ have $`W_w`$. The last pass may run with real measurements, so $`\mathcal{B}_\ell`$ spends $`W + (3^{\ell+1} - 1)W_w`$. With one run of each party the honest work adds under $`2^{48}`$ gates for each pass. A test of (V2) takes under $`2^{41}`$ gates at 25 parties, and $`W`$ and $`W_w`$ count it at each place for a request. For $`2^{54}`$ places in a row, each with a request to every run, this stays under $`2^{100}`$, while the bounds reach 1 only above $`W = 2^{180}`$. Table 2 is read at $`W = 2^{85}`$, so its rows rest on this way of counting. As fixed work of the solver the tests give a plateau near $`2^{-90}`$ at depth $`2^{40}`$, under the $`2^{-79}`$ of [Rime's honest work](../security/margins.md#the-work-of-the-reductions).<sup>[estimated](../code/calc/security/rime-wider-quantum.py)</sup> Under [the linear rule](../security/margins.md#the-method) the sum over $`\ell`$ converges. It costs a factor 29.9, or 4.9 bits, if all work lies in the window, and a factor 4 if little does.<sup>[computed](../code/calc/security/rime-wider-quantum.py)</sup>

**The search among challenges.** The margins price it by the rule [Search](quantum-lift.md#52-hide-and-search), at a share $`\varepsilon = 2^{-225}`$ of rare points. For $`\mathcal{B}_\ell`$ the proof of that rule gives the root

```math
\sqrt{n\varepsilon} + 2\sqrt{D_oQ_o\varepsilon} + 3^{\ell+1} \cdot 2\big(\sqrt{D_wQ_w\varepsilon} + \sqrt{n_w\varepsilon}\big) .
```

To see the last term, let $`\mathsf{U}^0`$ be a pass in game 0 of that proof, where the oracle shows no rare value, and $`\mathsf{U}^1`$ a pass on the true oracle. Take a backward pass on a state $`\psi`$ of game 0. First let only the layers see the true oracle, which adds their roots as there. Then let the kept calls see it too. No gate after a kept call changes its copy, so this changes nothing on the part of $`\psi`$ in which no copy is rare, and the part with a rare copy has weight at most $`n_w\varepsilon`$. A forward pass adds the same, since $`\lVert (\mathsf{U}^1 - \mathsf{U}^0)\psi \rVert = \lVert (\mathsf{U}^{0\dagger} - \mathsf{U}^{1\dagger})\mathsf{U}^0\psi \rVert`$.<sup>proof</sup> So a fast classical part of the attacker does no harm here. But the term grows like $`3^\ell`$, and each level adds the same amount. The sum costs $`(4L)^2`$ for some 33 levels at depth $`2^{64}`$.

A short window mends this. If $`D_w \le 2^{-\nu}D`$, the factor is about $`(2 + 4L2^{-\nu/2})^2`$. The last run to open must take a request of round 8, and the window ends no later. So a party that drops its run if it has taken no such request a fixed time after its opening caps $`D_w`$, if a refused request does not start this time again (rows 34 to 36). Honest runs end well if all openings arrive in this time. [NIST](https://csrc.nist.gov/projects/post-quantum-cryptography/post-quantum-cryptography-standardization/evaluation-criteria/security-%28evaluation-criteria%29) reads $`2^{40}`$ as a year of serial quantum gates, and $`2^{64}`$ as a decade at the rate of classical ones. So one hour gives $`\nu = 13.1`$ and $`16.4`$. This needs a clock at each party that the adversary cannot move, which the game does not have.

## 5. What the database costs

The solver of step 11′ keeps the adversary's queries and layers on SHAKE256, which is an oracle of its problem. The price of the search among challenges counts calls of that oracle at inputs that hold a challenge, and the database makes none. So by [the premise on searches](counted-premises.md#5-searches-and-calls) its gates count against the lattice price alone. This holds on both machines below, since neither calls the hash (Lemma 4, and [Corollary 2 on databases](quantum-database.md#7-what-a-solver-pays) for a circuit). How many they are depends on the machine.

**Memory with quantum addresses.** Let a gate swap a register with the cell of quantum memory that an address in superposition names. [Buhrman et al., 2022](https://arxiv.org/abs/2203.05599) (Theorem 1) simulate each sparse algorithm on such a machine at the cost of two logarithmic factors for each step, one of them in the number of cells. We count one layout. A private function $`\chi`$ maps an input to one of $`2^a`$ buckets and a fingerprint of $`b`$ bits (independence on $`\kappa + 1`$ points is enough). A bucket has $`\kappa`$ slots, each with a header (a flag and the fingerprint) and a payload (input and value). The entries of a bucket lie in a uniform superposition of their placements, so that the memory does not depend on the order of writes. Cells that a logged call has read move to a classical list, which is read first.

**Lemma 4.** Put $`\varrho = \binom{s}{\kappa}2^{-a\kappa} + s2^{-a-b}`$, and let the uniform state on the free slots of a bucket be prepared to $`\eta`$. This layout simulates the database of step 11′, and moves the root of each probability by at most $`3s\sqrt{\varrho} + 2s\eta + 2\sqrt{\varepsilon_{\rm bind}}`$, where $`\varepsilon_{\rm bind}`$ is the term beside $`\mathsf{Adv}_{\rm ST}`$ in $`\mathsf{ST}^+`$. A query at $`x`$ takes two calls of $`\chi`$, two reads of the list at the key $`\chi(x)`$, two swaps of the headers of a bucket, two writes of a payload and a circuit on one bucket's headers. The extractions take one pass over the memory.<sup>proof</sup>

*Proof.* Serve the slots of a layer one after another. The list answers a query at $`x`$ if it holds the key $`\chi(x)`$. Else swap the headers of the bucket of $`x`$ out and find the slot with its fingerprint. If there is one, move the value into a work cell, add $`x`$ to the payload to clear it, and clear the header. The number of the slot is now uniform over the free slots, so undo the preparation of that state. Apply the step of the compressed oracle to the work cell, and reverse all this. Apart from $`\eta`$ it is exact unless the bucket holds $`\kappa`$ other entries, or the bucket or the list holds another input under $`\chi(x)`$. The true run does not read $`\chi`$, so at each query this event has weight at most $`\varrho`$, and a hybrid over $`s`$ queries gives $`2s\sqrt{\varrho}`$. Databases that do not fit at the end have weight at most $`s\varrho`$. To extract, pass over all slots and the list, add up bucket and fingerprint of the entries with the mark, copy the input found there, and clear the sum by $`\chi`$. This is the extraction of Theorem 12 unless two entries have one mark, and such databases are bad in the proof of Binding. $`\square`$

With $`2^a \ge s`$, $`\kappa = 80`$, $`b = 384`$ and $`\eta = 2^{-300}`$ the error lies far under the lattice term for $`s`$ up to $`2^{180}`$. Inputs under contribution have 8,098 bytes and cost 61 permutations. At the price of a table in [the counted reductions](counted-reductions.md#queries-in-superposition-are-circuits) a query takes $`2^{27.1}`$ gates of memory. This adds 0.4 bit to the [3.2 calls per query](aggregate-flat-forms.md#1-what-the-database-costs) of a solver with lists, or 5.9 bits if the adversary keeps sponge states and pays one permutation per query, while $`\chi`$ reads the whole input (4.5 if $`\chi`$ keeps states too).<sup>[estimated](../code/calc/security/rime-wider-quantum.py)</sup> The solver is deep, since it serves slots in turn, and the margins put no cap on the depth of lattice attacks. So the premise is that ST holds against machines with such memory, on the ramp $`80 \cdot 2^a`$ slots of 65,681 qubits, which is between $`2^{22.3}s`$ and $`2^{23.4}s`$ qubits at the least $`a`$.<sup>[computed](../code/calc/terms/rime_wider.py)</sup> Sieves by quantum walks keep such a database, and lower the exponent from 0.2653 to 0.2570 [[Chailloux, Loyer 2021](https://eprint.iacr.org/2021/570), Theorem 1 and section 2] and 0.2563 [[Bonnetain et al., 2023](https://eprint.iacr.org/2022/676)]. We know no count of their gates. At face value the price of ST falls by 5.7 bits, and we charge all of this to the design. The reading is cautious. [Heiser, 2021](https://eprint.iacr.org/2021/1295) prints 0.2571 with classical memory at quantum addresses (as [Cho et al., 2024](https://eprint.iacr.org/2024/1700), Theorem 8 and section 2.3, state it), which the sieve at 0.2653 needs too (their Theorem 5), so by the exponents only 0.5 bit needs quantum memory.

**Circuits.** With no such memory each layer touches each stored call. [A circuit on hashed buckets](quantum-database.md#2-the-theorem) takes at most $`2^{25.6}`$ and $`2^{24.7}`$ gates for each of our entries of 65,296 bits and each layer at the two depths. The margins charge $`2^{25.8}`$, which takes 35 and 59 bits with kept states. With whole inputs it takes 23 and 47 bits (at the circuit's $`2^{26.1}`$ for the smaller depth).<sup>[estimated](../code/calc/security/rime-wider-quantum.py)</sup> The floor of [Corollary 3](extraction-cost.md#4-trees-and-openings) covers simulators that run the adversary once as a black box, cannot be told from a random function, fix ahead which qubits a layer touches, and can give the opening behind each stored digest. An adversary that varies the last two blocks of an input leaves 912 bits of the opening that the digest cannot hold, which gives 13 and 37 bits. So each simulator of this class loses at least this much on the lattice price.<sup>[proof](extraction-cost.md#4-trees-and-openings); [computed](../code/calc/security/rime-wider-quantum.py)</sup> The floor counts calls that are stored before the extraction, so a time-out on rounds 5 to 7 would lower it. The gap is one of proof, and we know no attack in it.

## 6. Margins

| Bound, and how it is priced | covers attackers that are | ramp, 17 of 25 | group estimates, 3 of 25 |
|-|-|-|-|
| Theorems 1 and 2 | of any kind | −0.7; −2.8 | +0.9; −1.3 |
| Lemma 4: whole inputs, kept states | machines with quantum addresses | −0.7; −2.8 and −2.3; −3.0 | +0.8; −1.3 and −0.4; −1.4 |
| the same, with ST alone at the lower exponent | as in the margins | −2.5; −3.0 and −7.5; −5.8 | −1.1; −1.6 and −5.4; −3.8 |
| Theorem 3, all queries priced | circuits in the window | −2.8; −16.8 | −1.3; −15.4 |
| Theorem 3, a window of one hour | the same | −2.6; −5.5 | −1.1; −4.1 |
| the same, with that share of queries and work too | the same | −1.1; −4.8 | +0.4; −3.4 |
| step 11′ at a rate that covers the circuit: whole inputs, kept states | circuits | −19.1; −40.7 and −30.6; −52.5 | −18.6; −40.2 and −28.4; −50.5 |
| step 11′ at the floor of the class | circuits | −9.0; −31.0 | −7.7; −29.8 |

**Table 2.** Margins at the depths $`2^{40}`$ and $`2^{64}`$, by the programs and prices of [the margins](../security/margins.md#quantum-queries), for one run of each party and $`2^{64}`$ sessions. The first line holds the form as specified, and the others are for a bare commitment. ST at the bound 762,000 is priced 1.3 bits under the stock instance, by the same estimator. The rows of Theorems 1 to 3 price private functions at the adversary's own cost of a call, as the margins do, and those of Theorem 3 count the tests of (V2) in its work. The ramp at 7 of 10 lies up to 0.3 bit above 17 of 25. The second line keeps all prices, since such memory would lower the lattice prices of the stock key too. The third lowers the price of the design's ST alone.<sup>[estimated](../code/calc/security/rime-wider-quantum.py)</sup>

At $`Q = 2^{128}`$, $`D = 2^{64}`$, $`n = 2^{90}`$, $`d_w \le 2^{54}`$ (places for requests among them) and $`L = 13`$ the weighted sum of the $`\xi_\ell`$ has the square $`2^{-159}`$, which grows like $`3^L`$. The term $`3^{-L}`$ then has the square $`2^{-41}`$, ten bits under the $`2^{-31}`$ of the search among challenges at these counts.<sup>[computed](../code/calc/terms/rime_wider.py)</sup> The last term of Theorem 3 has the square $`2^{-204}`$ at $`L = 90`$.<sup>[computed](../code/calc/security/rime-wider-quantum.py)</sup> For Theorems 1 and 2 and Lemma 4 each doubling of the numbered views costs a bit, as before.

## 7. Limits and credit

1. *The window must be a unitary circuit.* Memory written before $`\tau`$ is still classical, and reads from it use addresses in superposition. If the adversary writes memory in the window and reads it by address, that memory becomes quantum memory with quantum addresses, or else each read must scan it. It is these facts that make Theorem 3 cheap for attackers that are circuits in the window, and Lemma 4 cheap for solvers with quantum addresses. An attacker that sieves on classical memory inside the window leaves a bare commitment with nothing but the third line of Table 2.
2. *The price of that circuit* is taken as the adversary's own count of gates and layers. A constant factor covers reversible forms of classical gates, kept outcomes, the reflection on fresh qubits and the control for a request at an unknown place. With factors 2 and 8, −2.8 becomes −3.4 and −5.1. The adversary's gates include the tests of (V2). Letting outcomes in the window decide the widths and places of calls can triple $`Q_w`$ and $`D_w`$, which costs up to 3.2 bits on the search.
3. *Other runs and keys.* Theorem 3 survives them, but its rows in Tables 1 and 2 do not. In the window their requests are answered in superposition: their honest work runs in each pass, and with $`q_w`$ such requests, each request and layer needs a scan of up to $`q_w`$ written entries. At $`q_w = 2^{64}`$ this is above $`2^{138}`$ gates, counting $`2^{10}`$ for an entry, and no figure here includes it.<sup>estimated</sup>
4. *The factor 4* for a short window comes from the identity of Lemma 1, whose cubes can alternate in sign.
5. *Other forms with a bare commitment.* [Rime under two counts for any signer set](rime-capped-any.md#1-what-changes-in-the-protocol), [Glaze's key generation](glaze.md#key-generation) and [its keys on two blocks](glaze-block-keys.md) run these rounds under a bare commitment. They get no proof in this file, but a lift of their theorems would involve step 11′, as [the lift for earned responses](rime-earned-properties.md#7-quantum-queries) does. [The file for Pingo](pingo-quantum-database.md) applies Theorem 3 to Pingo's bare form.
6. *Not covered:* parties that are cloned or reset, and [adaptive corruption](rime-wider-adaptive.md#7-quantum-queries). With a dealer no opening is needed, and that case is the subject of [another file](rime-wider-dealt.md#2-the-theorems). For the padded opening a second description is covered ([Theorem 2.4](second-committees-rime-nunatak.md#23-the-theorems)). For opened points and for a bare commitment it is not.

## 8. What dropped rules give away

[A toy](../code/calc/variants/ramp_openings_inputs.py) of the base, opened points and the bare commitment plays the attacks of Table 3, with the true rings and lengths of values, on rows from 3 of 4 to 13 of 19. Its pieces are narrow, and on the rows where it shows the key few are hidden (3 at 3 of 4, 10 at 5 of 7). A piece of its ramp spans 768 steps of the grid, so a fraction fixes its piece. At the widths of the specification with all holder sets, in a model with no parties, logged fractions gave the key at 17 of 25 and logged val at 13 of 19 (3 keys of 3 each); the same reading missed about 1,380 of 1,536 values of $`\mathbf{s}_2`$ at 7 of 10 and 9 of 13. Under all rules the fractions fixed exactly one sum on the hidden pieces, at 3 of 4, 5 of 7 and 7 of 10.<sup>[measured on a toy](../code/calc/variants/ramp_openings_inputs.py)</sup> With no masks the fractions fix at most $`1 + 5(T - 1 - f)`$ sums: 16 on 35 hidden pieces at 7 of 10, 21 on 126 at 9 of 13, 31 on 1,716 at 13 of 19 and 41 on 24,310 at 17 of 25.<sup>[computed](../code/calc/variants/ramp_openings_inputs.py)</sup>

| Row | Rule dropped | What showed |
|-|-|-|
| 1 | the form from the caller | a key with a veto at all parties |
| 1 and 2; 1 and 17 | also the label; also the own form at CheckRecord | CheckRecord passed this key |
| 3 | $`N - f \ge T`$ | a planted key |
| 4 | own points | a dead key, on lists scaled by another unit for each party |
| 4 | masks on a ramp; their places | the key, at 3 of 4 and 5 of 7; with shared places the best cheaters still miss 5 of 35 pieces at 7 of 10, 23 of 126 at 9 of 13 and 792 of 1,716 at 13 of 19 |
| 8 | (V3) on masks | a dead key |
| 10 | two bytes for a value; the whole ring | the key, at 3 of 4; masks in $`\mathbb{Z}_{1024}`$ showed 7 sums on 10 hidden pieces at 5 of 7 and 7 on 35 at 7 of 10, which were not run to a key |
| 10 | the salt | the key at 3 of 4, from 25 runs with sources that repeat, which lie outside the game |
| 11 | one build | a dead key |
| 12 | signatures | an honest party was named |
| 12; 12 and 14 | also the own body; also the digests in the record | a planted key, with no corrupt party |
| 13 | the test on images; degree below $`T`$ | a planted key |
| 13 | the test on fractions; all five coordinates | a key with $`\mathbf{t}`$ as short as $`\mathbf{t}_0`$, under which anyone signs, since a fraction that is picked last takes ten bits off each coefficient |
| 15 | secret seeds of masks; secret val | the key at 3 of 4 and 5 of 7; the key at 3 of 4, and in a model at true widths at 13 of 19 and 17 of 25 |
| 16 | the reports | a certified key that signs only with the cheater |
| 18; 20 | own keys, own points; signatures, one view | an honest party was named |
| 21 | the bound of the row; the degree | an honest party was named |
| 25 | the image; the fraction | a planted key; a key with $`\mathbf{t}`$ as short as $`\mathbf{t}_0`$ |
| 27; 30 | kept digests; their test | a planted key |
| 30 | the end of the run | a certified key whose window failed O |
| 34 to 36 | own clock; its start; no renewal by a refusal, or by another run; the limit; the last byte | a certified key after three times the limit |
| 36 | the end of the limit | an honest run stalled in Load |

**Table 3.** What drops of one rule or of two give away. No play was found without the range of values or of openings, the end of a run at false values or the place in a bare digest, nor without the label, the own form at CheckRecord, the own body or the digests in the record alone. Row numbers are those of Tables A and B. A key is *dead* if all parties certify it and honest parties cannot sign under it. In each play that shows or plants a key, the stock verifier accepted a forgery.<sup>[measured](../code/calc/variants/ramp_openings_inputs.py)</sup> In the toy, a party that is told points tests that they are units. Identity keys, ML-KEM and signing are ideal, there is no key check, and no query is quantum.

Lean formalizes the rules and Theorem 12 of [the quantum lift](quantum-lift.md#59-online-extraction), but no result of this file.

The rewinding uses the alternating projections of [Marriott and Watrous, 2005](https://arxiv.org/abs/cs/0506068). Starting from them, [Chia, Chung and Yamakawa, 2021](https://arxiv.org/abs/2011.02670) (Lemma 4.2, for strong collapse-binding or statistically binding commitments), [Chia et al., 2022](https://eprint.iacr.org/2021/1516), [Chiesa et al., 2021](https://eprint.iacr.org/2021/334) and [Lombardi, Ma and Spooner, 2022](https://eprint.iacr.org/2021/1543) developed the method we follow: extract from a quantum adversary and restore its state, or merely its probability of success. Earlier rewinding is that of [Watrous, 2006](https://arxiv.org/abs/quant-ph/0511020), for zero knowledge, and of [Unruh, 2012](https://eprint.iacr.org/2010/212), for proofs of knowledge. Chia et al. derive coin flipping between two parties from their extraction (section 6.2), the task that Theorem 3 has for the key. The theorems of the four works are asymptotic, with an inverse polynomial error or an expected running time. Some lemmas do come with explicit constants (Lemma 3.2 of the first, Lemma 4.10 of Chiesa et al.). Lemma 1 states the method concretely, with one run split into solvers of fixed length. [Unruh's collapse-binding](https://eprint.iacr.org/2015/361) is the property that a hash commitment can be measured without the adversary noticing. We take placements in superposition from [Bernstein et al., 2013](https://eprint.iacr.org/2013/199), as Buhrman et al. present them. The shift of a key by a short vector is the one in [Lemma 5 of the ladder](ladder-lemmas.md#from-a-key-only-forgery-to-the-lattice-problems), with the same credits.
