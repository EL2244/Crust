# Rime: from the theorems to the forms as built

The arguments here rely on [the main proof](rime.md), [the lift](resets-lift-rime.md) and [the file on terms and variants](rime-quantum.md), the last cited as *terms*. Their steps are referred to by number and letter.

Rime's theorems are proved in games that depart from the code at four points; each gap is bridged below.

1. *Shared oracles.* In the code, ML-DSA-87 under identity keys and ML-KEM-1024 call the same two hash oracles as the protocol. By Theorem 1, the results it lists (those of the lift, of *terms* and of the file on state reset) hold in that setting with their terms as printed. Its argument is Lemma 1, which counts byte lengths to show that no input hashed by the standards can be parsed as a formed input under a label changed by a proof step.
2. *Caps on streams.* A party may cap the streams of SampleInBall and ExpandA. Theorem 2 bounds their effect by a single term, which enters each bound one time. Under the crate's caps on ML-DSA-65, and with $`Q_h = Q = 2^{128}`$ and $`n = 2^{90}`$, this term comes to $`2^{-297}`$ for classical queries and $`2^{-231}`$ for quantum queries at depth $`2^{64}`$.
3. *Adaptive corruption.* For the forms that send accept bits first, including keys from seeds with repair and estimates, Theorem 3 replaces the black-box factor for adaptive corruption with the smaller one. Every one of its six sets treats an announced attempt as signed. For up to five parties, sets 2 and 4 lose at most 3.9 bits.
4. *Refusals.* When a request fails a test of the signer set, the own handle or the length of the context, Lean's games keep the state, while the code consumes it. Lemma 2 shows that the adversary gains nothing further from byte-level requests that consume the state.

A carried result stays in the model of its source (static or adaptive, classical or quantum) and concludes with the source's bound, plus Theorem 2's term wherever caps apply. The results that keep independent fixed functions are listed in section 5.

## 1. Shared oracles

**Model.** Take the model of [the lift](resets-lift-rime.md#1-model-and-counts), but let ML-DSA-87 and ML-KEM-1024 call the two oracles, as the code does and as [Appendix A of the main proof](rime.md#appendix-a-proof-of-lemma-1) has it. An *inner call* is a call that ML-DSA-87 makes under an identity key, or that ML-KEM makes, for an honest party, for the last Check, or for an encapsulation that a game draws ahead. The count $`n`$ holds these calls too. Calls under the group's key are not inner, also where it is a key of ML-DSA-87. EUF, CCA and CCA′ are now games whose challenger calls the oracles, and $`\varepsilon_{\rm kem}`$ is also a mean over the oracles. SHA3-256 and SHA3-512 stay fixed functions, and $`F`$ stays as each result takes it.

An input is *formed* under a label if it has the label's prefix and parts of the lengths that the specification gives. Decoders refuse other lengths ([section 2](../specs/rime.md#2-conventions)), so honest code calls a label at formed inputs alone, and each step that marks, renames, hides or shows inputs by their label may act on these alone. The *changed* labels are the key labels, those of repair and [the hedge](resets-rime.md#2-cloned-offers-under-the-hedge) among them, and dkg/image and commit.

**Lemma 1.** No inner call has a formed input under a changed label, at any group size. Inner inputs have under 2,600 bytes, and none has 48 or 832.<sup>proof; [computed](../code/calc/security/rime-carried.py), and matched to whole runs of the reference, which call each label but hedge</sup>

*Proof.* Inner calls of SHAKE128 have 34 bytes and meet no label. An inner call for $`\mu`$ reads $`\mathit{tr}`$, a zero byte, a context and a message, of 145 to 149 bytes in all. Byte 65 of a formed input is the low byte of its first length, which is 32 or 64 under each changed label, so no such call is formed. The other calls of FIPS 204 hash the seed with two bytes (34), $`\tilde{c}`$ (64), a 64-byte seed with a counter (66), $`K \Vert \mathit{rnd} \Vert \mu`$ (128), $`\mu \Vert \mathbf{w}_1`$ (1,088) and the public key (2,592). FIPS 203 hashes 33 bytes in PRF and 1,600 in J. A formed input has 64 bytes, and 8 more than each part. Under tag and dkg/rho this gives $`144 + 32x`$ bytes, under dkg/deal $`164 + 32x`$ and under mac $`194 + 32x`$, while 128, 1,088, 1,600 and 2,592 are multiples of 32. The label pair of keys from seeds has $`146 + 40x`$ bytes, which misses them too. The others have 104, 136 to 223, 1,772 or 1,803 bytes. ∎

**Theorem 1.** In this model each result of the lift, of sections 2 to 7 of *terms* and of its section 9 on the ramp, and each result against quantum queries in [the file on state reset](resets-rime.md), holds with its printed terms and mark.<sup>proof</sup>

*Proof.* Leave inner calls out of the log, so that no stop reads them. In each rule they are calls on strings, hence classical queries of the player, which $`n`$ counts. They read only sent or signed strings, their own seeds and rnd, and answers on these. Four things remain.

1. *Steps under labels* (2, 5, 7, 8; A, B, D, F; repair). By Lemma 1 no inner call lies in a set that such a step changes. A rule that counts $`n_{\rm g}`$ reads all inputs but the formed ones under key labels as another oracle, so $`n_{\rm g}`$ stays. [Wider Rime](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates) keeps its labels in cSHAKE256, which no inner call reaches, and its step 11′ acts under such a label. Its families of holder sets come from SHAKE256 at inputs of 23 bytes. No inner call has this length, so each solver answers them itself with the true stream.
2. *Solvers for signatures and ML-KEM* (3, 4; A, C, repair). Each runs after the seeds of its key, rnd and coins have become private uniform values that only the standard reads, so the challenger's draws take their place. Each runs before any write and before the matrix is set. So the oracle that its game shows differs from the table only at the shown entries of step B, which lie under changed labels and which the challenger never calls. The solver passes all other queries on, makes the other inner calls itself, and tests all stops. It borrows its private functions as in [Lemma 2a](quantum-lift.md#3-pointwise-reductions), with 2,600 bytes for 2,000, which leaves the challenger's inputs in place at one call for each query.
3. *The matrix* (9). A corrupt party may put $`\rho^\ast`$ into an ek, and an inner call then reads a stream at $`\rho^\ast`$. The step only reorders draws of whole streams, so it stays exact, and later solvers answer such a call as they answer a query.
4. *Challenge inputs* (13, 15). On ML-DSA-65 no inner call meets them. On ML-DSA-87 inner inputs of 64 and 1,088 bytes read the shown oracle, as the adversary's classical queries do. Reprogram lists and Hide count them in $`n`$, and the solver for SelfTargetMSIS passes them on within $`n'`$. The stop at a written input guards picks, which only logged calls form. The forger of stock ML-DSA extends inner answers beyond 256 bytes as it extends all others.

The steps on $`F`$, the Rényi steps and the guesses read no inner call. The file on state reset takes these steps in their order, with hedge in step 2, repair before step 5 and longer lists in steps 13 and 15. ∎

Parts (a) and (b) of [Theorem 1 on the guess for wider Rime](rime-wider-adaptive.md#3-the-guess) follow on the ramp, with the bounds of [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates). $`\mathcal{A}_K`$ makes the inner calls of its members as classical queries, which $`n`$ counts, and the step to the bound win reads only written points, which no inner call meets (item 4).<sup>proof</sup>

With 1,000 passes per signature, a run including its first Recover needs fewer than $`2^{17}`$ inner calls, a figure that also holds for wider Rime up to $`N = 64`$. Every further acknowledgement, Recover, repair step or refused reply needs fewer than $`2^{14}`$, and $`2^{48}`$ encapsulations drawn in advance need fewer than $`2^{53}`$.<sup>[computed](../code/calc/security/rime-carried.py)</sup> As these counts are much smaller than $`n = 2^{90}`$, the tables for that value need no change.

## 2. Caps on streams

[Section 7 of the specification](../specs/rime.md#7-from-commitments-to-a-challenge) lets a party cap the streams of SampleInBall and ExpandA under the group's key, and abort or go on at a short draw. [Wider Rime](../specs/rime-wider.md#7-a-session) goes on at a short draw of SampleInBall, and its Load refuses a matrix past its cap. Apart from the cases named below, the theorems' games have no cap there. Let $`\varepsilon_{\rm cap}`$ be the larger of two shares of streams: those on which SampleInBall passes its cap, and those on which one polynomial of ExpandA does. Bounds on loops under identity keys and inside ML-KEM are another matter. In each game they belong to EUF, CCA, CCA′ and the failure rate of ML-KEM, read on the standards as built (for signatures in the crate 256 bytes, 336 candidates, 481 bytes and 1,000 passes).

**Theorem 2.** In each game of the main proof, its variants, the lift, *terms* and the file on state reset, and in those of wider Rime [on openings](rime-wider-quantum.md), under [adaptive corruption](rime-wider-adaptive.md) and under cloning ([classical](resets-glaze.md#3-rime-on-a-ramp-with-bound-sessions), [lifted](resets-lift-ramp.md)), caps at honest parties add at most $`Q_h\varepsilon_{\rm cap}`$ to the chance of a win, or $`(\sqrt{n\varepsilon_{\rm cap}} + 2\sqrt{DQ\varepsilon_{\rm cap}})^2`$ against quantum queries. The term is paid once, outside each guess. For Theorem 3 on openings, whose game bounds each loop, the bound holds with this term. The win is read with Verify of FIPS 204, with no bound on its loops or with bounds past which it refuses.<sup>proof</sup>

*Proof.* Run both games on the same tables and coins. They agree until an honest party calls one of the two functions on a short stream, whatever it does then. At this event a recorded query returns a value in a set that its input fixes, of measure at most $`\varepsilon_{\rm cap}`$, so the rule [Search](quantum-lift.md#4-the-rules) bounds it in the real game. A verifier that refuses past a bound accepts fewer signatures. For Theorem 3 on openings keep the caps, and stop at a logged call on a short stream, at the same price. After the guess take the caps off under the key of the guessed view alone, whose matrix is expanded before the window and whose sessions start after it, and drop the stop. ∎

The classical bound [on the ramp](rime-wider.md#5-unforgeability-on-a-ramp), the bounds that take its $`\varepsilon_{\rm once}`$, and those for dealt keys and Rime's own test hold this term by steps of their own. Theorem QW, the bounds that take its $`\varepsilon_{\rm once}`$ and the lifted bounds under cloning print it by this theorem.

**Table 1.** $`\log_2`$ of $`\varepsilon_{\rm cap}`$ and of the term at $`Q_h = Q = 2^{128}`$ and $`n = 2^{90}`$.<sup>[computed](../code/calc/security/rime-carried.py)</sup>

| Caps | Verifier | $`\varepsilon_{\rm cap}`$ | classical | $`D = 2^{40}`$ | $`D = 2^{64}`$ |
|-|-|-|-|-|-|
| the crate: 256 bytes, 448 candidates | ML-DSA-65 | −425 | −297 | −255 | −231 |
| the same | ML-DSA-87 | −331 | −203 | −161 | −137 |
| wider Rime: 256 bytes, 336 candidates | ML-DSA-65 | −425 | −297 | −255 | −231 |
| least bounds of FIPS 204, Appendix C: 221 bytes, 298 candidates | both | −256.9 | −128.9 | −86.9 | −62.9 |

At the least bounds of FIPS 204, the quantum term lies no more than 6 bits from the sum of [the small terms](rime-quantum.md#2-the-theorems) at one key, which is why caps shorter than these would change the bound.

## 3. The smaller adaptive factor

[Theorem 1 and Corollary 2 on adaptive corruption](adaptive-rime.md#3-the-released-notion-at-the-smaller-factor), and [Theorem 4(b) and (c)](rime-quantum.md#4-adaptive-corruption) of *terms*, speak of the masked form. Form $`B^+`$, $`B^\circ`$ and the last terms of Corollary 2 as there, from the static bound of the form at hand on its released win, with the exponent 8,000 for 6,000 on ML-DSA-87. The term $`TQ_sQ_h2^{-512}`$ for marked lists stands in $`\varepsilon_{\rm once}`$ in each form, since a preimage names gid and so meets the lists of one key alone. In Theorem 3 nothing is cloned or reset.

**Theorem 3.** These four results hold for (a) accept bits first, parameter sets 2 and 4 on all rows, and (b) keys from seeds with repair and estimates, sets 7, 8, 11 and 12. In each set with repair a new device serves one place, and $`n_{\rm g}`$ is read as for Theorem 4(a).<sup>proof</sup>

*Proof. The guess.* It reads the form in three places. The simulation by $`\mathcal{A}_K`$ is exact while $`C \subseteq K`$. An attempt is released for $`K`$ only if each signer outside $`K`$ has bound its session, passed Sign on it and sent its flag. And by (V11) and (V13) only the state whose digest a session lists can bind it for its party. All three hold in each form. With repair $`\mathcal{A}_K`$ also runs the devices of the places in $`K`$, which it knows at their first step. The premise on helpers for $`C`$ gives the premise for $`K`$, which speaks of fewer places and helpers. Two states of one party with one digest are Twin, on whichever devices. For the false tag of Corollary 2 the pair key gives a random function as before.

*Twin in the static game.* (a) The adversary of [Corollary 2](rime.md#66-games-10-to-12-take-the-hidden-piece-out-of-signing) holds back responses and passes all else on, Mark and reports included. Twin reads bindings, digests and challenge inputs, so it is one event in both games, and calls are counted as in that corollary. Its bound reads the number of attempts only through $`Q_a`$ and the condition of Lemma 4 that it passes $`T`$, which all rows meet.

(b) Hold back responses as in (a). The bound on Twin asks that Games 1 to 7 bound each event that needs valid recovery data. [Lemma S1 and Theorem V3(c)](rime-variants.md#4-keys-from-seeds-and-repair), and steps A to F of [Theorem QS](rime-quantum.md#6-keys-from-seeds-and-repair), either price their stops or stop where no data above the target can be certified, and [Lemma E3](rime-variants.md#5-estimates-of-the-share) and step 11 of [Theorem QE](rime-quantum.md#7-estimates-of-the-share) move a failed noise into this condition. Nonces are drawn apart from seeds, messages of helpers and estimates, so the image of the nonce of $`\mathit{st}`$ keeps its masses. ∎

**Corollary 4 (cloned offers).** In the game of [Theorem A on state reset](resets-rime.md#2-cloned-offers-under-the-hedge), Theorem 3 holds with $`Q_{\rm off}\,m\,2^{-257}`$ in place of $`Q_{\rm off}^22^{-385}`$, and with $`n_{\rm g}`$ read as in the proof of Lemma A there.<sup>proof</sup>

*Proof.* $`\mathcal{A}_K`$ holds the seeds of the parties and devices in $`K`$, so it runs their hedges and clones, and it passes on the bytes $`x`$ of all others, which stay new. The guess reads digests, bindings and flags, and no handle. States under one handle have digests of their own short of Twin, and each binds once. In the static game the adversary of Corollary 2 of the main proof files held responses by process and handle, as the host files states. The abort at equal hedged salts comes once seeds are hidden and before the guess of the run, and its chance does not read the event that is bounded. From there tokens differ, which is all that the bound on Twin takes from handles. The false tag of Corollary 2 on adaptive corruption reads the pair key and ssid alone. ∎

**Table 2.** Bits lost on the released win.<sup>[computed](../code/calc/security/rime-carried.py)</sup>

| | 2 of 3 | 3 of 5 | 4 of 5 | 5 of 5 | 7 of 10 | 8 of 8 |
|-|-|-|-|-|-|-|
| black box | 2.0 | 4.0 | 4.7 | 5.0 | 9.7 | 8.0 |
| Theorem 3 | 1.6 | 3.3 | 3.3 | 3.9 | 7.7 | 5.2 |
| on the lattice terms, with bound sessions | 1.6 | 3.3 | 3.3 | 2.3 | 7.7 | 3.0 |

In sets 2 and 4 the loss is at most 3.9 bits up to five parties, and 6.4 on all their rows; 7 of 10 is a row of sets 7 and 8 only. Theorem 2 holds with shared oracles for each bound that Theorem 1 carries, since there it acts in the real game. Theorem 3 and Corollary 4 hold with them too, since they take the steps that Theorem 1 covers.<sup>proof</sup>

All six sets of Theorem 3 send accept bits first: sets 2 and 4 of part (a), and sets 7, 8, 11 and 12 of part (b). So in each of them an attempt that has been announced counts as signed, and the losses in Table 2, and the 3.9 and 6.4 bits above, refer to this weaker notion of signing.

## 4. A refusal that keeps its state

By (V11) a step uses up the state that it takes, also at a refusal. Lean's forgery games for the masked form ([plain](../lean/Rime/Model/Game.lean), also with accept bits first, wanted attempts or [adaptive corruption](../lean/Rime/Model/AdaptiveGame.lean), and [with bound sessions](../lean/Rime/BoundSessions/Model/Signing.lean), also with accept bits first) keep one state for each process, handle and step. They leave it in place where a test of the signer set, of the own handle or of the length of the context fails. Their requests are typed, so a request of a wrong length has no form there.

**Lemma 2.** Take such a game, and the game that differs from it in two points: requests come as bytes, and a request that does not decode or fails one of these tests uses up the state of its step. Each adversary in the second game gives one in the first with the same view, output, queries and log, hence the same win and counts, and with no more moves.<sup>proof</sup>

*Proof.* Decoding and these tests read the request, the party's number and the set that the Commit or Reveal of the state named, all of them sent bytes. So a wrapper runs them. At a failure it marks the triple of process, handle and step, and passes nothing on. It gives no answer to each request on a marked triple, strikes marked states from the reply to a corruption, and takes a mark back when a reply shows a new state for its triple. All other moves and all queries pass unchanged. A refusal of this kind leaves no entry in either log. ∎

## 5. Limits

- Theorem 1 is proved in a model where SHAKE256, SHAKE128 and $`F`$ stay independent functions and SelfTargetMSIS has two calls. On wider Rime it carries Theorem QW on the ramp (with its endings and the bare commitment) and the two parts of the guess in section 1. [The proof for group estimates](rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state) extends the first of them to that form. Proved with fixed functions, the following results are not carried here:
  - the other forms of *terms*;
  - the bounds [beside hostile committees](second-committees-rime-nunatak.md);
  - the further theorems on wider Rime: [opened points and rewinding](rime-wider-quantum.md), [adaptive corruption](rime-wider-adaptive.md) beyond those two parts, [cloning](resets-lift-ramp.md#1-model-and-counts) beyond Theorem 1 there and its guess by Lemma G, [dealt keys](rime-wider-dealt.md) and [Rime's own test](rime-wider-own-test.md).

  Theorem 1 covers a new label only after Lemma 1's check has been made for it.
- Where nothing is cloned or reset, Theorem 3 gives the smaller factor. Theorem A and Corollary 4 retain the smaller factors for cloned offers under the hedge. When session states or runs are cloned, the winning condition is evaluated on the final set $`C`$, which keeps the factor at the sum over sets of [Theorem 4](rime.md#4-the-theorems). The exception is a host that reads a value from outside the process and keeps rule (G): there [Theorem A′](resets-rime.md#21-a-value-from-outside-the-process) keeps the smaller factors in the masked form, for classical queries.
- Lemma 2 applies to Lean's forgery games for the masked form. Lean's inner games, which keep states on links, fall outside it, as do the games in which a refusal reveals its reason.

Lean checks none of the theorems in this file. It proves a separate bound for the masked form with ML-DSA-87 on the two oracles (the last row of [Table 5](rime.md#7-what-lean-proves-and-quantum-adversaries)). Lemma 2, a pen-and-paper step, links Lean's typed requests to the bytes of the specification.

Lemma 1 uses the hash calls of FIPS 204 and FIPS 203 as those standards define them. Rime follows the pattern of *Mithril*, which continues the preprint of Borin, Celi, del Pino, Espitau, Niot and Prest ([ePrint 2025/1166](https://eprint.iacr.org/2025/1166), 2025); Rime builds on their design.
