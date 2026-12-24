# Majority Moulin in three online rounds: specification

This file specifies the three-round online phase of [majority Moulin](moulin-majority.md) and of its [packed form](moulin-packed.md). It is a set of amendments to those specifications, in their notation. Its scope is the rounds, their tests and the identification of cheaters. [Theorem 5 of the adaptive proof](../proofs/adaptive-moulin-majority.md#62-three-online-rounds) carries the claims on keys and on identification to batches usable by both kinds of online phase. The file gives the values that such a batch adds, the three rounds, the rules that the tests do not enforce, and the choice between three and six rounds. The design is described in [the page](../ideas/test-hidden/moulin-majority-three-rounds.md).

Key generation and resharing are as before. The six-round phase adds one input to its first hash and one erasure. The [sealed layer](moulin-majority.md#15-the-sealed-layer) wraps the batch and leaves the messages of this phase as they are. Its item 6 binds in this phase too: a process reads the clock after each input, and drops an expired batch with its phases before any step. Under the layer, [Theorem E on resets](../proofs/resets-moulin-majority.md#adaptive-corruption) covers the three rounds beside copies and repeats, for committees fixed ahead. It takes that at most $`f`$ parties of each committee of the key are ever corrupted, and that each session on the key holds a good party that is never corrupted, which in a batch is a signer.

## 1. Setting

A three-round phase runs on all signers $`W`$ of a ready batch, and $`\lvert W \rvert \ge T \ge 2f + 1`$. In this file $`L_i`$ is the Lagrange weight at 0 of party $`i`$ in $`W`$, modulo the prime of its term, so $`\sum_{i \in W} L_i x^{(i)} y^{(i)} = xy`$ for two sharings of degree $`f`$. A prime marks a value as the coordinator reports it. The phase is not defined for [the form for changing committees](moulin-majority-ahead.md), which stores no pairwise keys and opens tag keys on a complaint.

The extension fields are those of the check, $`\mathbb{E}`$ of degree 8 over $`\mathbb{F}_P`$ with generator $`Z`$, and $`\mathbb{E}_q`$ of degree 16 over $`\mathbb{F}_q`$. A vector is read as elements of them by taking 8 or 16 coefficients in a row, and a product of shared elements is formed on the party's own points. Values go attempt by attempt. Inside an attempt the verdicts and the cover are listed coefficient by coefficient, and other elements go whole.

**Pads.** For a context and a modulus, party $`i`$ expands $`\mathsf{PRF}(k_{ij}, \mathsf{label}, \mathsf{context}, \min(i,j), \max(i,j), \mathsf{modulus})`$ for each other $`j \in W`$, and adds the stream if $`i \lt j`$ and subtracts it otherwise. A round has one stream for each modulus, and the values of a message take its positions in a fixed order, each once. The label is that of majority Moulin's pads after the commit point, and the labels of the hashes keep these contexts apart from $`\mathsf{rid}`$. The pads of $`W`$ sum to zero if both ends of each pair use one context.

**Sum** (one round). $`\mathsf{Sum}(e)`$ means that each $`i \in W`$ sends its term $`e^{(i)}`$ plus a pad, and that the common part of the reply holds the sum. The reply passes Form and enters $`\mathsf{th}`$. There is no tag, echo or test of Fit. If two honest signers differ in the context, their pads do not cancel and the sum is uniform.<sup>[measured](../code/calc/moulin/majority-online.py "two replies on v opened none of 40 rejected responses under all rules, and 40 of 40 on contexts that follow no reply")</sup>

## 2. What the batch adds

The task of a batch says whether it serves three rounds. If so, it deals these uniform output values to the signers. They enter the test of Fit in the last step of the check and no relation, and they are kept at the commit point. No round is added.

| Value | Size | Serves |
|-|-|-|
| $`[\Delta_w]`$, key of the check on $`\mathbf{w}`$ | 96 in $`\mathbb{E}_q`$ | the batch |
| $`[\phi_w]`$, its mask | 1 in $`\mathbb{E}_q`$ | one attempt |
| $`[a_j]`$ for $`j \in W`$, keys of the verdicts | $`\lvert W \rvert`$ in $`\mathbb{E}_q`$ | one attempt |
| $`[\mathbf{a}]`$, the cover's vector | 160 in $`\mathbb{E}`$ | one attempt |

## 3. The three rounds

The coordinator names a ready batch, a rising list $`I`$ of its attempts, a message $`M'`$ and the *kind* of phase, three-round or six-round. It starts these rounds only on a batch whose task serves them. On such a batch both kinds start $`\mathsf{th}`$ at a hash of the batch's transcript hash, $`I`$, $`M'`$ and the kind. Round 1 lists all attempts of $`I`$, and rounds 2 and 3 those with a pick, in rising order.

**Algorithm 1 (signer $`i`$).**

0. **Fresh**, as in Algorithm 7 of majority Moulin, approval included, in one atomic step with the message of round 1. Require also that the batch dealt the values of section 2.
1. *Round 1,* modulo $`q`$, with context $`\mathsf{th}`$. For all attempts of $`I`$, $`\hat{\mathbf{w}}' = \mathsf{Sum}(L_i \bar{\mathbf{A}}\hat{\mathbf{y}}^{(i)})`$, and then for each attempt

```math
\chi' = \mathsf{Sum}\Big(L_i\big(\langle \Delta_w^{(i)}, \bar{\mathbf{A}}\hat{\mathbf{y}}^{(i)} \rangle - \phi_w^{(i)}\big)\Big) .
```

2. Run $`\mathsf{Pick}`$ on $`\mu`$ and $`\mathsf{rd}((\hat{\mathbf{w}}' + \mathbf{w}^{\rm pub}) \bmod q)`$. An attempt with no pick ends. Stop if none is left.
3. *Round 2,* whose context $`\mathsf{ctx}_2`$ is one hash, under a label of its own, of the context of round 1, the party's own public values and the reply of round 1. These values are, for each attempt left, its number, $`c`$ and coefficients 0 to 127 of $`cc^\ast`$, and then $`\tilde{\mathbf{s}}`$, as the party uses them in $`[v]`$. Put $`[\delta_w] = [\phi_w] + \chi' - \langle [\Delta_w], \hat{\mathbf{w}}' \rangle`$, a sharing of degree $`f`$. For each attempt left, $`v' = \mathsf{Sum}(L_i v^{(i)})`$ modulo $`P`$, and for each $`j \in W`$ the *verdict* $`\mathsf{Sum}(L_i a_j^{(i)} \delta_w^{(i)})`$ modulo $`q`$. At its own place $`j = i`$ the signer forms its padded term, keeps it and sends 0.
4. **Verdict.** For each attempt left, the reply's sum at place $`i`$ plus the kept term must be 0.
5. *Round 3,* modulo $`P`$, whose context is the same hash of $`\mathsf{ctx}_2`$, the cells that each $`v'`$ admits and the reply of round 2. If Verdict failed on any attempt, send zeros with no pad for the whole round. Otherwise put, with $`[b]`$ the sum of $`[\mathsf{cell}_j]`$ over the cells that $`v'`$ admits,

```math
[\delta] = [v] - v' + Z\,([b] - 1) \in \mathbb{E} .
```

   For each attempt left, read $`L_i(\hat{\mathbf{y}}_1^{(i)} + c\mathbf{s}_1^{(i)}) \bmod q`$ as 1,280 integers in $`[0, q)`$, where $`\hat{\mathbf{y}}_1`$ is the first part of $`\hat{\mathbf{y}}`$. Add $`L_i \mathbf{a}^{(i)}\delta^{(i)}`$ and the pad, and send the result. There is no reply.

6. With the message of round 2, keep of each attempt only $`v^{(i)}`$, the cells, the term of the response, $`\mathbf{a}^{(i)}`$ and the kept term. Erase each attempt of $`I`$ as it ends, with $`\phi_w`$, each $`a_j`$, $`\mathbf{a}`$, the kept term and every value formed from them: at the reply of round 1 if it has no pick, and otherwise as the message of round 3 is formed. $`[\Delta_w]`$ stays with the batch.

**Algorithm 2 (coordinator).** It follows rounds 1 and 2 on public values. It reduces the last sum modulo $`P`$ and then modulo $`q`$ (the integers sum below $`128q \lt P`$), and runs Assemble. An attempt that gives no valid signature is a *miss*.

If $`\delta = 0`$, the last sum is the integer sum of the terms. It reveals $`\mathbf{z}`$ and the number of times the terms wrap past $`q`$. Given $`\mathbf{z}`$ and the corrupt shares, that count is independent of the key, since the polynomial of $`\hat{\mathbf{y}}`$ is used once.<sup>[proof](../proofs/adaptive-moulin-majority.md#62-three-online-rounds)</sup> Otherwise the last sum is uniform: the vector $`\mathbf{a}`$ hides the sum and the pads hide each term. The secrecy of a rejected response in this phase therefore rests on the PRF, whereas the six-round phase never sends one.

| A lie on | is caught by | and passes with chance |
|-|-|-|
| $`\hat{\mathbf{w}}'`$, with any $`\chi'`$ and sums of verdicts | Verdict at an honest signer<sup>[measured](../code/calc/moulin/majority-online.py "a false w opened 0 of 61 responses with true sums and 0 of 59 with zero sums")</sup> | $`2q^{-16} \lt 2^{-366.9}`$ per attempt, $`2^{-361.9}`$ per batch of 32 |
| $`v'`$, or a release at $`b = 0`$ | the cover $`\mathbf{a}\delta`$ | 0, on ideal pads<sup>[measured](../code/calc/moulin/majority-online.py "the report v - 1 opened 0 of 41 rejected responses and v + P/2 none of 96, at 3, 5 and 17 signers")</sup> |
| only $`\chi'`$ or a sum of verdicts | Verdict | it spoils attempts and opens nothing<sup>[measured](../code/calc/moulin/majority-online.py "0 of 96 responses opened after a false check value, and 0 of 96 after one false sum")</sup> |
| a term of round 3 | the stock verifier<sup>[measured](../code/calc/moulin/majority-online.py "a false term moved z by it in 55 of 55 runs, and the stock verifier refused each")</sup> | it shifts $`\mathbf{z}`$ by an amount that the cheaters know |

The value $`v'`$ is opened before Verdict, so after a false $`\hat{\mathbf{w}}'`$ it is opened for a challenge that the adversary steered.<sup>[measured](../code/calc/moulin/majority-online.py "96 of 96 runs under all rules")</sup> The ideal signing functionality allows this once per attempt, since $`r`$ masks $`v`$. A corrupt signer learns from its verdict only whether $`\delta_w = 0`$, so one $`\Delta_w`$ can serve the whole batch.

## 4. Rules that no test enforces

These rules are in addition to those of section 12 of majority Moulin. Four of the attacks below are implemented on [toy fields](../code/calc/moulin/majority-three-traps.py).

- A party answers each round of a phase once. If all honest signers answer twice, two answers to round 3, on the reports $`v + 1`$ and $`v + 2`$, differ by $`\mathbf{a}`$, which gives a rejected response.<sup>[measured](../code/calc/moulin/majority-three-traps.py)</sup> Two such answers to round 2 open $`v`$ on two challenges under one $`E + r`$, which is [an equation in the key](../proofs/moulin-majority-sketches.md#faults-and-unequal-implementations), and show a corrupt signer a value of $`\Delta_w`$.<sup>[sketch](../proofs/moulin-majority-sketches.md#three-online-rounds)</sup>
- No key or stream of a pad ever opens, and no stream serves two positions. One honest signer's unpadded term of round 3, beside the sum, fixes a rejected response.<sup>[measured](../code/calc/moulin/majority-three-traps.py)</sup> One such term of $`\chi`$ shows a value of $`\Delta_w`$.<sup>[sketch](../proofs/moulin-majority-sketches.md#three-online-rounds)</sup> Both hold beside the points of $`f`$ corrupt signers.
- $`\phi_w`$, $`a_j`$ and $`\mathbf{a}`$ serve one attempt and never open, and a six-round phase erases those of its attempts unused. One opened $`\phi_w`$, or one $`a_j`$ used twice, lets a false $`\hat{\mathbf{w}}'`$ pass.<sup>[measured](../code/calc/moulin/majority-three-traps.py)</sup>
- All signers form their shares of $`v`$, $`\delta_w`$, $`\delta`$ and $`c\mathbf{s}_1`$ alike from the public values. The contexts guard the values that they list and not the products. A party that misreads $`\hat{\mathbf{w}}'`$ inside $`\delta_w`$, in a way that the coordinator knows ahead, shows a value of $`\Delta_w`$, and a false $`\hat{\mathbf{w}}'`$ then passes. Beside $`f`$ corrupt signers, a fault in the last product can show $`\mathbf{s}_2`$ modulo the denominator of the faulty signer's weight among the honest ones, so one fault can give it. One in $`v`$ or in $`\delta`$ can open rejected responses after at most one guess.<sup>[sketch](../proofs/moulin-majority-sketches.md#three-online-rounds)</sup>
- The batch fixes $`W`$, an attempt meets one kind of phase, and all rounds read the batch that started the phase.
- $`Z`$ lies outside $`\mathbb{F}_P`$. With $`Z = 1`$, the report $`v' = v - 1`$ cancels $`b - 1 = -1`$ and opens each rejected response.<sup>[measured](../code/calc/moulin/majority-online.py "with Z = 1 the report opened 41 of 41 rejected responses, and none under all rules")</sup>

## 5. Falling back to six rounds

The three rounds find only a silent party, a message of false form or a complaint, which is a dispute pair (Algorithm 9 of majority Moulin), which is a failure as before. A cheater can make an honest signer's Verdict fail. So Verdict is exempt from the rules of sections 8 and 12 of majority Moulin on failed tests: the signer sends the zeros and keeps the batch. Zeros are a whole message of true form, and no notice in the sense of Algorithm 9. They leave no finding, and their attempts are misses. Padded messages are never decoded. A spoiled attempt looks like a rejected one. The same signers can run the six-round phase on other attempts of the batch, where a lie ends the batch with a finding. Among $`2f + 1`$ signers that finding may identify no cheater at first (Algorithm 11 of majority Moulin). No claim on the key reads the rule below.

The coordinator cuts the attempts that it spends, of both kinds and across batches, into *periods* of 32. In each period it counts $`n_3`$, the attempts spent in three-round phases, and $`m_3`$, the misses among them, from 0. A phase counts in the period in which it starts. Counts that carried on would let periods in which nobody cheats bank misses for a cheater.<sup>[computed](../code/calc/moulin/majority-fallback.py "11.0, 8.0 and 6.7 signatures in a period after 1, 3 and 7 periods in which nobody cheats, against 13.2")</sup> It also counts for each request the three-round attempts since its last phase with a signature, across periods, as its application names requests, so that a retry with new bytes counts as the same one. Phases run one at a time, and each is counted before the next starts.

**Algorithm 3 (kind of the next phase).** Take six rounds if one of these holds, and else three.

1. The flag $`\mathsf{failed}`$ or $`\mathsf{wide}`$ of section 10 of majority Moulin is set.
2. The count of this request has reached five. Before that, a three-round phase takes at most five attempts less this count.
3. Zeros came in a round 3 that left no finding, or $`m_3 \ge n_3/2 + 3`$. This case lasts to the end of the period.

A cheater that spoils three-round attempts and follows the protocol in six rounds is never identified, and by sending zeros it can force six rounds in every period. The bound of section 10 of majority Moulin counts failures with a finding and does not count misses. If the honest signers of a key refuse six rounds on messages, as [one reading of the strong form](../proofs/moulin-strong.md#6-other-readings-in-six-rounds) asks, the coordinator drops Algorithm 3: the first refused phase would set $`\mathsf{failed}`$, which only a signature clears, and nothing would be signed again.

## 6. Proof and further rules

[Section 6.2 of the adaptive proof](../proofs/adaptive-moulin-majority.md#62-three-online-rounds) gives the security proof, on paper. Its Theorem 5 covers static corruption as a special case.

The contexts include public values alongside the replies, so that implementations that differ in one of these values open nothing in three rounds. The coordinator names the kind of phase, and six rounds on the same batch have no such guard.

A key file is signed only on a batch that does not serve three rounds. A party's host (the machine or program, with its store and all processes on that store, that runs it) that is set to three rounds also admits batches of majority Moulin's own version, with the rest of the form, layer and options included, as in its setting. It signs key files on these batches alone, in six rounds. This costs one such batch after each key run.
