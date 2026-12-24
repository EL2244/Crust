# Robust Yedoma: progress

This file proves two results on the progress of [robust Yedoma](exact-robust.md#5-the-theorems) ("the tools file"), the robust form of [Yedoma](yedoma.md). It builds on section 5 of the tools file. Theorem 4 there bounds how many runs it takes a group to obtain its signatures. Its coordinator may also give a batch a short name of eight bytes, and it abandons a batch whose bytes equal those of a kept one. The results proved here underpin that count and the chance of this loss.

By Theorem 1, cheaters cannot choose attempts according to their outcome. Up to a term $`\eta`$, the runs whose stock pass signs with no overflow dominate a binomial count whose rate is the least pass rate of a stock signer, minus a small loss. Any event costs at most $`a`$ of them, and the rest sign. Lemma 3 shows that cheaters cannot steer the short name of a batch onto any of the $`h`$ names that are kept, provided the coordinator tests the name only after the last tally has passed. The probability is at most $`h2^{-64}`$ for a batch with an attempt, and for any other batch it grows with how many hash calls the cheaters make.

In the model, corruption is static, an honest coordinator works over timely links, one run of key generation is fixed, and hash queries are classical. Corollary 2 generalizes Theorem 1 to adaptive corruption and to ML-DSA-44 and ML-DSA-87. Lemma 3 is stated for static and adaptive corruption alike. The static proofs switch to the functionalities $`\mathcal{F}_{\mathsf{prep}}`$ and $`\mathcal{F}_{\mathsf{add}}`$ using step 1 of Theorem 3 in the tools file, at a cost of $`\varepsilon_1`$ (defined in section 1).

## 1. Setting

The model is that of progress in the tools file, with one attempt at a time. *The base* is [Yedoma's proof](yedoma.md), whose letters we keep. Fix one run of key generation, with its $`\rho`$, key and $`\mathsf{kid}`$. Let $`Q`$ count the attempts of batches that go on under it. Let $`\varepsilon_1 = \varepsilon_{\mathsf{run}} + \varepsilon'_{\mathsf{keys}} + n_{\mathsf{set}}N\,\mathsf{Adv}_{\mathsf{EUF}} + 2Q_h2^{-256}`$ be the price of step 1 of Theorem 3 there, and let $`\varepsilon_4`$ sum the terms that the head of Theorem 4 names. A run is *open* from its start until it signs, passes its audit or is given up, and it is *struck* if an event comes while it is open. At most $`a \le 8`$ runs are open at any time, and $`f'`$ bounds the events.

## 2. Outcomes

Let $`p_s`$ bound from below, for each message that callers may approve, the chance that a stock pass signs. Put $`p' = \max(0, p_s - a_0\delta - \varepsilon_{\mathrm{w}})`$. Number the runs from any time that the view of the coordinator so far fixes. Let $`\tau`$ count them up to the one that gives the $`n`$-th signature among them, or all if there is none.

**Theorem 1.** For each $`t \le Q`$,

```math
\Pr[\tau \gt t] \le \mathbb{E}\,\Pr[\mathrm{Bin}(t, p') \lt n + af'] + \eta, \qquad \eta = \varepsilon_1 + \varepsilon_4 + \frac{Q}{\mathsf{k}_{\min}} + \mathbb{E}\min(1, 2Q\varepsilon_{\mathrm{k}}),
```

where the means go over $`\rho`$ and the key. So $`\min(\tau, Q)`$ has mean at most $`\mathbb{E}\min(Q, (n + af')/p') + Q\eta`$. This holds for all choices of cheaters in batches, runs and disputes, and for messages that depend on all that has shown.<sup>proof</sup>

*Proof.* Let the game go on until each open run has closed.
1. *A bad view.* Let $`\mathsf{B}`$ be this event: there are more than $`f'`$ events, or a run is not struck although a message in it or in its audit is missing or malformed, or one of its checks or its audit fails, or it enters Release and gives no signature. $`\mathsf{B}`$ reads the view of the coordinator alone. The proof of (c) and (d) in the tools file bounds its chance by $`\varepsilon_4`$. It remains to bound the event $`\mathsf{E}`$ that $`\tau \gt t`$ and $`\mathsf{B}`$ does not occur, which also reads this view alone.
2. *The functionalities.* An honest coordinator beside the cheaters is one adversary of Theorem 3. Step 1 there gives $`\mathcal{F}_{\mathsf{prep}}`$ and $`\mathcal{F}_{\mathsf{add}}`$, and moves the chance of $`\mathsf{E}`$ by $`\varepsilon_1`$ at most. Fix $`\rho`$ and the key.
3. *Own nonces.* Number attempts as in step 3 of Theorem 10 of the base. In the game $`\mathsf{H}_k`$ each of the first $`k`$ attempts reads a fresh copy of its kept part, a spoil of its own batch shows the copy, and later batches read the original. In $`\mathsf{H}_{k-1}`$ the original is unread when attempt $`k`$ starts, since earlier attempts read copies and an item of a spoiled batch serves no more. So step 4 there applies, as Theorem 3 of the tools file reads it, and $`\mathsf{H}_{k-1}`$ and $`\mathsf{H}_k`$ lie within $`2\varepsilon_{\mathrm{k}}`$.
4. *Late draws.* In $`\mathsf{H}_Q`$ each attempt has a nonce of its own, uniform on $`Y^{1280}`$. $`\mathcal{F}_{\mathsf{prep}}`$ shows it only at a spoil, after which nobody is ready, so the attempt never runs. Names of parts that give no output come before the first pass. By Lemma 4 of the base and Lemma 2 of the tools file, a run reads the nonce first at Top, on the one request that names its message, and audits and accounts read only whether errors and replies were true. So the game may draw the nonce of a run when its Top runs. Let $`X_i = 1`$ if the stock pass on the nonce and message of run $`i`$ signs and no part overflows. For a run that closes with no Top, or never starts, draw $`X_i`$ apart, as 1 with chance $`p'`$. All that fixes which attempt, gate and message run $`i`$ takes has happened before this draw: inputs, spoils, failed tallies, names, silence, strikes and drops. Given all of it and $`X_1, \dots, X_{i-1}`$, we have $`X_i = 1`$ with chance at least $`p'`$, by the proof of Lemma 11 of the base. So $`S_t = X_1 + \dots + X_t`$ dominates $`\mathrm{Bin}(t, p')`$.
5. *The count.* In $`\mathcal{F}_{\mathsf{add}}`$ an honest party passes a check only on true replies with no error, and else sends no more. The test of the coordinator passes an audit with an error with chance $`1/\mathsf{k}_{\min}`$ at most, by Lemma T there, so stop at this event. Take a run with $`X_i = 1`$ that is not struck, off $`\mathsf{B}`$. No message is missing, so its Top has run. Each of its lines before Release lies under a check or its audit, and these pass. So its replies are true, for any summands of the gate, and by Lemma 3 of the base no mark, count or Band refuses it. It enters Release and signs. Each event strikes $`a`$ runs at most, and on $`\mathsf{E}`$ there are $`t`$ runs, of which fewer than $`n`$ sign. So $`S_t \lt n + af'`$ on $`\mathsf{E}`$.

For the mean, sum the bound over $`t \lt Q`$. For each $`\rho`$ and key the first terms sum to at most $`Q`$, and to at most the mean of a negative binomial count. □

**Corollary 2.** Theorem 1 holds in two more settings.<sup>proof</sup>
- *Adaptive corruption,* in the game of [the file on robust signers](robust-seeds-adaptive.md#7-names-and-progress). Read $`\varepsilon_4`$ as in Theorem 4 there, $`\varepsilon'_{\mathsf{tab}}`$ for $`\varepsilon'_{\mathsf{keys}}`$, and $`Q(2\varepsilon_{\mathrm{k}} + 3\varepsilon_{\mathrm{w}})`$ for $`2Q\varepsilon_{\mathrm{k}}`$.
- *ML-DSA-44 and ML-DSA-87,* and the fresh part beside the low part, with [the constants and rules of that file](other-sets-yedoma.md#6-the-theorem).

*Proof.* In the first setting take steps 1 to 5 of [Theorem 1 there](robust-seeds-adaptive.md#4-robust-yedoma) for steps 2 and 3, on the fixed run of key generation, so with no guess. In step 1 there, before $`\mathsf{G}_0`$, stop also when the test of the coordinator passes an audit with a tested wire that is not zero. When it forms the root, all senders have committed on one digest, its test is that of a sender $`v`$ that is honest at this time, and $`C' = C`$ in runs. So the proof of Lemma 2 (a) there gives $`1/\mathsf{k}_{\min}`$ for each audit. From step 2 on this stop reads $`\chi`$, so checks and audits pass only at $`\chi = 0`$.

A halt counts as $`\mathsf{E}`$ up to step 5 there, where it costs $`3\varepsilon_{\mathrm{w}}`$ for each attempt. Then $`\mathsf{V}`$ holds the key and one draw for each attempt, which nothing else reads. It reads the draw of a run first at the closing of a bundle of Top, and the time and target of each corruption are further choices in step 4.

In the second setting Lemma 8′ serves in step 3, and Lemmas 3, 4 and 11 hold there. The stock pass holds the test on $`c\mathbf{t}_0`$. A close at this test or at a reply with no name is a refusal, so the lines of Top lie under its audit in step 5. □

## 3. Short names

The last digest of a batch closes the chain $`g_r = H'(\texttt{chain}; \mathsf{le}_2(r) \Vert g_{r-1} \Vert e_r)`$ on the replies $`e_r`$ to places. Commitments, roots, entries and preimages stay outside it. A batch starts with the call for its salts, and $`h`$ counts the batches that are kept then. The tools file and [section 9 of the specification](../specs/exact-robust.md#9-the-coordinator) have the next rule. **The coordinator tests the eight bytes only after its pass of the last tally.** With a test before the verdict a cheater could hash about $`2^{64}/h`$ last messages of its own, and so end a failed batch with no event.

**Lemma 3.** Off $`\varepsilon_1`$, read as in Corollary 2, and $`N_bQ_h2^{-503}`$ in all, a batch with an attempt ends on eight bytes of a kept batch with chance at most $`h2^{-64}`$, whatever cheaters do, under static or adaptive corruption. For any other batch the chance is at most $`(q_b + 1)h2^{-64}`$, for $`q_b`$ calls of $`H'`$ by cheaters from its start on.<sup>proof</sup>

*Proof.* The test follows a pass of the last tally, so the view is true. One batch is open at a time, so the names that are kept at the test are among the $`h`$, which are fixed at its start. Let $`r^\ast`$ be the last round with an input, a note, a sum place or a list, which is the round of the lists of the link, and let $`\tau^\ast`$ be the time at which its last message is sent. Later rounds hold kept and open places only. Their true replies follow from the streams, the messages up to $`\tau^\ast`$ and $`H'`$, so these fix the inputs $`x_r`$ of the chain on a view that passes.

Let the late entries of [the program](../specs/yedoma.md#5-a-batch) open for round $`r_1`$. No side of a tie and no bit of a number stands later, and no factor reads a reply, so $`r^\ast = r_1 + 4`$ by [the calls of the link](../specs/seed-engine.md#4-the-link). The rounding starts with [the total of its operands](../specs/yedoma.md#3-circuits-on-lines). Each of the columns 0 to 4 holds two or more vectors, and column 0 holds a digit that a dealer enters in round $`r_1`$. The last adder of a column reads all its members, so the last carry out of column $`i`$ is kept in round $`r_1 + i + 1`$ or later. At $`i = 4`$ this is a round $`r^\circ \gt r^\ast`$, in which an attempt keeps a bit on each of its 1,536 lines.

Each of these bits has a mask of its own with a piece at a set $`U \supseteq C(\tau^\ast)`$, and no honest party has sent round $`r^\circ`$ at $`\tau^\ast`$. So their replies in $`e_{r^\circ}`$ are uniform given all that has shown at $`\tau^\ast`$ (by (P2), or by [Lemma 5 on hidden pieces](robust-seeds-adaptive.md#3-four-tools)), and a call before $`\tau^\ast`$ equals $`x_{r^\circ}`$ with chance at most $`2^{-1536}`$. Off this event $`g_{r^\circ}`$ is uniform, so such a call equals $`x_{r^\circ + 1}`$ with chance $`2^{-512}`$, and so on through fewer than 256 rounds, the cap for [programs on slots](../specs/seed-engine.md#9-slots), which binds each firm batch, since its terms have $`f + 1 \ge 2`$ slots. Then the last digest is uniform given all at $`\tau^\ast`$.

For any batch, the chain starts at a name with fresh honest salts, so in the same way no call before its start holds one of its inputs. The last input is called first by a cheater or by honest code, and each such call gives uniform bytes. □

## 4. Limits

When the streams are expanded with AES, the term $`Q\eta`$ is above 1 at $`2^{64}`$ signatures: $`\eta`$ then holds [the term for AES](yedoma.md#6-the-theorem), $`2^{-36}`$ or more, and $`Q`$ is over $`2^{66}`$. At that many signatures it is the tail bound of Theorem 1 that applies.

Both results are proved in the progress model of the tools file, with classical hash queries and attempts made one at a time. [The specification](../specs/exact-robust.md#9-the-coordinator) gives work further ways to end with no event, and the model leaves them out: the coordinator drops work if it cannot form the case or statement of a prover, cannot continue a search, or comes across a program that the engine refuses.

As specified, a run also closes unaudited if SampleInBall needs more than 256 bytes. A false term of Top can aim at such a $`\tilde{c}`$, with probability [about 2<sup>−425</sup>](yedoma-as-specified.md#5-the-theorem) each time $`H`$ is called on uniform bytes.

The probability $`p_s`$ is a property of $`H`$ and the key.
