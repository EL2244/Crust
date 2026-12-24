# Talk does not lower the price of local tests

*A lower bound on proofs.* In this file, [the case of local tests](reject-gauss.md#local-tests-need-no-free-inputs) is extended to protocols that only send messages, with any number of rounds and in honest play, when the proof simulates these messages statistically. That file supplies the notation, and "step $`n`$ there" denotes a step of its proof.

With local Gaussian nonces at the reference widths, messages alone cannot push local tests below 60,000 attempts at $`T = 17`$, in honest play and under a key-free proof that simulates the transcript statistically. Here an attempt means one nonce meeting one challenge. Any number of rounds, public coins, noisy scores and public rotations of committed pieces leave the bound intact. By contrast, a joint test on [checked inputs](reject-checked.md) needs 21 or so attempts at $`T = 17`$ and has a bound of 15. Two ingredients take [Glaze](../../ideas/test-hidden/glaze.md) into the joint regime: hash-based proofs that the scores are honest draws, and a secret exponential computed in MPC. The exponential has to be backed by an engine (the machinery that computes the secret test) and by a pool of prepared material for each signer set, either under an assumption further from the standards or at far more bytes.

Rather than compute the exponential, the signers might open noisy scores, talk over many rounds, toss public coins, rotate their committed pieces publicly and decide in the open. Within the model that follows, none of these drives the count below the bound for local tests. In that model a proof of a joint test must draw on one of two things:

- a step that no individual signer can send, like a call to an ideal functionality or a dealt secret;
- messages that hide their content only computationally.

The argument goes like this. Start from a fixed transcript of a protocol that only sends messages. Since a message restricts only the party that sent it, the parties' states stay independent once we condition on the transcript. The coalition of all signers other than $`j`$ sees all of that transcript. On every passing transcript, $`j`$'s response is then required not to depend on $`j`$'s key part: it must come from key parts that make it unlikely just as often as from typical key parts. All $`T`$ signers face this requirement on the same transcript, and by independence the $`T`$ requirements multiply. A joint test gets around the bound, as its pass probability is not a product of this form: it can fall short only where many signers hold such key parts at the same time, an event much rarer than the error.

## The model

Theorem 1 is no attack: it bounds proofs, limiting what a key-free proof can show about a protocol in this model.

Conditions 1, 2, 3 and 7 stay as in [the model for free inputs](reject-gauss.md#the-model). Each party has a key part and a piece held by no other party, and the fractions $`\alpha_{jm}`$ are fixed beforehand, independently of the data and the messages. $`\mathsf{pub}`$ includes every public coin, and also every string shared by two or more parties, pair keys and replicated pieces among them, since every coalition holds these. The coordinator is a member of every coalition, and its coins are in $`\mathsf{pub}`$ as well. Any distribution of the data is allowed, countable or otherwise, as the proof fixes the data and then integrates. Conditions 4 to 6 give way to the following.

- **(P4) Plain test.** Party $`j`$ has private coins, independent of all else. Each message is a function of $`\mathsf{pub}`$, the earlier messages, and the state and coins of its sender. Who speaks next may depend on the messages so far. The transcript $`\pi`$ lies in a countable set and says whether the attempt passes. A pass has chance $`p`$ and shows each $`\mathbf{z}^{(j)}`$.
- **(P5) Honest play.** All parties follow the protocol. So the bound holds however well inputs are checked.
- **(P6) Key-free proof.** Fix $`j`$, the data, and the states and coins of the others. Let $`F_\mathbf{u}(\pi, \mathbf{z})`$ be the density of a passing transcript and of $`j`$'s response when its key part is $`\mathbf{u}`$. A simulation $`G(\pi, \mathbf{z})`$ reads the data and the others' states and coins. The mean of $`\sum_\pi\int(\sqrt{F_\mathbf{u}} - \sqrt{G})^2`$ is at most $`\varepsilon p`$.

$`\pi`$ does not contain the messages that open the commitment. The usual simulator obtains them from the response, the challenge and $`\mathbf{t}`$, and leaving them out cannot make the error larger. Messages, the choice of the next speaker and decisions to pass may read another party's opening, or $`\mathbf{t}`$, only through the challenge.

As in [the bounds on joint nonces](joint.md#2-model), a protocol is *plain* when it is made up of messages and contains no call. (P4) admits ideal commitments, ideal proofs of knowledge, private channels and a toss with a public result: in honest play, each of them appears as a message from one sender or as a public coin. Each message of $`j`$ goes to another party or to the coordinator, which puts it in view of the coalition. Proofs against active corruption cover honest play too: (P5) excludes none of them.

## The theorem

**Theorem 1.** Let conditions 1, 2, 3, 7 and (P4) to (P6) hold. Take $`x`$, $`L`$, $`\Gamma`$ and $`\kappa`$ as in the theorem on free inputs, with $`Tx \lt 1`$. Then<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Main.lean)</sup>

```math
p \le \frac{1}{1 - Tx}\Big(\frac{e^{-\kappa}}{1 - x}\Big)^T .
```

The bound is identical to the one for local tests, so the counts 66, 1,500 and 60,000 at $`T = 9`$, 13 and 17 stand.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Main.lean)</sup> A public check on the sum of the responses, a norm bound for instance, is plain as well. The signers open bits until the check is decided; this ends with probability 1 if the check's boundary has measure zero, and since the bits are functions of the responses, the error does not change. The local case can thus drop its clause "no further check on the sum".<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Check/Main.lean)</sup> A check of this sort reads neither $`\mathbf{t}`$ nor $`\mathbf{w}`$, and so, of the checks in ML-DSA signing, the norm bound on the response is the only one that qualifies.

*Proof.* Fix the data. All sums over $`\pi`$ run over passing transcripts.

1. *Rectangles.* Let $`m_j^\pi(\mathbf{u}, \mathbf{y}) \in [0, 1]`$ be the chance over $`j`$'s coins that $`j`$, given the earlier messages of $`\pi`$, sends each of its messages in $`\pi`$. By induction over the messages, the chance of $`\pi`$ given all states is $`\prod_jm_j^\pi`$. So $`\sum_\pi\prod_jm_j^\pi \le 1`$ at every tuple of states. Let $`\bar{m}_j^\pi`$ be the mean of $`m_j^\pi`$, and $`\bar{m}_{-j}^\pi = \prod_{i \ne j}\bar{m}_i^\pi`$. Then $`p`$ is the mean of $`\sum_\pi\prod_j\bar{m}_j^\pi`$ over the data.
2. *Average.* Step 1 there, at each pair $`(\pi, \mathbf{z})`$, averages over the others' states and coins. It leaves $`F_\mathbf{u}(\pi, \mathbf{z}) = \bar{m}_{-j}^\pi\varphi(\mathbf{z} - \mathbf{v})m_j^\pi(\mathbf{u}, \mathbf{z} - \mathbf{v})`$. Let $`e_j^\pi`$ be the error at $`\pi`$, integrated over $`\mathbf{z}`$ and averaged over key parts. The sum of these over $`\pi`$ has mean at most $`\varepsilon p`$.
3. *Weigh.* Step 2 there gives $`(\mathbb{E}F_\mathbf{u})^{1/2} \le \mathbb{E}[W\sqrt{F_\mathbf{u}}] + (1 + \sqrt{V})\sqrt{\bar{e}}`$ at each $`(\pi, \mathbf{z})`$, before any bound on $`F_\mathbf{u}`$ is used.
4. *Make it linear.* By Cauchy and Schwarz, $`(\mathbb{E}[W\sqrt{F_\mathbf{u}}])^2 \le \mathbb{E}[We^{-\chi Y/2}] \cdot \mathbb{E}[We^{\chi Y/2}F_\mathbf{u}]`$. For a function $`m`$ of the state let $`\mathcal{M}_j(m)`$ be the integral shown below. It is the integral of $`m`$ against a measure on states that reads only the data. Since $`\varphi(\mathbf{z} - \mathbf{v}) \le \varphi(\mathbf{z})e^{-\chi Y}`$, its mass $`\mathcal{M}_j(1)`$ is at most $`\mathbb{E}_\mathbf{z}(\mathbb{E}[We^{-\chi Y/2}])^2`$, which step 3 there bounds by $`U_j`$.
5. *One transcript.* Square item 3 with $`(a + a')^2 \le a^2/(1 - x) + a'^2/x`$ and integrate over $`\mathbf{z}`$. With $`a_j^\pi = \mathcal{M}_j(m_j^\pi)/(1 - x)`$ this reads $`(\bar{m}_j^\pi - a_j^\pi)_+\bar{m}_{-j}^\pi \le (1 + \sqrt{V})^2e_j^\pi/x`$. A product exceeds another by at most what each factor adds, so $`\prod_j\bar{m}_j^\pi \le \prod_ja_j^\pi + \sum_j(1 + \sqrt{V})^2e_j^\pi/x`$.
6. *All transcripts.* By Tonelli's theorem, $`\sum_\pi\prod_j\mathcal{M}_j(m_j^\pi)`$ is the integral of $`\sum_\pi\prod_jm_j^\pi \le 1`$ against the product of the $`T`$ measures. So it is at most $`\prod_jU_j`$, and step 6 there bounds this by $`e^{-\kappa T}`$. Since $`(1 + \sqrt{V})^2\varepsilon = x^2`$, the errors add up to at most $`Txp`$. $`\square`$

```math
\mathcal{M}_j(m) = \int \mathbb{E}\big[We^{-\chi Y/2}\big] \cdot \mathbb{E}\big[We^{\chi Y/2}\varphi(\mathbf{z} - \mathbf{v})\,m(\mathbf{u}, \mathbf{z} - \mathbf{v})\big]\,d\mathbf{z} .
```

The local case has nothing like item 4: there each $`m_j`$ is bounded by 1. That bound is too expensive in a sum over transcripts, whereas with a bound linear in $`m_j^\pi`$ the transcripts can share one total.

**Corollary 2 (many challenges).** Let the data hold $`J`$ challenges for one nonce, and let each passing transcript name one. Then $`p`$ is at most $`J`$ times the bound, at the same $`\varepsilon`$.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Main.lean)</sup>

*Proof.* Take one family of measures $`\mathcal{M}_j`$ for each challenge, and read items 2 to 6 at the challenge that $`\pi`$ names. The errors are summed over all transcripts once. $`\square`$

### Talk across attempts

Several attempts that interact with one another, one of which is released, fall under the same sorting. In this setting the data hold $`J`$ challenges, and a map fixed beforehand assigns to each challenge the piece of each party that it meets. At the challenge that a passing transcript names, all other pieces count as coins, and the whole is assumed to satisfy (P6). A pass has probability at most $`JB`$, where $`B`$ is the bound of Theorem 1.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Block/Main.lean)</sup> The quantity $`J`$ is the number of challenges, each together with its pieces, that a transcript can name. In Corollary 2 they all meet one nonce; in a block of $`J`$ attempts, each of them meets fresh pieces. As a result, blocks drawn whole need at least $`1/B`$ attempts per pass.

For a run that stops at its first pass, the bound is weaker. Assume every attempt meets fresh pieces and the run as a whole satisfies (P6). As the errors are summed once, the probability that the run passes within $`k`$ attempts is at most $`k(1 - Tx)B + Tx`$. The expected length of the run equals the sum over $`k \ge 0`$ of the probability that it goes on beyond $`k`$, and this sum is at least $`(1 - Tx)\sum_k(1 - kB)_+ \ge (1 - Tx)/2B`$. At $`T = 17`$ this means 26,000 attempts rather than 60,000.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Block/Run/Main.lean), with no calls, for runs cut after 60,000 attempts or more</sup> No protocol attaining this factor is known to us.

These counts do not translate into counts of pieces or bytes, since a piece that is still untested can be kept. Picture the signers running the local cut in turn, with only those that have already tested drawing fresh pieces after a refusal, and the new sum receiving a new challenge. This way each piece is tested once and each nonce meets one challenge. The error in honest play barely changes. For $`T = 17`$ and a flat spectrum, a signer's probability of keeping lies about $`2^{-57}`$ below the level $`g`$ of its cut, as a root mean square over key parts, and so its bits add at most about $`2^{-97}`$ across all refused attempts.<sup>sketch; [computed](../../code/calc/variants/reject_talk.py)</sup>

Like the plain cut, such a run meets roughly 90,000 challenges, yet a signer draws only about 10,800 pieces, averaged over the positions in the order.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup> Against cheaters and for straight-line reductions, [Proposition B3 on several challenges](../rime-variants.md#93-several-challenges-on-one-nonce) requires that the cheaters have no pick among the challenges on an opened piece. Every bit then needs a proof, and every fresh piece and coin has to be bound before the kept pieces are opened.<sup>[proof](reject-talk-steps.md#4-unproved-words) for unproved bits; [sketch](../kept-pieces.md#2-the-host-goes-first) that proofs and binding ahead serve where one signer tests first</sup> Ideal proofs and commitments are within (P4). [A file on kept pieces](../kept-pieces.md#2-the-host-goes-first) handles this case for Rime and sketches a proof. With a longer order of signers, the run is [an idea](../../ideas/test-split/kept-pieces.md).

In runs like these, which pieces meet a challenge is decided by the messages. If no message in $`\pi`$ has read a piece, that piece is as good as a fresh one. When every piece that an attempt meets, whether new or kept, is unread at the time the messages name it, the bound for a run holds as a count of challenges. Should each attempt also use up a piece, a signer draws at least $`1/T`$ of that count, as an average over signers,<sup>[proof](reject-talk-steps.md#2-unread-pieces)</sup> or 1,500 pieces at $`T = 17`$.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup> Pieces that move in public are handled in [another file](reject-kept.md): the count of challenges remains valid for them if each is fresh when it meets a challenge, and their number is bounded only for rules whose keeps are exact. Any other reuse leaves us without a bound on pieces. A fixed map does not supply one either: with two pieces per signer, the possible choices make $`J = 2^T`$ challenges, and $`JB`$ is above 1 at $`T = 9`$, 13 and 17.

## Calls

A *call* is one instance of an ideal functionality, with independent coins, memory of its own and countable outputs. This is wider than the calls of the bounds on joint nonces. Up to Corollary 4 a call only helps the test. It may read the states of its parties, but it holds no key part and no piece of its own, so each response is still masked only by its signer's piece. Like a message, it reads openings and $`\mathbf{t}`$ only through the challenge. The boxes that fit (P4) count as messages and not as calls, and a secret that was dealt or made ahead in unequal parts that depend on each other, such as a transfer or a triple, counts as a call of each attempt that uses it.

The parties of a call are all that may give it a value or get one from it in some run. Join two signers by an edge if some call has both among its parties, so that the graph is fixed ahead. In (P6) for $`j`$, let $`\pi`$ also hold each output to a party other than $`j`$.

**Corollary 3.** Allow calls, and let $`I`$ be a set of signers with no edge inside and $`\lvert I\rvert x \lt 1`$. Then<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Calls/Main.lean)</sup>

```math
p \le \frac{1}{1 - \lvert I\rvert x}\prod_{j \in I}\frac{U_j}{1 - x} .
```

Here $`U_j`$ takes the last bound on $`I_j`$ of step 4 there, which holds for every challenge. For equal pieces each $`U_j`$ is at most $`e^{-\kappa}`$, with the $`\kappa`$ of all $`T`$ signers. For any split, Theorem 1 holds with $`\lvert I\rvert`$ in place of $`T`$. If $`Tx \lt 1`$ and the graph varies with the data and always has such a set of one size, $`1 - Tx`$ replaces $`1 - \lvert I\rvert x`$, for equal pieces or in the form for any split.

*Proof.* Move the states and coins of the parties outside $`I`$ into the data. They are independent of the states in $`I`$, and each coalition of all but $`j \in I`$ holds them. A call has at most one party $`j`$ in $`I`$. Let $`j`$ run the call on coins of its own, and list the outputs to the other parties as messages of $`j`$. The data and the listed values fix the inputs of these parties. A call with no party in $`I`$ sends messages as a party with no state, whose factor rides along in each product. The joint distribution of all views stays, each listed output is known to a party outside $`I`$, and the protocol among $`I`$ is plain. Item 2 needs only the average over what the others hold, and dropping values from a view cannot raise the error. The fractions of the variance in $`I`$ sum to at most 1. $`\square`$

**Corollary 4 (calls that the transcript chooses).** Let $`Tx \lt 1`$, and let the messages fix which calls run and who takes part in them. Take $`D`$ sets of signers of one size, so that each passing transcript leaves one of them in which no call has two parties. Then $`p`$ is at most $`D`$ times the bound of Corollary 3 for that size, with $`1 - Tx`$ in place of $`1 - \lvert I\rvert x`$, for equal pieces or in the form for any split.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Calls/Main.lean)</sup>

*Proof.* Sort the passing transcripts into $`D`$ classes by such a set, as Corollary 2 sorts them by challenge. Fix a class, its set $`I`$, and the states and coins outside $`I`$. Along a transcript of the class each call has at most one party in $`I`$, so item 1 factors as in Corollary 3, and the chances of the class sum to at most 1. The class is read from messages, which each coalition sees. So the error of $`j`$ splits among the classes, and all errors add up to at most $`T\varepsilon p`$. $`\square`$

**Corollary 5 (calls that hold key parts or pieces).** On a fixed graph, let calls also hold key parts and pieces of their own, drawn as in condition 2, with fractions that sum to at most 1 over all parties and calls. A party or a call may hold none, if the fractions of each sum below are positive. The opening of a call's piece stays out of $`\pi`$, and nobody reads it except through the challenge. A call that adds its piece to the response of $`j`$ in secret, or deals $`j`$ a share, has $`j`$ as a party, even if it acts only there. Let a coalition know what a call among its own members holds. Write $`\mathbf{u}^{(j)}`$ and $`\mathbf{y}^{(j)}`$ for the sums over signer $`j`$ and the calls that have $`j`$ as a party. A pass shows the whole response, so all but $`j`$ together see $`\mathbf{y}^{(j)} + c\mathbf{u}^{(j)}`$. Read condition 7 and (P6) with these sums, where (P6) also fixes what the coalition knows of the calls, and the simulation may read it. Then Theorem 1 holds with $`\lvert I\rvert`$ in place of $`T`$, as in Corollary 3 for any split.<sup>proof; [Lean](../../lean/LowerBounds/Reject/Talk/Calls/Held/Main.lean) for finitely many calls</sup>

*Proof.* No call has two parties in $`I`$, so the sums of two signers in $`I`$ share no term. They are independent, and their fractions add up to at most 1. A term of a sum of independent Gaussians is a fixed multiple of the sum plus a rest that is independent of the sum. So $`j`$ holds its two sums as its state and the rests as coins, and it runs its calls as in Corollary 3. What the calls with no party in $`I`$ hold moves into the data, since each coalition of all but $`j \in I`$ knows it. $`\square`$

For small sets the bound is weak: 1.1 attempts at $`\lvert I\rvert = 1`$, 5.6 at 5 and 33 at 8.<sup>[computed](../../code/calc/bounds/reject-pieces.py)</sup> One call that spans all parties and holds key and nonce behaves like one signer, and so the 15 that Table 1 gives for a complete graph holds only for calls that do no more than help the test.

## What follows

**The need for a joint step.** Under a statistical proof, checked inputs cut the count from 60,000 to about 21 only in combination with a step that cannot come from one signer.

Under a secret test, the cost of [inputs bound before the challenge](reject-gauss.md#inputs-bound-before-the-challenge) and of public rotations of bound pieces is not known. Under a plain test they leave the bound where it is: at fixed data, a piece rotated within its polynomials is itself an independent Gaussian piece. [Dealt tokens](../../ideas/walls/dealt-tokens.md) form one call that spans all signers.

**Pairs that must be able to meet.** With equal pieces at $`T = 17`$, each signer in $`I`$ multiplies the cost by 1.91. As a yardstick we use 100 kB per signer and signature. If each signer sends [750 bytes for a fresh piece](reject.md#7-the-gap) in each attempt, a design is then limited to 133 attempts. This gives $`\lvert I\rvert \le 7`$ at the reference widths, or 8 at the best first width or with both widths free and no steering, where the verifier's refusals are counted. Turán's theorem then forces at least 13 edges on the graph, or 10. Whether so few suffice is not settled here.

On a flat spectrum, joint cuts on three triples and four pairs (13 edges) need some 1,600 attempts. One call spanning 11 signers also leaves $`\lvert I\rvert = 7`$ and needs about 570. However the variance is split, the sizes are 9 and 10 and the graph must have at least 8 edges, or 7.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup>

For calls that hold key parts or pieces, these last figures are the only ones that apply. In the model, eight edges get under the 133 attempts on random challenges, as shown below. The graph links the parties of each call across all its runs, and takes no account of the calls within an attempt or of [their bits](call-bits.md).

The effect of a few bits can be large: in honest play, [a dealt coin on 32 values](masked-sharing.md#5-what-follows) needs about 100 attempts.<sup>[estimated](../../code/calc/variants/masked_sharing_calls.py)</sup> The yardstick places no comparable limit on attempts when [kept pieces](#talk-across-attempts) are used.

**Calls chosen by the transcript** are bounded by Corollary 4, which is weaker. Any call of two signers meets one of eight fixed pairs, and we leave that pair out. So on equal pieces 8 sets of 15 signers give 2,000 attempts for one such call, and 28 sets of 13 give 155 for two. Staying within the yardstick at the reference widths then takes three such calls in some attempts, or a larger call. Whatever the split, the counts are 1,100 and 52, so two calls are needed.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Calls/Main.lean)</sup> These counts hold for attempts that carry nothing over; in a run that does carry something over, the count includes all calls up to the pass.

Being able to choose the calls does help, so counting calls per attempt is no substitute for the graph. To give an example, let $`R_j`$ denote the ratio of the key-free density to the true density at $`j`$'s response.

- The signers say in turn whether they keep their states, each with chance $`\min(1, gR_j)`$.
- The first two that do not keep, $`i`$ and $`j`$, run one call of two parties. It passes with chance $`\min(1, g'R_iR_j/((1 - gR_i)(1 - gR_j)))`$.
- Later signers cut at a level $`g''`$.

An attempt makes at most one call, and its graph is complete. On equal pieces, it passes more often than one fixed edge allows.

**Calls holding a piece** gain more, and even more when they hold a key part too. No bound but Corollary 5 applies to them. Let each of eight fixed pairs run a call that draws one piece, shows one response for the pair and then cuts on it. The piece is unknown to both parties, which gives the nonce [jointly secret parts](reject-gauss.md#the-ways-out), and nine cuts decide rather than seventeen. If each party keeps a hard key part of its own, a pass comes after some 420 attempts on a flat spectrum.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup>

In addition, let each call hold the only key part of its pair: a hard one, which the two may share modulo $`q`$. The 17 parties now behave like nine signers, and any coalition of 16 is still without a hard part.<sup>[proof](reject-talk-steps.md#1-what-enters-the-model)</sup> With nine equal pieces and the shortest hard key parts, the local cut passes at least once in 250 attempts for every challenge.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Mldsa.lean)</sup> Its rate on [the worst of 100 random ones](reject-gauss.md#how-tight-is-it) is about one pass in 92.

Both 250 and 92 lie below the 340 attempts that eight pairs need at least on equal pieces. With eight edges, 92 is also under the 133 attempts allowed by the yardstick, while calls that only help the test need 13 edges on equal pieces. These are figures in the model: they leave out the verifier's refusals and the bits of the calls, and they stay above the 66 of Corollary 5.

| Calls at $`T = 17`$ | Graph | At least | Enough, about |
|-|-|-|-|
| none: local cuts | empty | 60,000 | 90,000 |
| one fixed pair | one edge | 31,500 | 61,000 |
| the first two that do not keep | complete | 2,000 | 25,000 |
| all that do not keep, paired in turn | complete | 15 | 3,900 |
| eight fixed pairs | eight edges | 340 | 4,200 |
| one call among all | complete | 15 | 21 |
| eight fixed pairs, whose calls hold the pieces | eight edges | 66 | 420 |
| the same, with one key part in each call | eight edges | 66 | 77 |

**Table 1.** Attempts for one pass at error $`2^{-64}`$ and the reference widths.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup> The first six rows have equal pieces and calls that only help the test. The last two have the bound of Corollary 5, and a pair's piece holds 2/17 of the variance in the first and 1/9 in the second. The bound 15 and the count 21 are those for [checked inputs](reject-checked.md), and 21 holds for every challenge. The other counts in the last column take a challenge with a flat spectrum, which condition 1 allows. A fixed pair runs the joint cut on its two ratios, and the other signers cut alone. The third row has $`g = 0.435`$, $`g' = 0.028`$ and $`g'' = 0.51`$, and the fourth $`g = 0.045`$ and $`g' = 0.329`$, where an odd one out passes with chance $`\min(1, 0.465R_j/(1 - gR_j))`$.

**Many unaided signers exchanging only messages.** With FROST, many unaided signers sign in kilobytes and milliseconds. We look at this setting under the following assumptions:

- linear algebra and [random oracles under classical queries](reject-oracle.md);
- KEMs, commitments and proofs as ideal boxes, with no oblivious transfer and no computing on ciphertexts;
- a nonce that is a sum of pieces.

The variances hidden by the signers then sum to at most the whole ([Theorems 1 and 2 on joint nonces](joint.md#4-messages-alone), at degree 1), as condition 3 requires. We also assume:

- independent Gaussian pieces;
- independent and hard Gaussian key parts;
- one challenge per nonce;
- an open $`\mathbf{w}`$ that messages read only through the challenge;
- a key-free proof.

At $`T = 17`$, Theorem 1 combined with the verifier's refusals then forces 10,000 attempts or more at the best first width, and 4,900 with both widths free and no steering.<sup>[proof](reject-counts.md#1-free-widths), with hashes as ideal boxes, the second count on premise (V′); [computed](../../code/calc/bounds/reject-counts.py)</sup> If each attempt brings a fresh piece of 750 bytes, the second count translates into 3.7 MB, which is 37 times the yardstick, for a signer whose pieces have deviations of 330 or more on the first block and whose messages fix the high bits of the exact image. This count leaves out a signer that opens last, and also openings rounded to a grid.<sup>[proof](reject-counts.md#2-the-bytes-of-an-attempt); [computed](../../code/calc/bounds/reject-counts.py)</sup>

About half of the count for [talk across attempts](#talk-across-attempts) has been proved. If the kept pieces are only unread ones and each attempt consumes one, then 150 pieces remain on average over signers, with both widths of the sum free, equal in all attempts, and no steering.<sup>[proof](reject-talk-steps.md#2-unread-pieces) on [premise (V′)](reject-counts.md#1-free-widths); [computed](../../code/calc/bounds/reject-pieces.py)</sup> Their size is 112 kB only if each consumed piece has been opened: a signer that redraws unilaterally can form the challenge from what the others open and send nothing for a piece that it refuses. [The same count over the other 16 signers](reject-talk-steps.md#2-unread-pieces) comes out at 62 kB with both widths free and no steering, within the yardstick, and at 446 kB at the reference widths.<sup>computed: [free widths](../../code/calc/bounds/reject-pieces.py), [reference widths](../../code/calc/variants/reject_kept_cells.py)</sup> At the reference widths, and with the signer that opens last holding a tenth of an equal share, the runs we found open 3.0 MB of pieces with tests in turn and no moves, and 0.94 MB with exact moves by parts (3.4 and 1.07 MB at a half). These counts do not include a rule that repairs its keeps, which opens 370 kB. When both widths are free and there is no steering, the first two open 35 and 11 MB (40 and 13).<sup>sketch; computed ([cells](../../code/calc/variants/reject_kept_cells.py), [runs](../../code/calc/variants/reject_kept.py))</sup>

At the reference widths [public moves](reject-kept.md#4-pieces) leave much the same count (420 kB); with both widths free and no steering, where tests and refusals multiply (on a modelled rate of hints), they leave 4.9 MB. The supporting argument is a sketch, valid under three conditions:

- a signer steps once for each challenge;
- it does so at a rate of $`2^{-8}`$ or more, on a piece within $`2^{-17}`$ of fresh and a key part whose density the past has raised by under 0.1%;
- each keep and each yes are as exact as a release.

[Lanes](../../ideas/test-split/kept-pieces.md), a form with grids and proved bits, remain far above the yardstick at 17 signers for $`2^{64}`$ signatures, at about 30 MB in 120 rounds.<sup>[estimated](../../code/calc/variants/kept_pieces_costs.py)</sup>

If no proof is given for the bits, a straight-line reduction whose error is bounded in each attempt given its past leaves [at least 2,600 pieces for each of 16 signers](reject-talk-steps.md#4-unproved-words) with both widths free and no steering, which averages 1.8 MB over all 17.<sup>sketch; [computed](../../code/calc/bounds/reject-pieces.py)</sup> We have not bounded the bytes for other kinds of reuse.

Three kinds of input have no count here: pieces of other shapes, nonces of degree 2 or more, and key parts that depend on each other. The last matters at 17 of 25, where Shamir shares and [share estimates](reject.md#9-where-designs-stand) lie outside or beside the class. [A further file](any-law.md) gives counts for pieces of any distribution and for linear Gaussian sharings.

## Why each condition?

- **Simulation of the transcript by the proof.** If simulating the responses were all the proof had to do, the signers could open their scores bit by bit, form a coin by adding one random share from each signer, and carry out the joint cut publicly. At $`T = 17`$ this cut passes at least once in 22 attempts.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Witness/Open.lean)</sup> The key parts then follow from the scores and the coin. The coin has to arise from messages: if it were in $`\mathsf{pub}`$, even the responses could not be simulated.
- **No message reads an opening.** Consider openings that each contain two salts from the sender's coins. Each signer sends its rounded score padded with the first salt, while the second salts sum to a coin. A verdict reading the salts runs the same joint cut, and without the openings the transcript admits a key-free simulation. Because the openings reveal the scores, this too is not a design.
- **Statistical simulation.** An encryption-based engine sends nothing but messages, yet their content is hidden only computationally. For this reason Glaze's ring-LWE engine lies outside the class.
- **Independent coins.** A single dealt token beats the bound in honest play, passing [once in about 12,600](reject-gauss.md#local-tests-need-no-free-inputs) attempts.<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup>
- **All but one in the coalition.** A helper outside every coalition is able to gather the states and run the joint test.
- **A call keeps its own memory.** A functionality that collects each signer's state in a separate visit and afterwards hands the coordinator the bit of the joint test counts as a single call, whose parties are all the signers.

## Limits

- The theorem places a bound on key-free proofs in the Gaussian model without breaking any scheme. Its counts depend on the reference widths and on the heuristic that every key part must be hard. The other [ways out](reject-gauss.md#the-ways-out) stay available: a hidden $`\mathbf{w}`$, a jointly secret part of the nonce, pieces shaped along the key part, key parts that are dependent or screened, simulators that read $`\mathbf{t}`$, a cap on signatures, and more than $`T`$ signers.
- Corollaries 3 and 4, along with the counts on equal pieces and the 13 or 10 edges, cover only calls that themselves hold neither a key part nor a piece. For calls that do hold one, Corollary 5 gives a bound on a fixed graph. No bound is given here for such calls when the transcript chooses them.
- These are counts of challenges. They translate into counts of pieces and bytes only when every attempt draws a fresh piece from every signer. If every piece is still unread when an attempt reaches it, and every attempt consumes one, a fraction $`1/T`$ of the count for a run holds on average over signers. [Exact moves](reject-kept.md) get a count from a sketch. For other reuse the question is unresolved. A count of this kind measures bytes only if every consumed piece has been opened, and a signer that opens last evades it.
- The counts apply to attempts that pass nothing from one to the next. The counts of Theorem 1 and of Corollaries 3 and 5 extend to blocks drawn whole, and roughly half of each is proved for a run on fresh pieces that communicates across attempts and stops at its first pass. In both cases the argument holds with $`\lvert I\rvert`$ in place of $`T`$, provided one fixed graph covers the calls of all attempts: the proofs of Corollaries 3 and 5 then turn the whole block or run into a plain protocol among $`I`$, and [the sorting across attempts](#talk-across-attempts) applies to it.<sup>proof</sup> At $`T = 17`$, such a run takes at least 2,700 attempts when both widths are free but fixed for the run, there is no steering, and the verifier's refusals are counted on a modelled rate of hints. For such a run, the yardstick at the reference widths forces $`\lvert I\rvert \le 8`$ on equal pieces and 10 on any split.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup> Corollary 4 says nothing about a block or a run unless its calls, taken together, leave one of its sets apart.
- The variance split is fixed in advance. Theorem 1 extends to a split chosen by a public coin, because the proof fixes the data and step 6 there holds for every split. If messages choose the split, the sorting of Corollary 2 limits the gain to a factor $`D`$, the number of choices of challenge, split and pieces that a passing transcript can name.<sup>proof; [Lean](../../lean/LowerBounds/Reject/Talk/Block/Choice/Main.lean) when every signer has a positive share, pieces are drawn in advance, and for each attempt a measurable map preserving the distribution of a signer's coins draws them from its piece and a fresh draw</sup>
- The class excludes messages that read $`\mathbf{w}`$ or $`\mathbf{t}`$ beyond the challenge, together with [steering that reads them](reject.md#9-where-designs-stand).
- Hash-based commitments and proofs are treated as ideal boxes. With a random oracle, Theorem 1 picks up a term of order $`l/\sqrt{Q_h}`$, where a party makes $`l`$ queries and the error is measured against $`Q_h`$ queries by an observer. Theorem 1's three counts stay the same at $`l = 2^{20}`$ and $`Q_h = 2^{128}`$.<sup>[proof](reject-oracle.md#1-the-model-and-the-theorem); [computed](../../code/calc/bounds/reject-oracle.py)</sup> Queries are classical, never read another party's opening, and read $`\mathbf{t}`$ only as a prefix. The challenge is still an ideal draw, and calls lie outside the theorem. [Haitner, Omri and Zarosim, 2012](https://eprint.iacr.org/2012/573) (Theorem 1 of the TCC version) eliminate the oracle for two parties without private input, up to an error that scales as the inverse square root of the number of additional queries. That paper leaves randomized functionalities with inputs open (section 1.3). [Mahmoody, Maji and Prabhakaran, 2012](https://arxiv.org/abs/1205.3554) (section 1.3, footnote 6) make no conjecture that the oracle can be removed from all protocols with private inputs on both sides. [Our proof](reject-oracle.md#5-limits-and-credit) samples the states from fixed independent distributions, mirroring the case without private input.
- It is not known whether Corollary 2 is tight. On a flat spectrum at $`T = 17`$, [a private choice](../../ideas/test-split/stretching-local-rejection.md#private-choice-among-several-challenges) lets one signer gain at most a factor 1.96 on the local cut. In honest play two signers can take turns to choose. The first picks one of eight pairs $`\pm c`$ with probability proportional to the larger of its two ratios, the second picks the sign, and the first then applies the cut. With 16 challenges on orthogonal shifts this gains a factor 2.4.<sup>[computed](../../code/calc/variants/reject_talk.py)</sup>

## What Lean checks

In Lean, Theorem 1 and Corollaries 2 to 4 are proved for a single attempt on fresh states, with countably many calls in a public order of turns ([messages](../../lean/LowerBounds/Reject/Talk/Statement.lean), [calls](../../lean/LowerBounds/Reject/Talk/Calls/Statement.lean)). At the reference widths the formalization proves the counts of Theorem 1, the counts 31,500, 340, 2,000, 155, 1,100 and 52, the sizes 7 and 9, and [the 13 and 8 edges](../../lean/LowerBounds/Reject/Talk/Calls/Edges/Statement.lean). For the case without calls it further covers [a last check on the responses](../../lean/LowerBounds/Reject/Talk/Check/Statement.lean), [the bound <i>JB</i>](../../lean/LowerBounds/Reject/Talk/Block/Statement.lean), [runs that stop at their first pass](../../lean/LowerBounds/Reject/Talk/Block/Run/Main.lean) and [a split that a public coin picks](../../lean/LowerBounds/Reject/Talk/Split/Statement.lean). [Corollary 5](../../lean/LowerBounds/Reject/Talk/Calls/Held/Main.lean) is proved there for finitely many calls, together with the counts 66, 137, 1,500 and 60,000 for sets of size 9, 10, 13 and 17.

Three parts are argued in writing but not in Lean: the passage from a real protocol to (P4) to (P6), given in [the model](#the-model); blocks and runs with calls, within the limits stated above; and kept pieces, which are supported by sketches here, in [the file on public moves](reject-kept.md) and in [the file on kept pieces](../kept-pieces.md). In addition, Lean does not cover Corollary 5's counts of edges or its shares of a pair modulo $`q`$.

## What stays open

- Does a random oracle add anything in honest play if queries may read openings, or read $`\mathbf{t}`$ past a prefix?
- Does any protocol gain the factor between 26,000 and 60,000 attempts for a run that stops at its first pass?
- Whether 13 edges, or 10 at the best widths, suffice for calls that merely assist the test.
- A bound for transcript-chosen calls that hold key parts or pieces.
- A bound on pieces and bytes under forms of reuse other than unread keeps and exact public moves.
- How large a gain many signers can obtain by taking turns to choose the challenge.
- Counts for other piece shapes, for nonces of degree 2 or higher, and for mutually dependent key parts, going beyond those in [the file on any law](any-law.md).

## Neighbours

The conditional independence of the inputs given a transcript is the rectangle property from communication complexity ([Bar-Yossef et al., 2004](https://doi.org/10.1016/j.jcss.2003.11.006), Lemma 6.7, for randomized protocols). Item 1's product is Lemma 2.10 of Beimel, Nissim and Omri, cited below. Theorem 1 on joint nonces applies the property to variances.

The most closely related results come from differential privacy. Starting from the rank-one form of a transcript, [Kairouz, Oh and Viswanath, 2014](https://arxiv.org/abs/1407.1546) (Theorem 3.1) show that, for one bit per party and pure privacy against all other parties, interaction does no better than local randomized response. Once each party holds more than one bit, interaction can help (their section 4). [Joseph et al., 2019](https://arxiv.org/abs/1904.03564) prove that many rounds can outperform a single turn per party (Theorems 4.1 and 4.2). They also prove that for a simple hypothesis test the advantage is no more than a constant factor (Theorems 5.1 and 5.3).

For the problem of summing bits, [Beimel, Nissim and Omri, 2008](https://arxiv.org/abs/1103.2626) (Lemma 5.1 and Theorem 5.2 of the full version) reduce protocols that exchange few messages along a fixed pattern to the interactive local model. In that model their bound degrades as the number of rounds grows. [Chan, Shi and Song, 2012](https://eprint.iacr.org/2012/373) (Theorem 1 and Lemma 2 of the ESA version) eliminate this dependence on rounds through conditional independence given a transcript, for a fixed graph of channels and approximate privacy.

With the same independence, [McGregor et al., 2010](https://eccc.weizmann.ac.il/report/2011/106/) (Lemma 3.3 and Theorem 3.9 of the full version) bound the accuracy with which two parties can estimate an inner product. According to [Haitner et al., 2022](https://arxiv.org/abs/2108.07664), a computationally private protocol that does better than this bound implies key agreement. [Goyal et al., 2015](https://eprint.iacr.org/2015/1090) report that one achieving optimal accuracy for a Boolean function with an XOR on adjacent inputs implies oblivious transfer.

The graph of calls is the one used by [Harnik, Ishai and Kushilevitz, 2007](../../references.md#hik07) (section 3), who count the pairs that require a channel for oblivious transfer. They replace a call with a message whenever one of its parties lies in each coalition (Lemma 1), a step the proof of Corollary 3 also takes. They count edges using Turán's theorem (Theorem 5). Their bounds are also stated for channels chosen during execution. [Kumaresan, Raghuraman and Sealfon, 2016](https://eprint.iacr.org/2016/584) report which graphs suffice.

Kept pieces and lone redraws both have precedents in the literature, under other verifiers. For a single prover under a tree of commitments, [Alkeilani Alkadri, El Bansarkhani and Buchmann, 2020](../../references.md#aeb20) (section 3.2) retain for the next run the masks that no test has used. [Boudgoust and Takahashi, 2023](../../references.md#bt23-seq) (section 3.1) give a sequential aggregate signature in which each signer redraws without the other signers, over a fixed earlier sum and under a challenge specific to it.
