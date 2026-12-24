# A random oracle does not lower the price of talk

What follows extends [the bound on talk](reject-talk.md#the-theorem) to protocols whose parties also query a random oracle, when the queries are classical. The argument starts from that file and keeps its notation, and a reference to "item $`n`$ there" is to an item of the proof in that file. The symbols $`\beta`$, $`\gamma`$, $`\eta`$, $`\mu`$ and $`\ell`$ do not mean here what they mean in FIPS 204, and $`R_j`$ does not mean what it means in that file. The counts come from [a script](../../code/calc/bounds/reject-oracle.py).

An *attempt* pairs one nonce with one challenge. The bound on talk says that if signers with independent states decide purely through messages, in a [plain test](reject-talk.md#the-model), a key-free proof needs many attempts to obtain one that passes. Real protocols use hashing as well, for commitments and for proofs. The bound survives this, which is the content of Theorem 1.

In one attempt, each of the $`T + 1`$ parties may make up to $`\ell`$ queries to a random oracle $`\mathsf{H}`$, and the proof must hold against every observer making at most $`Q_h`$ queries. The queries are classical and the signers draw their states independently. In this setting the bound on talk, loosened by an additive term $`\Delta`$ of order $`\ell/\sqrt{Q_h}`$, holds for $`p`$, the probability that an attempt passes. With $`\ell = 2^{20}`$ and $`Q_h = 2^{128}`$, the counts 66, 1,500 and 60,000 that the bound on talk gives at error $`2^{-64}`$ and the reference widths are still valid.

When no oracle is involved, the parties' states are conditionally independent given the messages: the distribution of a run factors party by party, and the proof of the bound on talk exploits that product. A common oracle destroys the factorisation. Two parties with a query point in common share information that no message carries.

The proof gets the product back by adding an observer. The observer sees the messages and queries the oracle at the points that some party has likely queried. With those answers public, everything still hidden is, with high probability, private to one party, and the product form is back.

In the proof of the bound on talk, each signer's state is reweighed by a factor of roughly $`2^{50}`$. A point that is unlikely under the true state may then be likely under the reweighed one. To catch such points, the observer also queries those that are likely under the reweighed state. It handles the signers one at a time, so that the factor never multiplies the probability of a shared point.

## 1. The model and the theorem

Conditions 1, 2, 3 and 7 of [the model for free inputs](reject-gauss.md#the-model) and (P5) stay. The challenge lies in the data, as there. The coordinator is party 0, with no state, so $`T + 1`$ parties query.

- **(O4) Plain test with an oracle.** $`\mathsf{H}`$ is a uniform function from a countable set to a finite set $`\mathcal{Y}`$, independent of the data, the states and the coins. (P4) holds, and a sender may also query $`\mathsf{H}`$, adaptively, at points that read what its message may read. A party makes at most $`\ell`$ queries in the attempt, on any messages and answers. Queries that only serve checks which pass in honest play, such as the check of an opening, are left out.
- **(O6) Key-free proof.** An *observer* is a deterministic strategy, with no bound on its work, that reads the data and $`\pi`$ and makes at most $`Q_h`$ queries. Its record $`\mathcal{E}`$ lists them with their answers. For each observer, (P6) holds with $`(\pi, \mathcal{E})`$ in place of $`\pi`$, where $`F_\mathbf{u}`$ averages over $`\mathsf{H}`$.

The model favours the proof. After the attempt, a coalition can run the observer. It also sees the answers to the queries it makes itself, and dropping those answers can never raise the error. The simulation may be an arbitrary density, including one that programs $`\mathsf{H}`$. Terms like $`Q_h2^{-256}`$, for a guessed salt, are absorbed into $`\varepsilon p`$.

This puts commitments and proofs built from hashes within the model, if the proof is statistical except for the bound on queries. Look at a commitment under a hidden salt of $`s`$ bits, in a domain reserved for it, where only checks reopen it. For every input it reads, it is a fresh coin of its sender except with probability $`((T+1)\ell)^22^{-s}`$, so it counts as an ideal box.

Care is needed with the public key. All points of a domain may begin with a prefix that reads $`\mathbf{t}`$ or $`\mathbf{A}`$, for instance the digest of the key or of the message. Hashing under this prefix again gives a function that is uniform and independent of the states. A coalition knows the prefix, so $`\mathsf{H}`$ is taken to be that function. Outside a prefix, no query may read $`\mathbf{t}`$. Suppose such queries were allowed and the observer were unable to make them. The hash at $`\mathbf{t}`$ would then act as a pad common to all signers, and [the open joint cut](reject-talk.md#why-each-condition) under that pad would satisfy (O6).

For $`\eta \gt 0`$ with $`2T\ell\eta \lt 1`$ and $`Q' = \lfloor Q_h/(T+1)\rfloor \ge 1`$ put

```math
\eta' = \frac{\eta}{1 - 2T\ell\eta}, \qquad \gamma = \binom{T+1}{2}\ell\eta', \qquad \beta = \frac{2\gamma}{1 - \gamma}, \qquad \Delta = \beta + \frac{(T+1)\ell}{\eta Q'} + \frac{T}{(1 - x)(1 - \gamma)}\Big(2\beta + \frac{\ell}{\eta Q'}\Big).
```

**Theorem 1.** Let conditions 1, 2, 3, 7, (O4), (P5) and (O6) hold. Take $`x`$ and $`\kappa`$ as in the theorem on talk, with $`\gamma \lt 1`$. Then<sup>proof</sup>

```math
\Big(1 - \frac{Tx}{1 - \gamma}\Big)p \le \frac{1}{1 - \gamma}\Big(\frac{e^{-\kappa}}{(1 - x)(1 - \gamma)}\Big)^T + \Delta .
```

At the best $`\eta`$, $`\Delta`$ is about $`2(2T+1)(T+1)\sqrt{T}\,\ell/\sqrt{Q_h}`$, under $`5{,}400\,\ell/\sqrt{Q_h}`$ at $`T = 17`$ and $`K = 8`$. At the error $`2^{-64}`$ and the reference widths, the counts 66, 1,500 and 60,000 stand for $`\ell = 2^{20}`$ and $`Q_h = 2^{128}`$, and the last also for $`\ell = 2^{10}`$ and $`Q_h = 2^{95}`$. At $`\ell = 2^{30}`$ and $`Q_h = 2^{128}`$ it is 58,000.<sup>[computed](../../code/calc/bounds/reject-oracle.py)</sup>

## 2. Histories and products

Fix the data. An observer's queries change nothing for the parties, so we let it act after each message. A *history* $`h`$ lists the messages so far and the record $`\mathcal{E}_h`$, in order. A *view* of party $`i`$ holds its state, its coins and its queries with their answers, and $`\mathcal{Q}_i`$ is the set of its points outside $`\mathcal{E}_h`$. Take any distribution of the states under which they are independent. Let $`i`$ replay its turns in $`h`$, with answers from $`\mathcal{E}_h`$ at points of the record and fresh uniform answers at other new points. Let $`\mu_i^h(A)`$ be the chance that it sends its messages of $`h`$ with a view in $`A`$. Put $`\Pi(h; \cdot) = \lvert\mathcal{Y}\rvert^{-\lvert\mathcal{E}_h\rvert}\bigotimes_i\mu_i^h`$, and let $`R(h; \cdot)`$ be the real chance to reach $`h`$ with views in a given set. Write $`\Pi(h)`$, $`R(h)`$ and $`\mu_i^h`$ for total masses. Let $`\mathcal{G}`$ be the event that the $`\mathcal{Q}_i`$ are pairwise disjoint. A factor $`\mu_i^h`$ is *light* if $`\mu_i^h(\xi \in \mathcal{Q}_i) \le \eta'\mu_i^h`$ for each point $`\xi`$.

**Lemma 2.** $`R(h; A \cap \mathcal{G}) = \Pi(h; A \cap \mathcal{G})`$ for each $`A`$.

*Proof.* States, coins and listed answers fix the run. On $`\mathcal{G}`$ the listed points are those of $`\mathcal{E}_h`$ and of disjoint sets $`\mathcal{Q}_i`$, so $`\mathsf{H}`$ takes the listed values with chance $`\lvert\mathcal{Y}\rvert^{-\lvert\mathcal{E}_h\rvert}\prod_i\lvert\mathcal{Y}\rvert^{-\lvert\mathcal{Q}_i\rvert}`$. $`\square`$

**Lemma 3.** (a) Let all factors but perhaps that of $`j`$ be light. Then under $`\Pi(h; \cdot)`$ the chance of $`\mathcal{G}`$ given any view of $`j`$ is at least $`1 - \gamma`$. So $`(1 - \gamma)\Pi(h; A) \le R(h; A)`$ for each event $`A`$ on the view of $`j`$. (b) Let $`\Pi(h; \mathcal{G}) \gt 0`$, and let each $`\xi`$ lie in each $`\mathcal{Q}_i`$ with chance at most $`\eta`$ under $`\Pi(h; \cdot)`$ given $`\mathcal{G}`$. Then all factors are light.

*Proof.* (a) In each pair of parties one has a light factor and is not $`j`$. Fix the view of the other. Each of its at most $`\ell`$ points lies in the set of the first with chance at most $`\eta'`$. Sum over the pairs, and use Lemma 2.

(b) Fix $`i`$ and put $`\gamma_0 = T\ell\eta`$. Draw a view $`a`$ from $`\mu_i^h`$ and, apart from it, a tuple $`a'`$ of the others' views given that their sets are disjoint. Call the pair an edge if $`\mathcal{G}`$ holds, let $`e \gt 0`$ be the chance of an edge, and let $`d(a)`$ and $`d(a')`$ be this chance given one end. Fix any $`a`$. By the hypothesis, the edges whose second end meets one of the points of $`a`$ have mass at most $`\gamma_0e`$, and the other edges have mass at most $`d(a)`$. So $`d(a) \ge (1 - \gamma_0)e`$. A tuple has at most $`T\ell`$ points, so $`d(a') \ge (1 - \gamma_0)e`$ in the same way. Hence the edges whose second end meets $`a`$ have mass at least $`(1 - d(a))(1 - \gamma_0)e`$, and $`1 - d(a) \le \gamma_0/(1 - \gamma_0)`$. So $`d \ge 1 - 2\gamma_0`$, and given $`\mathcal{G}`$ an event on $`a`$ has at least $`1 - 2\gamma_0`$ times its chance under $`\mu_i^h`$. $`\square`$

## 3. The observer

Let $`P'_j`$ be the measure $`\mathcal{M}_j`$ of item 4 there, scaled to mass 1. It has a density against the distribution $`P_j`$ of the state, and $`\mathcal{M}_j(1) \le \min(1, U_j)`$, since $`W`$ has mean 1 and lives on $`Y \gt 0`$. A prime marks factors under $`P'_j`$. Write $`R`$ and $`\Pi`$ for the true distributions, $`R_j`$ and $`\Pi_j`$ if $`P'_j`$ replaces $`P_j`$, and $`\Pi'`$ if this is done for all signers. After each message the observer repeats these steps, on a fixed order of points. It has $`T + 1`$ allowances of $`Q'`$ queries, one for step 2 and one for each $`j`$ in step 3. The empty history is ready.

1. If $`\Pi(h; \mathcal{G}) = 0`$, it stops for good, and $`h`$ is *lost*.
2. If some $`\xi`$ lies in some $`\mathcal{Q}_i`$ with chance over $`\eta`$ under $`\Pi(h; \cdot)`$ given $`\mathcal{G}`$, it asks the first such point and returns to step 1. If the allowance is spent, it stops for good, and $`h`$ is *full*.
3. Now all $`\mu_i^h`$ are light, by Lemma 3 (b). If some $`\mu_j'^h`$ is not light, it asks the first point that shows this, for the least such $`j`$, and returns to step 1. If the allowance of $`j`$ is spent, it stops for good, and $`h`$ is *dropped at* $`j`$.
4. Else $`h`$ is *ready*, and the next message follows.

A final history is *clean* if the observer never stopped. It is then ready. A *collision* is a query by a party, in a turn that starts from a ready history at which $`\mathcal{G}`$ holds, at a point of another party's set $`\mathcal{Q}_k`$. With no collision, $`\mathcal{G}`$ holds up to the first stop, since a query of the observer only removes points from the sets.

**Lemma 4.** Under $`R`$ and under each $`R_j`$ a collision has chance at most $`\beta`$.

*Proof.* Take a ready $`h`$ with the turn of $`i`$. On $`\mathcal{G}`$ the real measure lies under the product, by Lemma 2. Up to the first collision each new point of $`i`$ outside the record is one that nobody has asked, so its answer is fresh, as in the replay. The factors of the $`T`$ others are light, and a message $`a`$ of $`i`$ leaves them unchanged. So a collision in this turn has chance at most $`T\eta'`$ times the sum over $`a`$ of the integral of $`N`$ against the product at $`ha`$, where $`N`$ counts the new points of $`i`$ in this turn. By Lemma 3 (a) this integral is at most $`1/(1 - \gamma)`$ times the real one. Along a real run the $`N`$ sum to at most $`(T+1)\ell`$, and $`T(T+1)\ell\eta' = 2\gamma`$. $`\square`$

**Lemma 5.** Under $`R`$ the run has a collision or reaches a lost or full history with chance at most $`\beta + (T+1)\ell/(\eta Q')`$. Under $`R_j`$ it reaches a history dropped at $`j`$ with chance at most $`\beta + \ell/((1 - \gamma)\eta Q')`$.

*Proof.* A lost history has $`R(h; \mathcal{G}) = 0`$, so it follows a collision. Call a query of the observer a hit if its point lies in a party's set. A hit removes the point, so a run has at most $`\ell`$ hits on one party. Sum over the histories $`h`$ at which step 2 asks: $`\eta R(h; \mathcal{G})`$ is at most the real chance of $`h`$ with a hit, so the $`R(h; \mathcal{G})`$ sum to at most $`(T+1)\ell/\eta`$. Where step 3 asks for $`j`$, $`R_j(h; \mathcal{G}) \le \Pi_j(h)`$, and $`\eta'\Pi_j(h)`$ is at most the product's chance of a hit on $`j`$, which Lemma 3 (a) bounds by the real one over $`1 - \gamma`$. With no collision $`\mathcal{G}`$ holds at each of these queries, so Markov's inequality bounds the chance of $`Q'`$ of them. $`\square`$

## 4. Proof of Theorem 1

Let $`\psi_j^h`$ be the real chance of the final passing history $`h`$ given the state of $`j`$. After the average of item 2 there, $`F_\mathbf{u}(h, \mathbf{z}) = \varphi(\mathbf{z} - \mathbf{v})\psi_j^h(\mathbf{u}, \mathbf{z} - \mathbf{v})`$. Items 3 to 5 use only this form, $`\mathcal{M}_j(\psi_j^h) = \mathcal{M}_j(1)R_j(h)`$, and $`(1 + \sqrt{V})^2/x = x/\varepsilon`$. So with the errors $`e_j^h`$ of (O6),

```math
R(h) \le \frac{\mathcal{M}_j(1)R_j(h)}{1 - x} + \frac{x}{\varepsilon}e_j^h \qquad \text{for each } j . \qquad\text{(1)}
```

*Stopped histories.* Sum (1) over the passing histories dropped at $`j`$, and use the second part of Lemma 5. Lost and full histories and collisions together have the chance of its first part.

*Clean histories.* With no collision $`\mathcal{G}`$ holds at the end, so these add at most $`\sum_h\Pi(h)`$. All factors are light. So $`(1 - \gamma)\Pi(h) \le R(h)`$, and $`R_j(h) \le \Pi_j(h) + c_j^h`$, where $`c_j^h`$ is the mass of $`R_j`$ off $`\mathcal{G}`$ and $`\sum_hc_j^h \le \beta`$. Put $`a_j = \mathcal{M}_j(1)\mu_j'^h/((1 - x)(1 - \gamma))`$, and let $`\Pi_{-j}`$ be $`\Pi(h)`$ without the factor of $`j`$. Then (1) reads $`(\mu_j^h - a_j)_+\Pi_{-j} \le (c_j^h/(1 - x) + xe_j^h/\varepsilon)/(1 - \gamma)`$. As in item 5, $`\Pi(h)`$ exceeds $`\Pi'(h)\prod_jU_j/((1 - x)(1 - \gamma))^T`$ by at most the sum of these terms over $`j`$. Lemmas 2 and 3 (a), under the distribution that primes all signers, give $`\sum_h\Pi'(h) \le 1/(1 - \gamma)`$, and $`\prod_jU_j \le e^{-\kappa T}`$ as in item 6.

The classes are disjoint, so each $`e_j^h`$ is used once, and their sum has mean at most $`\varepsilon p`$ over the data. The other terms add up to at most $`\Delta`$. $`\square`$

**Corollary 6 (several challenges and runs).** Let each passing transcript name one of $`J`$ challenges, with its pieces fixed ahead, as in Corollary 2 there and [in blocks](reject-talk.md#talk-across-attempts), and let $`\ell`$ bound a party's queries in all $`J`$ attempts together. The messages may also name pieces that no message or query has read. Then Theorem 1 holds with $`J`$ times its right side $`B'`$. A run that stops at its first pass, with (O6) for the whole run, passes within $`k \le J`$ attempts with chance at most $`kB' + Tx/(1 - \gamma)`$. At $`T = 17`$, for $`2^{14}`$ queries of a party in each attempt and $`Q_h = 2^{132}`$, its mean length is at least 26,000.<sup>proof; [computed](../../code/calc/bounds/reject-oracle.py)</sup>

*Proof.* Let $`O_c`$ be the observer of section 3 with the measures $`\mathcal{M}_j`$ of challenge $`c`$. The observer of (O6) reads all of $`\pi`$, finds the named $`c`$ and runs $`O_c`$. Section 4 for $`O_c`$, summed over the passes that name $`c`$, gives $`B'`$ plus the errors at these histories, and the errors are summed once over $`c`$. A piece that nothing has read may be drawn when it is named. Cut a run after attempt $`J = 2^{16}`$, and let the observer ask nothing if it goes on. Take $`p \le 1`$ in the errors, and sum over $`k`$ as there. $`\square`$

**Corollary 7 (any pieces, and a last check).** Take condition 1, (L3), the check $`a`$, $`\delta`$, $`x`$ and $`\mathcal{I}`$ of [Theorem 2 (1) on any distribution](any-law.md#2-the-envelope-with-an-error), with (O4), (P5), $`\gamma \lt 1`$, and $`p`$ and (O6) read on the attempts that pass both test and check. Let the check, and talk that stands in the data, make no query. Then $`(1 - Tx)p \le (\mathcal{I}(f_1^\delta, \dots, f_T^\delta) + \beta/2)/(1 - x)^T + \Delta + T\beta/2`$.<sup>proof</sup>

*Proof.* Let $`\mathcal{M}_j`$ have the density $`w_j`$ against the distribution of the state. Its mass is $`\int f_j^\delta \le 1`$, and the response has the density $`f_j^\delta`$ under it. Lemma 1 there gives (1) at each history and tuple of responses, with the chance of the check inside. (At data where a mass is 0, (1) bounds $`R`$ by the error alone.) Stopped histories go as before. On clean ones Lemma 2 gives, at each tuple, $`R \ge \Pi`$ less its part off $`\mathcal{G}`$ and $`R_j \le \Pi_j`$ plus the part of $`R_j`$ off $`\mathcal{G}`$. Put these two bounds into (1), and apply the inequality on products at each tuple, as in Theorem 2 (1) there. The part of $`\Pi`$ off $`\mathcal{G}`$ enters once for each $`j`$. By Lemma 3 (a) these parts sum to at most $`\gamma/(1 - \gamma) = \beta/2`$, and so do those of $`\Pi'`$. On $`\mathcal{G}`$, $`\Pi'`$ is the real run from the weighted states. Times the product of the masses, which is at most 1, it passes the check with mass at most $`\mathcal{I}`$. $`\square`$

## 5. Limits and credit

- The queries are classical. No analogous bound for queries in superposition is available to us.
- Unless $`Q_h`$ is much larger than $`\ell^2`$, $`\Delta`$ is not small. For $`T = 17`$, $`\Delta`$ exceeds 1 near $`Q_h = 2^{25}\ell^2`$. For the count 60,000, $`Q_h`$ must be near $`2^{75}\ell^2`$, with an error $`\varepsilon p`$ near $`2^{-80}`$.<sup>[computed](../../code/calc/bounds/reject-oracle.py)</sup> Hidden salts of $`s`$ bits add about $`\ell Q_h2^{-s}`$ to this error. Salts of 256 bits are therefore adequate at $`\ell = 2^{20}`$ and $`Q_h = 2^{128}`$, and 192-bit salts at $`2^{10}`$ and $`2^{95}`$.
- The challenge hash is taken to be an ideal draw. No query reads another party's opening, and none reads $`\mathbf{t}`$ past a prefix. The theorem leaves out:
  - pieces (the short parts that each signer knows) that are formed through talk involving queries;
  - key shares that depend on each other;
  - proofs that use a computational assumption other than the oracle, encryption for instance;
  - calls.

  The other [limits of the bound on talk](reject-talk.md#limits) hold here as well.

The observer and Lemma 3 (b) originate with [Barak and Mahmoody](../../references.md#bm09), whose work starts from that of [Impagliazzo and Rudich](../../references.md#ir89). Their setting has two parties. Here the construction spans $`T + 1`$ parties and, in step 3, the reweighed states. [Haitner, Omri and Zarosim, 2012](https://eprint.iacr.org/2012/573) apply it to get rid of the oracle in two-party protocols with no private input. States drawn from fixed independent distributions fall under that case.
