# Appendix H. Decisional second-preimage resistance

This appendix proves the conjecture of 2019 on which Kudinov's analysis of SHRINCS relies ([Chapter 12](../12-security.md#the-conjecture-in-kudinovs-analysis)). Take a random function with $N$ outputs and at least as many inputs, and an attacker who names an input as colliding with no other. It is hardly more often right than wrong until it has made about $\sqrt{N}$ quantum queries, however many inputs it has to choose from, each under its own tweak.

[Bernstein and Hülsing](https://eprint.iacr.org/2019/492) introduced the property to give hash-based signatures tight reductions. Their bound loses a factor equal to the number of inputs. [Do, Nguyen, Trieu and Vu](https://eprint.iacr.org/2026/632) avoid the property in a proof of SLH-DSA, and lose a factor that grows with the number of signatures. The bound below has neither loss. It implies the one that [Kudinov's analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972) uses, and on which its Section 7 reports work in progress. [Lean proofs](../lean/README.md) also exist for the theorem and two of [its consequences](#what-follows-for-shrincs), the row of Kudinov's table and the bounds for DM-DSPR.

## The game

The game is Kudinov's SM-DSPR with a collection oracle (Definitions 4.10 and 4.12), which we restate. The collection oracle follows [Hülsing and Kudinov](https://eprint.iacr.org/2022/346). Let $H(P, T, m)$ be a random function of a seed, a tweak and a message, with $N \ge 32$ outputs. A uniform seed $P$ is drawn and hidden, and the attacker runs in two stages:

1. It makes any number of classical *requests* for hashes under $P$. Some are *targets* $(T_j, m_j)$, all of one length, and a target's tweak appears in no other request.
2. It learns $P$, and may end by claiming that one target is lone.

A target is *lone* if no other message of its length has the same hash under $P$ and $T_j$. There are at least $N$ seeds, and at least $N$ messages of the targets' length. The attacker can also *query* $H$ itself in both stages, at most $q$ times in all.

Let $R$ and $W$ be the probabilities of a right and a wrong claim. The advantage is $\max(0, R - W)$. (In Kudinov's definition, the attacker always names a target and a bit $b$, and is scored against always answering $b = 1$, for "not lone". Outputs with $b = 1$ cancel, and a claim is an output with $b = 0$.)

**Theorem.** For quantum queries, $R - W \le 32q^2/N$. For classical queries, $R - W \le (q+1)/N$, and $R \le W$ if $q + 1 \le 0.3N$.

## The classical proof

At least $N - q - 1$ hashes under the claimed target's tweak are unseen, and the claim is right only if they all miss. With $x = (q+1)/N \le 1$, that has probability at most $e^{x-1}$, whatever the attacker saw. A claim thus gains at most $2e^{x-1} - 1$, which is at most $x$, and is negative for $x \le 0.3$. ∎

## The quantum proof

A fixed target is lone with probability $\pi \le (1 - 1/N)^{N-1} \le 3/8$, so its odds are $r = \pi/(1 - \pi) \le 3/5$. Without queries, $R = rW$, and claiming is a losing bet. We show that with them, $\sqrt{R}$ barely exceeds $\sqrt{rW}$.

We defer all measurements, count the stage as part of each query's input, and treat requests as part of the algorithm.

We twice use the *hybrid bound*, Lemma 8 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904): changing an oracle on a set moves the final state by a squared distance of at most $4qw$. Here $w$ is the total probability that queries put on that set, in whichever of the two runs we choose.

### Step 1: hide the seed

First we show that queries are of little use before $P$ is known. Consider a modified game, whose first-stage queries go to a copy of $H$ with its values under $P$ drawn afresh. Requests and the second stage still use $H$. Let $R'$ and $W'$ be this game's probabilities, and $q_1$ and $q_2$ the expected numbers of queries in its two stages.

Its first stage is independent of $P$, so those queries put an expected probability of at most $q_1/N$ on $P$. Right and wrong claims are orthogonal outcomes, so the hybrid bound gives

$$(\sqrt{R} - \sqrt{R'})^2 + (\sqrt{W} - \sqrt{W'})^2 \le 4qq_1/N. \qquad (1)$$

### Step 2: plant second preimages

In the modified game, fix $P$, the copy and the first-stage transcript: its requests, their answers and its stopping point. The unrequested values of $H$ under $P$ are still uniform and independent. For each target $j$, define:

- $a_j(H)^2$, the probability of claiming it;
- $w_j(H)$, the probability that second-stage queries put on $(P, T_j)$, in total;
- $L_j$, which is 1 if it is lone in $H$, and 0 otherwise.

Now we make target $j$ collide. Draw a set of other messages of the same length as $m_j$, taking each with probability $1/N$, conditioned on taking at least one. Each is then taken with probability $(1 + r)/N$, independently of $H$. Form $H_j$ by giving them the hash of $m_j$ under $(P, T_j)$.

Given $L_j = 1$, this $H_j$ is distributed as $H$ is given $L_j = 0$. So claims under $H_j$ count wrong claims, scaled by the odds $r$. Averaging also over what we fixed,

$$\mathbb{E} \sum_j L_j a_j(H)^2 = R', \qquad \mathbb{E} \sum_j L_j a_j(H_j)^2 = rW'.$$

By the triangle inequality and the hybrid bound,

$$(\sqrt{R'} - \sqrt{rW'})^2 \le \mathbb{E} \sum_j L_j (a_j(H) - a_j(H_j))^2 \le \frac{4(1 + r)q}{N} \mathbb{E} \sum_j w_j(H). \qquad (2)$$

Every $w_j$ refers to the same run, and the tweaks are distinct, so the last expectation is at most $q_2$. This is why the number of targets drops out.

### Step 3: combine

By (1), (2), Cauchy–Schwarz and $q_1 + q_2 \le q$,

$$\sqrt{R} - \sqrt{rW} \le \sqrt{4(1 + r)q/N} (\sqrt{q_1} + \sqrt{q_2}) \le \sqrt{8(1 + r)q^2/N}.$$

Call the right side $D$. By Cauchy–Schwarz again, $R \le (\sqrt{rW} + D)^2 \le W + D^2/(1 - r)$. Since $(1 + r)/(1 - r) \le 4$, the theorem follows. ∎

With $N$ messages, Grover's algorithm reaches an advantage of 0.29 in $1.2\sqrt{N}$ queries, so this threshold is tight up to a constant. [`dspr.py`](../scripts/bounds/dspr.py) evaluates this attack, and checks the inequality of each step on small cases.

## What follows for SHRINCS

The theorem implies the conjectured row of Kudinov's Table 6, the row with $(2q+1)/N$ and $32(q+1)^2/N$. For messages at least as long as the hash, it also implies Conjecture 16 of [the SPHINCS+ paper](https://eprint.iacr.org/2019/1086). It extends to the masked Construction 6 in that paper, because for any masks a random function with masked messages is again a random function.

The paper's Table 2 conjectures upper bounds of the same form for DM-DSPR, in which the attacker chooses distinct function keys and then gets a random message for each. These hold too, for the same message lengths. Draw a message for every key in advance and reveal them all. Every key is then a target and the run has one stage, so Step 2 alone gives $(\sqrt{R} - \sqrt{rW})^2 \le 4(1 + r)q^2/N$, and $R - W \le 16q^2/N$. The classical proof applies unchanged.

[Hülsing and Kudinov](https://eprint.iacr.org/2022/346) bound multi-target preimage resistance (SM-PRE) by three times target-collision resistance (SM-TCR) plus SM-DSPR, following the SPHINCS+ paper and Bernstein and Hülsing, so the tight bound in their Table 1, which rested on the conjecture, follows. Kudinov's Table 6 reaches that bound by another route.

For one SHRINCS key, with $2^{40}$ stateless and up to $2^{20}$ stateful signatures, Kudinov's bound gives 121 bits of classical security and 58 of quantum security: it reaches 1 just above $2^{121}$ and $2^{58}$ queries (Table 5). With Bernstein and Hülsing's quantum bound multiplied by the number of targets, $2^{61}$, the second figure would be 30. The first has nothing to lose, because a classical attacker has no advantage below $0.3N \approx 2^{126}$ queries, for one target as for many.

These figures rest on two more conjectures, both about SHA-256, and Kudinov proves a form of each for ideal hash functions. One, Conjecture 3.1, says that the stateful signer, which tries counters until a digest has the right digit sum, always finds one. Lemma 3.2 puts the probability that an ideal hash function breaks it below $2^{-994}$. The other, Conjecture 4.1, says that requests under other tweaks do not help an attacker, and its proved form, Kudinov's Lemma 4.1, has a small loss.

Our theorem already allows such requests. Adding that loss to each of the 47 other terms of Kudinov's bound that involve them leaves 120 and 56 bits ([`dspr.py`](../scripts/bounds/dspr.py)).

Kudinov's bound, like our theorem, assumes a uniform public seed. With random oracles it also holds for a fixed seed like those of Appendix G, since a reduction exchanges the fixed seed and the one in the public key in each of the forger's queries.

The analysis describes SHRINCS in its own terms. We [implemented that description](../scripts/bounds/kudinov_scheme.py), and in our tests it matches [our signer](../scripts/shrincs/shrincs.py) and the reference signer byte for byte after one correction. The counter hash `H_grind` has four zero bytes of padding in the analysis, and should have the specification's eight.

The proof is unaffected. The padding enters only Lemma 4.3, which checks that the uses of SHA-256 have separate inputs. With eight bytes, this hash's input has 116, a length that no other input of fixed length shares. Inputs that contain a message vary in length and can also have 116 bytes. But bytes 16 to 31 are zero in this input, whatever the padding, and are the public seed or a constant of HMAC in those, so they differ unless the public seed is zero.

---

[Contents](../README.md#contents)
