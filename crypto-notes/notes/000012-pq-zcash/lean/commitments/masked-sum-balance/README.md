# Lean for masked-sum balance

These files prove the results on balance of [Checking balance with hashes and masked sums](../../../notes/commitments/masked-sum-balance.md) against classical attackers, and the information-theoretic step of its results on hiding. Names are in the namespace `MaskedSum` unless another is written.

A probability is a fraction of a finite set (`pr`), and an attacker is a decision tree of oracle queries (`Alg`), both in [Chance.lean](Chance.lean). A random oracle is a uniform function on a finite set of inputs, and an attacker's coins are uniform on a finite set. Queries are counted, and time is not. In the bounds on balance, the count includes a query at each input of a random oracle that the attacker's output uses. The budget `AtMost q` holds exactly when no sequence of answers leads to more than $q$ queries (`Alg.atMost_iff`).

## Codes

[Codes.lean](Codes.lean) defines a code, its soundness and the six codes of the page's table. `Code.Fits` says that every sum of at most $N$ terms of size at most $`v_{max}`$ lies in $B$.

| Statement | Theorems |
|-|-|
| Lemma 1, row by row | `ring_sound`, `vector_sound`, `vector₂_sound`, `recip_sound`, `recip₂_sound`, `power_sound` |
| When the range checks put the imbalance in $B$ | `ring_fits`, `vector_fits`, `vector₂_fits`, `recip_fits`, `recip₂_fits`, `power_fits` |
| A biased reading of the challenge multiplies the error by the bias, which is at most $1+\pi/n$ for a number below $n$ reduced modulo $\pi$ | `read_sound`, `reduce_bias` |
| The exact relation, as a code with no mask and error zero | `exact_phi`, `exact_sound`, `exact_fits` |

[Parameters.lean](Parameters.lean) proves the twelve rows of the tables for P1 and P2: `ring_P1`, `vector_P1`, `vector₂_P1`, `onePrime_P1`, `recip_P1` (with one mask), `power_P1`, and the same names with P2 in place of P1. For the ring code the error is at most $2^{-129}$ and $2^{-257}$. For the other codes it is at most $1+2^{-56}$ times the power of two in the row, for instance $(1+2^{-56})2^{-128}$ for the vector code at P1. The codes for one asset fit 4,097 terms of 51 bits, and the reciprocal and power codes fit $2^{13}$ and $2^{15}$ terms of 63 bits. [Primes.lean](Primes.lean) proves by Pocklington's criterion that the seven moduli are prime (`prime64`, `prime66`, `prime68`, `prime130`, `prime256`, `prime258`, `prime384`), and `binary_field` gives the fields of the power code.

## Balance

| Statement | File | Theorems |
|-|-|-|
| Lemma 2, at any tags, and for trees that are cut off | [Openings.lean](Openings.lean) | `unique_openings`, `unique_walks` |
| Lemma 3 | [Openings.lean](Openings.lean) | `one_query` |
| Theorem 1(a) | [Balance.lean](Balance.lean) | `Scheme.balance_puzzle` |
| The step behind (a) and the corollary on stripping, for any $\gamma$ | [Balance.lean](Balance.lean) | `Scheme.solution_of_unbalanced` |
| Theorem 1(b) | [Openings.lean](Openings.lean), [Balance.lean](Balance.lean) | `puzzle_ideal`, `Scheme.balance_ideal` |
| Theorem 1(d) | [Rewinding.lean](Rewinding.lean) | `puzzle_rewinding` |
| (a) and (d) joined | [Balance.lean](Balance.lean) | `Scheme.balance` |
| Completeness of rule 5: balanced values and masks that cancel give the $z_m$ that validators set | [Balance.lean](Balance.lean) | `Scheme.last_value` |
| The step behind the balance bound of Proposition 6, from witnesses to balance or a collision: listed, one-digest, tree and star forms | [CommittedPads.lean](CommittedPads.lean) | `listed_balance`, `oneDigest_balance`, `tree_balance`, `star_balance` |

A `Scheme` fixes how inputs of $H$ parse, a family of enabled codes with their $N$ and $`v_{max}`$, how a body is read, and the two functions of the binding condition, which read the mask and the terms from an opening and call no hash. Their types stand for the checks that the mask belongs to the code and the assets to $A$. The body is a chain of one or more blocks. The ledger relation and the verifier of proofs are arbitrary predicates, and the extractor is any source of witnesses. Its error is a term of the bound, the probability that validators accept while some witness is invalid. The puzzle solver (`Scheme.solver`) and the collision finder (`Finds`) are defined, and the bounds speak of their success. The finder succeeds when two different inputs in the openings from its two runs have the same digest (`Finds.collision`).

With one part, the statement of the exact code has $z=p$ and its relation checks $v=p$, which is rule 6. The model accepts that code with more parts too, where all values but the last are public.

The theorems on committed pads take the witnesses as given, and in the listed, one-digest and tree forms they assume the checks on range and count, with $`N v_{max}<2^{64}`$. They conclude that the values balance over the integers, or that the witnesses hold a collision. They allow a coordinate modulo $2^{64}$ for each asset of a public list. In the tree form, each pair has any fixed path from the root. Honest parties whose values balance pass the checks and the relation that the three forms with pads share, with the masked values of the hiding game (`MaskedSum.pads_complete`), and 4,097 terms of 51 bits do not wrap modulo $2^{64}$ (`pads_fit`).

`Sample.scheme`, defined in [Parameters.lean](Parameters.lean), is an instance at P1: it uses 256-bit digests, $f=3$, three layers of hashing and the ring code. Whenever $H$ makes the two descriptors differ, the honest transaction of Alice and Bob passes for each challenge (`Sample.honest`), and an unbalanced one passes if the challenge is known beforehand (`Sample.known_challenge`). An attacker that guesses the challenge issues one query and wins the game whenever its guess is correct (`Sample.guess_wins`). Under an $H$ that reads only the salt of a descriptor, one query wins for every $G$ with valid witnesses, so the bound needs its term for collisions (`Sample.late_mask`). A body of two blocks and four parts passes the checks (`Sample.two_blocks`), and `Sample.walk` is a branch from $y$ to a note. For this scheme the joined bound holds with $\varepsilon=2^{-129}$ (`Sample.balance_P1`), and Theorem 1(b) specializes to $q/2^{129}+4q^2/2^{256}$ (`Sample.ideal_P1`). The guessing attacker meets the hypotheses of (b) with eight queries (`Sample.guesser_wins`). A block or a descriptor of this scheme is one input of $H$, though it is longer than the input of one compression call.

[Instances.lean](Instances.lean) fixes a toy $H$ under which the honest and the unbalanced transaction pass (`Sample.honest_met`, `Sample.unbalanced_met`). When the proofs are the witnesses, the guessing attacker meets the hypotheses of the joined bound and wins with a probability above zero and at most $2^{-129}$ (`Sample.balance_met`). Three parts with committed pads meet the hypotheses of the listed, one-digest and tree forms for every $H$ (`pads_met`).

Theorem 1(c), the merge proof, lists of transactions and the ledger conditions are not modeled.

## Hiding

[Masks.lean](Masks.lean) proves Lemma 4. An adaptive attacker that asks each party at most once (`Once`, `once_iff`) has the same distribution of outputs under zero-sum masks as under the page's sampler, jointly for any number of sessions over one group. The three cases are `masks_one`, `masks_two` and `masks_vector`.

[Hiding.lean](Hiding.lean) starts from the pads of Round 1, taken as uniform. They give uniform masks, with sum zero in a session whose pairs are all matched and unconstrained in a session with a split pair (`pads_uniform`). The parties of the model are the honest ones. The attacker asks each party at most once, and chooses its value, the digest that it is shown and the pads that it shares with the coalition. The function `simulator` answers without the values, from the total that `leak` gives at the last answer of a session if the views agree.

| Case | Theorem |
|-|-|
| Any code with one mask, and the lock | `hiding_lock` |
| Any code with two masks over a field that contains the challenges | `hiding_two` |
| The vector code with two masks | `hiding_vector` |
| Committed pads | `hiding_pads` |

The *lock* is the page's encryption of each answer, under [a key made of shares](../../../notes/commitments/masked-sum-balance.md#choosing-the-masks) that the other parties derive from the digests that they saw. Here it is ideal: the last honest answer of a session of matched pairs is withheld unless all the digests are equal. The reason for this is `lock_shift`. If two honest parties saw different digests, then a change to their random function at one point shifts the key of one of them by any amount, and changes no share and no other key. If all the digests are equal, the shares sent for a party combine to its key (`lock_opens`).

For two honest parties whose challenges Carol names directly, `carol_ideal` in [Attacks.lean](Attacks.lean) writes out the simulator's answers. It follows that two pairs of values with the same total give her the same view, and that any two pairs do if the challenges differ or the pair of parties is split. This is `carol_hidden` for the lock and `carol_hidden₂` for two masks over a field.

The sessions, their honest parties and the marks on pairs are fixed in advance, and all sessions use one code. Refusals in Round 2 and proving again, which repeats the masked value, are outside the model. Descriptors, proofs, encryption, key setup, the PRF, the single wallet and Theorem 3 are not modeled, so Games 1 to 4 of Theorem 2 are on paper.

[PairwisePads.lean](PairwisePads.lean) treats pads on the edges of any graph, as in Lemma 8 of [the page on joint payments](../../../notes/wallets/session-memory-joint-payments.md). They reach exactly the masks that sum to zero on each connected component (`Mask.range_iff`), and reach them uniformly (`Mask.mask_uniform`, `Mask.mask_hiding`). On a connected graph, an adaptive attacker that asks each vertex at most once sees what the sampler of Lemma 4 gives (`Mask.graph_masks`).

## What fails without the rules

[Attacks.lean](Attacks.lean) has the algebra of items 1, 3 and 5 of Proposition 5 (`reuse_one`, `reuse_two`, `length_bound`) and the unbound output (`unbound_output`). Item 2 is played in the game of Hiding.lean. Without the lock, and under two different challenges in the vector code, Carol's sum separates two pairs of values with the same total (`carol_sum`, `carol_wins`), and with it the second answer is withheld (`carol_locked`). Under a single digest the lock withholds nothing (`carol_opened`). A party that answers twice in that game shows a function of its value alone (`asked_twice`). Without range checks, the imbalance $2^k$ passes every challenge of the ring code (`ring_wraps`). Modulo 4, two masks do not make the last answer uniform (`two_masks_need_field`).
