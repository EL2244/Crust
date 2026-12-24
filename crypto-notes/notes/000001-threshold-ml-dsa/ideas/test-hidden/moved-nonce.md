# Reusing rejected nonces by subtracting the shift

We show here that a shared nonce which fails the rejection test can often be reused. The shift for which the nonce was rejected is subtracted from it, and the result goes on to a new challenge. This move is public and leaves the shares unchanged. In Frazil, this means fewer nonces per signature and more tests. The starting points are [the single-scalar test](one-scalar-test.md) and [Frazil](frazil.md).

In Frazil the group prepares a Gaussian nonce $`y`$ in shared form. The response to a challenge $`c`$ is $`y + c\mathbf{s}`$, with $`\mathbf{s}`$ the key, and it may be released only if a rejection test passes. The product $`c\mathbf{s}`$ is the *shift*. Thanks to the test, a released response follows the distribution of a fresh nonce and so contains no information about the key. The test in Frazil depends on a single number, the *score*. The shared nonces are the bulk of the cost, and the test rejects about two in five of them.

A second challenge cannot simply be applied to a rejected nonce. The test rejects nonces that already point along the shift, and this biases the rejected ones towards $`c\mathbf{s}`$, a direction that depends on the key. The form of this bias is known. To a rough approximation, a rejected nonce is distributed as a fresh nonce plus the shift. The idea is to subtract the shift and use the nonce once more. The approximation being only rough, a second test of the same kind decides which rejected nonces may be moved.

## Release, move or discard

We work in one coordinate. The standard deviation of $`y`$ is $`\sigma`$ and the matching coordinate of the shift is $`\nu`$, so the response is $`y + \nu`$.

The score $`\theta`$ is the log-ratio of the density at $`y + \nu`$ to that at $`y`$. The test releases $`y + \nu`$ with probability $`ae^\theta`$ for some constant $`a`$, and a value released in this way is distributed as a fresh nonce.

The argument can be run in the reverse direction. For the move, the score $`\theta'`$ is the log-ratio of the density at $`y - \nu`$ to that at $`y`$. If the nonce is *moved* to $`y - \nu`$ with probability $`be^{\theta'}`$ for a constant $`b`$, the moved nonce also has the distribution of a fresh one, for any value of $`\nu`$.

When one score rises, the other falls. For a Gaussian, $`\theta = -(2y\nu + \nu^2)/2\sigma^2`$ and $`\theta' = (2y\nu - \nu^2)/2\sigma^2`$. Their sum $`\theta + \theta'`$ equals the small constant $`-\nu^2/\sigma^2`$. A nonce that is likely to be released is unlikely to be moved. A single uniform number $`U`$ between 0 and 1 can therefore make both decisions. The nonce is released if $`U`$ is below $`ae^\theta`$, moved if $`1 - U`$ is below $`be^{\theta'}`$, and discarded if $`U`$ lies between these two thresholds.

For this to work, the two probabilities must never total more than one. Outside a rare tail, $`e^\theta`$ and $`e^{\theta'}`$ are both at most some bound $`M`$. (This $`M`$ is not Frazil's count of preparers, and $`b`$ is not the accept bit.) The plain test, without moves, uses $`a = 1/M`$. If the test also moves nonces, the sum of the two probabilities peaks at the two ends of the range of scores. At the end where $`e^\theta = M`$, the ratio $`e^{\theta'}`$ is at most $`1/M`$, so at that end $`aM + b/M \le 1`$ suffices. At the other end the same condition applies with $`a`$ and $`b`$ interchanged. The choice $`a = b = 1/(M + 1/M)`$ satisfies both.

Figure 1 plots the outcomes, the score along the horizontal axis and $`U`$ along the vertical. Under the plain test, points below a rising curve are released and everything above it is discarded. The discarded region is largest at low scores. A move is likely there, and moves fill it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moved-nonce-dark.svg">
  <img src="../../figures/moved-nonce.svg" width="640" alt="Two squares with the score across and a uniform number upward. The plain test releases under a rising curve and drops the rest. With moves, a lower curve releases, a curve from the top moves the nonce, and a thin gap drops it.">
</picture>

*Figure 1.* The outcomes with and without moves, for $`M = 1.7`$. Each outcome is labelled with its probability.

The mean of each ratio is one, so a test releases with probability $`a`$ and moves with probability $`b`$. That makes $`1/a = M + 1/M`$ tests per release. A nonce survives its test only if the test moves it, so a release uses $`(1 - b)/a = M - 1 + 1/M`$ nonces. For the plain test both figures are $`M`$. At $`M = 1.7`$, about Frazil's value, moves take a release from 1.7 nonces to 1.29 and from 1.7 tests to 2.29. Moves replace nonces with tests, and so help only when $`M`$ is small and a nonce is much more expensive than a test.

## Moving a nonce without changing the shares

On whole vectors the shift $`c\mathbf{s}`$ is secret. No party is able to subtract it from a share, and nothing here calls for doing so. The key consists of $`\mathbf{s}`$ and $`\mathbf{s}'`$ with public $`\mathbf{t} = \mathbf{A}\mathbf{s} + \mathbf{s}'`$, and the nonce likewise consists of two parts, $`\mathbf{y}`$ and $`\mathbf{y}'`$. The commitment $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$ is public, and the same map takes the shift to $`c\mathbf{t}`$. Any party can compute the moved commitment $`\mathbf{w} - c\mathbf{t}`$ from these, and the shares of the nonce are left as they were.

The parties simply keep a record. Here $`\bar{c}`$ is the sum of the challenges by which a nonce has been moved. When the next challenge $`c`$ arrives, the response is the stored nonce plus the *net shift* $`(c - \bar{c})\mathbf{s}`$. In other words, a signer answers on $`c - \bar{c}`$ in place of $`c`$.

Updating the score is no harder. The score's only dependence on the nonce runs through the nonce's product with the key. The moves subtract $`\bar{c}\Gamma`$ from that product, with $`\Gamma`$ the autocorrelation of $`\mathbf{s}`$, which is stored together with the key. The net effect is that the score picks up a term linear in $`\Gamma`$. A moved nonce follows the same distribution as a fresh one. Each test's score accordingly stays within its usual range, and there is no need to enlarge the ring in which shares are held.

The two scores cannot share one opening. It is tempting to open one masked score and to treat $`-\theta`$ as the score of the move. On whole vectors the picture changes. There the constant $`\theta + \theta'`$, equal to $`-\nu^2/\sigma^2`$ for one coordinate, becomes $`-\langle cc^\ast, \Gamma\rangle`$. That value is determined by the length of $`c\mathbf{s}`$ and, through it, by the key. Moving with probability proportional to $`e^{-\theta}`$ would still leave a fresh nonce, but the rate of moves would then depend on the key. This is why the two scores are opened under different masks.

## The protocol on Frazil

All parties must know a moved commitment before its next message is chosen. Frazil satisfies this condition. It publishes its commitments in advance in any case, and a late coin makes each challenge fresh. Setting and assumptions are as in Frazil. The parties have an honest majority under static corruption, ML-DSA-65 is assumed unforgeable with the hash modelled as a random oracle, and the pairwise keys come from ML-KEM.

Signers in Frazil go through a list of prepared attempts. Attached to each attempt is a *kit* of preprocessed material. It turns the masked score into a hidden verdict by drawing an exponential coin, and the verdict is a pass if the coin exceeds a threshold that is a decreasing function of the score. Signers hold two seeds, an accept seed and a reject seed. Adding moves touches three parts of the protocol.

**Paired kits.** A kit for the release is paired with a kit for the move, and their coins are coupled like $`U`$ and $`1 - U`$. A pair and a plain kit, meaning one that only releases or discards, always draw their values under different names. If they shared a name, the accept seed of one kit could release a response that another refused. Each of the two masked scores has random values and a pad of its own. The check that the opened numbers are true weights each number with a secret factor of its own: without this a refused response opens, or a discarded attempt is freed as moved. A signer answers the opened numbers of a position once, in the list in which it masked them, since a second answer on a false number after a move gives the key. The low digits of one coin are independent of those of the other. A small table draws the high parts of both in one go, restricting a large release coin to $`U`$ near 0 and a large move coin to $`U`$ near 1. In this way a release and a move never coincide, except for scores low enough that a kit may misread them.

**A move seed**, joining the accept and reject seeds. Away from those very low scores, the verdict opens one of the three: a release opens the accept seed, a move the move seed and a discard the reject seed. The move seed also unlocks the reject seed. In this way the chain continues. A signer frees the moved attempt for a later list, under a new coin, only when it is shown its own move seed of the kit at that position, and it compares the two before it frees anything. The move seed is drawn apart from the other two seeds and in the same way, so that the corrupt parties cannot compute that of an honest signer: if they can, a discarded attempt goes on as moved. The kit of a move is spent. If a signer skips the comparison, or if the move seed equals the accept seed, a released attempt is freed and answered a second time, which gives the key. A kit that serves twice shows the difference of two scores. Each of these attacks works in [the simulation](../../code/calc/variants/moved_nonce_points.py) once its rule is dropped.

**Histories.** Signers must get $`\bar{c}`$ right. A false move, or a missing one, makes a response wrong by a whole shift, and responses of that kind reveal the key. To rule this out, a signer logs every move it was shown as an *entry*, which holds the challenge and the set of parties that took part. It forms the entry from its own challenge and the signer set of the list. Any later list states the full history of an attempt, and the list's digest binds all signers to that history, challenges and sets alike. When a signer frees a moved attempt, its record becomes the history that the list stated for that position, followed by the new entry. A record changes in no other way. An attempt that is freed behind an accept seed keeps the record it had, since otherwise an untested attempt goes on as moved. A signer refuses a history that does not begin with its own whole record, and it computes $`\bar{c}`$ and the number of moves from the history alone. It computes the moved commitment from the whole $`\mathbf{t}`$ that it stored with the key, never from a value in a request: a coordinator that supplies $`\mathbf{t}`$ obtains a response on a challenge known before the list. A party absent from a move has no way to check it. It takes the entry on trust only if the entry names $`T`$ distinct parties that prepared the attempt, none of them itself.

As an illustration, take three of four with one corrupt party. Parties 1, 2 and 3 witness a move, and afterwards parties 2, 3 and 4 receive a list. Party 4 takes the entry on trust. Parties 2 and 3 check it against what they recorded, and at least one of them is honest. In the general case, unless each batch has one fixed signer set (see below), twice $`T`$ minus the number of parties that prepare must exceed $`f`$, the number of corrupt parties. If this bound fails, a false entry passes on trust and the key follows from two signer sets. Where the bound holds, any two sets of $`T`$ signers overlap in an honest party that knows whether the move happened, and so no list with a false or missing entry ever completes.

Optionally, Frazil can fix one signer set for each batch. Under that option two sets of $`T`$ can fail to share an honest party, so no entry is accepted on trust.

A nonce is moved $`K`$ times at most, and $`K`$ is the *cap*. An attempt with $`k`$ moves in its history is at *stage* $`k`$. Below stage $`K`$ it meets paired kits, and at stage $`K`$ a plain kit, one that only releases or discards. A signer refuses a list in which a history is longer than the cap or a kit is not of the kind for its stage. The argument below needs the kind of kit to follow from the stage. In a simulation of message-passing parties, a lying coordinator working with one corrupt party listed a false history. With the cap and one of the checks on histories taken out, that single false entry, repeated many times, recovered the key from ten responses.

## Security

The argument, given here as a sketch, is Frazil's with one extra step. The simulator samples every challenge and response on its own and, when the commitment is opened, programs it to agree with them. It sets the hash when the coin opens. This means that when the commitment is opened it has to know how many times the nonce will be moved. One commitment cannot be matched to two stages, because two short responses for a single commitment would give a relation on $`\mathbf{t}`$.

For each stage, the simulator accordingly samples a challenge and a uniform number beforehand. In its game a move needs a number from a fixed upper part of the range and a release needs one beneath it, as the largest release probability and the largest move probability add up to less than one. At stage $`K`$ nothing moves, and the upper part is empty. Consequently, a release can happen only at the first stage whose number falls below the upper part. That is where the simulator programs the commitment, and because the commitment is uniform, it discloses nothing about this choice.

Beyond that step, the argument follows Frazil's, taken at the net shift. Frazil's table with noise added equals a Gaussian times a small ripple, and [a tilt is a shift](signs-on-lines.md#rejection-with-a-non-gaussian-nonce) of this ripple. Any forger would break ML-DSA-65 given $`\mathbf{t}`$. Hence both the signature distribution and the mechanism that computes it depend on rung 1, the standards themselves. The reduction is less tight than Frazil's. Sums of challenges make the shift's entries larger, after which the truncated tail of the table forces a lower order in the [Rényi divergence](../ground/proof-recipe.md#step-1-simulating-signing-from-the-public-key).

## Cost

For Frazil with three rounds, moves cut the number of nonces needed per signature, and cut it most where nonces are costly and there is no spare party. Tests are where the expense lies. Each one is doubled and more of them are run. At 17 of 25, holding the round count fixed requires answering four attempts at a time rather than three, which adds to the traffic sent after the message.

Rough counts put the cost of moves above their saving for:

- the two-round form of Frazil, where tests are garbled tables;
- [large groups](../across/large-groups.md#frazil-for-large-groups) with 64 or more parties, in which the post-message rounds dominate;
- [Serac](serac.md), where each test requires fresh commitments;
- [Graupel](graupel.md) without [tokens](graupel-turns.md), in bytes.

When nonces are local, which is the case in [Glaze](glaze.md), $`M`$ is large and the saving comes to less than one commitment.

## Comparison with the ranked pick

[The ranked pick](fewer-attempts.md#choosing-among-several-challenges) is another way to use the region of Figure 1 that the plain test leaves unused: it gives one nonce many challenges simultaneously. For unaided Moulin, [a rough count](../../code/calc/variants/moved_nonce_costs.py) made without a written protocol finds no gain from moves over the ranked pick, since they send roughly the same number of bytes over more rounds. On Frazil the ranked pick gains less than moves do, because every challenge requires keys for all signers. It is unknown whether the two techniques compose.

## Limits

- Everything in [Frazil's limits](frazil.md#limits) applies. A cloned party plus $`f`$ corrupt ones exposes the key. With $`2f + 1`$ of $`3f + 1`$ signing, an honest party whose history has been rolled back can release a response that is off by a full shift.
- The saving is for honest runs. A moved attempt can be wasted, undetected, by a single corrupt party.
- Frazil has [five further optimisations](../../proofs/frazil-levers.md) that cut its traffic, and the argument above does not cover moves on top of them.
- An attempt now lives longer than a test. For moves, adaptive corruption, quantum queries, cloned parties and the other forms of Frazil are unresolved.

## Credits

Choosing among $`y + \nu`$, $`y - \nu`$ and an abort with a single uniform number is done in [Gärtner, 2024](../../references.md#gartner24) (section 3), which draws on the two signs of [BLISS](../../references.md#bliss). In that setting both values are valid responses. Because ML-DSA's verifier accepts just one sign, the second outcome here produces a nonce rather than a response. Part of a rejected Dilithium nonce is reused by [Sprenkels and Westerbaan](../../references.md#sw20).

## Code

[constants](../../code/calc/variants/moved_nonce_constants.py) · [costs](../../code/calc/variants/moved_nonce_costs.py) · a simulation [with message-passing parties](../../code/calc/variants/moved_nonce_points.py)
