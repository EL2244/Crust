# Yedoma with a pre-message filter

The filter described on this page extends [Yedoma](yedoma.md). Before the message is known, it discards attempts that are all but certain to fail the rejection test. It works on two things, the nonce and the low part of the commitment. Applied to the nonce, it is cheap and lifts the pass rate a bit. Applied to the low part, it brings failures forward to before the message. It also takes away the uniformity that allows Yedoma to open its verdicts unchecked. The verdicts must then be guarded, and the proof needs two more premises. The same filter goes into [the fewer-rounds form](exact-fewer-rounds.md).

## The margin of each test

In four attempts out of five, the standard's signer fails one of its two norm tests. In Yedoma a failure comes to light only after the message, by which time the attempt has already used up its rounds and bytes. Some attempts, though, are as good as failed from the start, and a batch can drop them early.

Each test looks at a value that exists before the key is used and that the key then moves. For the first test this value is the nonce $`\mathbf{y}`$, which $`c\mathbf{s}_1`$ moves. For the second it is the low part of $`\mathbf{w} = \mathbf{Ay}`$, which $`c\mathbf{s}_2`$ moves. The key's contribution to one coefficient is its *shift*.

The signer rejects any coefficient whose final value is within $`\beta = 196`$ of its bound. A shift never exceeds 196 and has a standard deviation of $`\sqrt{49 \cdot 20/3} \approx 18`$, from 49 signs and coefficients uniform on $`[-4, 4]`$. This means a coefficient that starts within 40 of its bound fails unless its shift is above 156, which almost never occurs. These starting values, 40 at either end of the range and 80 altogether, make up the *margin* of the test. The two tests do not share a margin.

## The filter

Yedoma prepares attempts in batches before the message. Their values are secret-shared among the parties, and the coefficients near a bound are already in secret slots. That lets a batch compute, in secret, whether an attempt starts in the margin, and open that bit without opening anything else.

Filtering the nonce is cheap. The coefficients of $`\mathbf{y}`$ are sampled independently, which means one that starts in the margin can simply be sampled again. The nonce ends up uniform on a somewhat shorter interval. Attempts are never lost, and the pass rate goes up slightly. A batch does need more rounds: the margin bit for the nonce cannot be opened before a later step of [Yedoma's batch](yedoma.md), and each resampling waits for it.

On the low part, a coefficient in the margin costs the whole attempt, since one coefficient of $`\mathbf{Ay}`$ cannot be resampled individually. Passes do not increase here. Failures simply come earlier, before the message. Dropping an attempt wastes its rounding and two fresh polynomials, and its three kept polynomials are put back into use, as happens after any failure on the low part, but only once the batch has passed its check. A batch that fails discards them: cheaters may have seen its values, and a response on such polynomials would reveal parts of $`\mathbf{s}_1`$. It consumes no table for its slots, never touches the key, and takes no round after the message. The bit that drops an attempt also covers an overflow of the low part's slots; otherwise a near value with no slot would miss the test, and a response that the standard rejects could be released. An overflow on the nonce stays secret, as in Yedoma.

In either case, any signature that comes out is one the standard's signer would output on the same nonce. The only ones missing are the rare passes that begin in the margin.

## Guarding the verdicts

Yedoma lets the parties open each verdict, pass or rejection, without checking it first. A cheater may lie about a shift. The tested value, though, is uniform on a range ([Yedoma's zone](yedoma.md#design)), so a test rejects the same fraction of values however it is shifted, and the verdict carries no information.

With the filter, this uniformity is gone. Yedoma's small example works modulo $`p = 7`$. The test rejects three residues, and one residue, standing in for the margin, never occurs as a starting value. If that residue is among the rejected ones, the test rejects two of the six remaining values, and otherwise three. The rejection rate now varies with the shift.

With the real parameters, the rejected starting values form a window of 393: the ones the shift moves to a signed distance from $`-196`$ to 196 of the bound. For almost all challenges the whole margin is inside this window. By lying about a shift, though, a cheater can slide the window so that one end reaches into the margin. Now the rejection rate depends on the key, and observing it over many attempts uncovers the key.

That is why the verdicts are guarded:

- Each verdict travels under one [lock](exact-fewer-rounds.md#locked-openings) for its block, which opens only if no party lied about the shifts that the slots fetch.
- A pass means a zero verdict. The check of the commitment's high bits outputs a value that is zero when all parties are honest. The parties add this value to the verdict, and a lie about those bits then makes it a rejection.
- Verdicts of individual slots are never opened. The only verdicts opened are two joint ones, one for the low part and one for all parts, each scaled by a secret random factor of its own.

The low part is opened masked, and not before the verdict. Opening it sooner would, over many rejected attempts, betray where the key has moved the margin. Forms that open it earlier, like [the three-round form](exact-fewer-rounds.md#lower-round-counts), are limited to the filter on the nonce.

Even if all parties are honest, rejections still depend a little on the key. So long as the window takes in the whole margin, it rejects $`393 - 80 = 313`$ of the values a starting coefficient can take, for any key. A challenge with a shift above 156 pushes one end of the window into the margin, and each unit of shift beyond that rejects one more value. Joint verdicts keep the effect small: attempts are rejected only a little more often than a simulator that does not know the key would reject them.

## Security

The argument is an adaptation of Yedoma's. Lean proves the reduction below for one key and a classical forger over an ideal engine with no parties. There are two such proofs, one for [both filters](../../lean/ExactSeeds/Filter/Main.lean#L20 "ExactSeeds.Filter.unforgeable") on true replies and one for [the filter on the nonce alone](../../lean/ExactSeeds/Filter/MainAlone.lean#L6 "ExactSeeds.Filter.Alone.unforgeable"), whose game lets no false reply reach the test on the response or any later step, and [the guide](../../lean/GUIDE-moulin.md#yedoma-with-a-filter-ahead) writes out the terms. The argument that the guards above enforce true replies among real parties is a sketch. In no attempt does the reduction query the stock signer more than once, and accepted views incur no loss beyond small statistical terms. Rejected views vary with the key, and a [Rényi bound](../ground/proof-recipe.md#step-1-simulating-signing-from-the-public-key) that weighs real probabilities against simulated ones accounts for this dependence. The bound maps the advantage $`\varepsilon`$ of a forger against the stock signer, with ideal draws and $`\mathbf{t}`$ in view, to $`F\varepsilon^{1 - 1/256}`$, beside a term for the matrix. The exponent is barely below one. The factor $`F`$ climbs with more attempts and with greater dependence averaged over the challenges of a message. Two premises hold this average down.

- *The key.* The tail of shifts is heavier for a key that has many coefficients of size 4. Key generation guards against this. It attaches to each coefficient a weight increasing with its size, totals the weights within each polynomial, and opens one bit, telling whether all the totals are below a cap. The bit opens before any part of the seed $`\rho`$, and a run whose key fails is erased. At the margin above, [at least 0.99 of keys pass](../../lean/ExactSeeds/Filter/Main.lean#L16 "ExactSeeds.Filter.key_rows") the check, but the key ceases to be an arbitrary key of the standard.
- *The hash.* For any message, a challenge with a large shift may come from only few values of $`\mathbf{w}_1`$. A hash with this property is said to be *typical*. Except with negligible probability, [a random function is typical](../../lean/ExactSeeds/Filter/Main.lean#L15 "ExactSeeds.Filter.random_typical") for all messages and all passing keys at once, so the number of queries, quantum or classical, does not appear in the bound. For SHAKE256, typicality is a premise, of the same kind as the one on the matrix.

Widening the margin prunes more failures at a greater loss in the bound.

## Costs and applicability

The filter is worth having where signing must finish in few rounds. A larger share of the attempts that reach the message pass, so fewer need to run in parallel. The filter on the nonce never loses an attempt and is usable in more settings. The full filter needs $`3f + 1`$ parties online, or $`2f + 1`$ on a [full turn of the key](exact-fewer-rounds.md#with-fewer-parties-online). Applied to the nonce only, the filter gets by with $`2f + 1`$ parties and no full turn, as long as a short check before its verdict confirms that no party lied about the shifts. In this form the test on the key reads $`\mathbf{s}_1`$ alone, and the verdicts on the low part open as in Yedoma, while no slot of the nonce opens its own verdict.

The filter has three drawbacks. The proof works only under the two premises above, and only for static corruption, classical queries to the engine and a key produced by this key generation. Yedoma's results on adaptive corruption, quantum queries and imported keys do not include the filter. The loss grows with every attempt, and a coordinator can use up attempts and produce no signature. Lies, finally, are dealt with only by the guarded verdicts, which keeps the filter out of Yedoma's [robust](exact-robust.md), [clockless](exact-no-clock.md) and [stateless](exact-stateless.md) forms. [The limits of the fewer-rounds form](exact-fewer-rounds.md#limitations) remain; in particular, one cloned or reset keeper gives the key to $`f`$ cheaters. [Serac](serac.md) and [Frazil](frazil.md), which program the hash and sign from other distributions, send less than Yedoma with the filter.

## Related work

[TALUS](../published/published-stock.md) likewise drops nonces near an edge. It clears every value within $`\beta`$ of a bound, and not merely the 80 values in our margin, in order to skip the test on the low bits. Its authors document the resulting leak and set a matching cap on the number of signatures under one key (version 5, sections 3 and 8.3). Here only the nonces that would almost surely fail the test are dropped, and the test itself is kept.
