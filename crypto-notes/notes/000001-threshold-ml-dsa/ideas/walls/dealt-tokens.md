# Dealt tokens for local rejection tests

The question here is whether local rejection can make do with fewer attempts when a dealer hands out rejection coins that are secretly correlated. The starting point is the lower bound in [local nonces](local-nonces.md). With all signers honest, correlated coins bring the number of attempts down. If only one signer is honest, no such dealing beats the local-nonce bound. Where fewer signers are corrupt, one coin hidden from all signers does help, and we outline a test that uses such a coin.

## Local tests and the local-nonce bound

Under local rejection, each signer tests its response with a locally drawn coin, and an attempt goes through only when all $`T`$ tests pass. Inside each response is a *shift*, the term contributed by the signer's part of the key. We measure the shift in standard deviations of the signer's piece (the short part of the response that no other signer knows) and write $`\nu`$ for the result. The single-signer bound in [local nonces](local-nonces.md) says that a signer testing with its own coin accepts approximately $`e^{-L\nu}`$ of its responses. Here $`L`$ is that bound's slope: one more standard deviation of shift divides the pass rate by about $`e^L`$. With the $`T`$ pass rates multiplied together, the number of attempts has a logarithm of approximately $`L\nu T`$. Evaluated at $`T = 9`$, 13 and 17, this is the local-nonce bound of 66, 1,500 and 60,000 attempts.

## Dealt tokens

Alternatively, a dealer could hand the coins out, correlating them across the signers. A secret dealt in this way is what we mean by a *token*. A token is visible to its holder. We show a lower bound on proofs, with these hypotheses:

- in a Gaussian model, proofs simulate accepted responses from a distribution independent of the key;
- responses are open, so a pass makes all of them public;
- the error does not exceed $`2^{-64}`$;
- the nonce has the [reference widths](../../terms.md#reference-widths);
- tokens are independent of the keys, nonces and states of all signers;
- a corrupt signer can send any keep bit, its word on whether it keeps its response, since nothing proves it;
- each signer's part of the key is hard to recover.

That last hypothesis is a heuristic, the same one that the local-nonce bound assumes. In effect, the corrupt signers have no way to find an honest signer's part of the key, so each honest test must hide its signer's shift. If these hypotheses hold and only one signer is honest, dealt tokens need at least the 66, 1,500 and 60,000 attempts of the local-nonce bound.

The bound can be sidestepped in three ways. A dealer that sees keys and nonces breaks the hypothesis restricting what tokens depend on, and can carry out one joint test directly, such as [Glaze's](../test-hidden/glaze.md). On inputs that nobody checks, one coin hidden from all signers is useless against $`T - 1`$ corrupt signers and useful against fewer. If each signer proves its keep bit, the bound with one honest signer falls to 10, 32 and 101 attempts, for shifts of equal length.<sup>[proof](../../proofs/dealt-tokens.md#4-tokens-that-a-holder-cannot-see-or-cannot-misuse)</sup>

## A single token

First look at the usual test by one signer. It accepts its response with a probability equal to the ratio of two densities, capped at 1. The signer's *score* is that ratio's logarithm, up to a constant. The cap takes effect far out in the tail of the score, which leaves part of that tail absent from the accepted responses. The cut's position governs the pass rate. Cutting earlier means more passes, but the error from the lost tail, in squared Hellinger distance, must be smaller than $`2^{-64}`$, which pushes the cut a long way out.

Next, a dealer hands a secret token to at most one signer in each attempt. Signers holding no token use an early cut. The token holder accepts a response only when it comes from the part of the tail that an early cut would throw away. To an observer ignorant of which signer has the token, the responses follow a mixture of the two distributions, and the tail reappears in that mixture.

Here is where the saving comes from. The usual test with its late cut is already this kind of mixture, with each signer drawing a token for itself. Occasionally two signers both draw a token in one attempt. An attempt like that needs two signers to be in a rare state simultaneously, which makes a pass very unlikely and the attempt wasted. The dealer never deals two tokens in one attempt, so a pass comes after fewer attempts than under the usual late cut.

## All but one signer corrupt

The saving holds only if holders follow their tokens. A corrupt signer can keep its response when its token says to drop it. Under the rule of at most one token per attempt, a corrupt holder keeps whenever it chooses. This makes the early cut of the honest signers visible in the kept responses and raises the error from $`2^{-64}`$ to about $`2^{-38}`$.<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup>

The same deviation yields a bound for every dealing of this kind. In one adversary strategy, signers $`1, \dots, j - 1`$ always keep while the remaining signers follow the rule. Because signer $`j`$ is honest under this strategy, its part of the key must stay hidden. Of the attempts that would pass if signer $`j`$ also always kept, it passes no more than the fraction that the single-signer bound permits. Repeating this for $`j = 1, \dots, T`$ multiplies these fractions regardless of what the dealer does, provided the tokens depend on no signer's key or nonce. Hence the 66, 1,500 and 60,000 attempts of the local-nonce bound continue to hold.<sup>[proof](../../proofs/dealt-tokens.md#2-all-but-one-corrupt-the-door-is-shut)</sup>

The first way to circumvent the bound comes in through this condition on keys and nonces. A dealer that reads them can run a joint test itself, as in the last row of the table below.

## Fewer corrupt signers

For $`f`$ corrupt and $`h = T - f`$ honest signers, the answer turns on who sees the coin and on what is known about the inputs to the test.

Each token is visible to its holder. A *hidden coin*, by contrast, is a single shared coin whose value no signer sees; the group opens only a value computed from it and from the signers' inputs.

An input counts as *capped* when it is known only to lie below a bound. A *checked* input is one proved to come from an honest draw.

The table below compares four ways to combine the tests, for 17 signers of whom eight are corrupt. In the middle column, the logarithm of the number of attempts is expressed in terms of $`L`$ and $`\nu`$. The last column lists two numbers of attempts: a lower bound, then the fewest attempts needed by any rule we computed.

| What joins the tests | $`\ln`$ attempts, about | $`T = 17`$, $`f = 8`$: at least; enough |
|-|-|-|
| nothing: own coins | $`L\nu T`$ | 60,000; 121,000 |
| tokens that holders see | nearly the same for $`f`$ near $`T/2`$ | 43,000; 121,000 |
| a coin that nobody sees, on capped inputs | $`L\nu(f + \sqrt{h})`$ | 1,360; 2,120 |
| the same coin on checked inputs | $`L\nu\sqrt{T}`$ | 15; 18 |

Every row assumes open responses (each one is revealed on a pass), the Gaussian model at the reference widths, error $`2^{-64}`$, and, as a heuristic, a hard part of the key at each of the 17 signers. Under that premise the lower bounds are established by [proof](../../proofs/dealt-tokens.md), with equal pieces for tokens that holders see. The 15 in the last row is [computed](../../code/calc/bounds/reject-checked.py). The rules are [computed](../../code/calc/bounds/dealt-tokens.py) with all shifts of equal length. Because the first three rules incur the error of all nine honest responses ($`f = 8`$ leaves $`h = 9`$), the figure for own coins grows to 121,000.

Tokens that their holders see hardly change the numbers. With a hidden coin on capped inputs, $`f + \sqrt{h}`$ takes the place of $`T`$ in the exponent. Each corrupt signer still contributes a full factor, while the honest signers together contribute only about $`\sqrt{h}`$. Setting $`f = T - 1`$ recovers the local-nonce bound. On checked inputs the exponent drops to $`L\nu\sqrt{T}`$. The last row corresponds to [Glaze's](../test-hidden/glaze.md) test, which needs a proof of each score.

These counts compare the tests for a single kind of key, in which every signer holds a hard part. When only nine of the 17 signers hold a part of the key and of the nonce, any eight corrupt signers still miss a hard part, and own coins need 87 attempts.<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup>

Once $`f`$ approaches $`T/2`$, tokens that their holders see bring only a small gain, because a corrupt signer can also invert its decision and keep precisely when the rule says to drop. This extends the argument of the previous section to $`f + 1`$ signers rather than one. The dealer must keep a fixed weight relative to a pass on every outcome in which at most $`f + 1`$ signers drop. That leaves it room to save mainly on outcomes with more drops. For $`f = 8`$ and above, our rules gain under half a percent over own coins, while at $`f = 1`$ one rule saves a factor of 5.7.<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup>

### Masked sums

In some designs, like [Rime on a ramp](../test-split/rime-wider.md), the honest responses come out only as a masked sum, and the signers look up their keep probabilities in a table. This analysis is carried out for orthogonal shifts, for proofs that simulate with the centred Gaussian, and for three parameter sets of that design. The size of the gain that tokens can bring then turns on how the proof bounds its error across adversary strategies. When the proof keeps one error bound for all strategies, no matter how rarely a given strategy passes, its bound extends to every token rule. When it tolerates more error for rare strategies, the bound extends only to rules that treat all signers alike. Across the tables in use, the gain from tokens is a factor of at most 1.2 to 1.5 in the first case and of at most 1.2 to 1.7 in the second.<sup>[proof](../../proofs/dealt-tokens.md#3-several-honest-signers-tokens-in-view); [computed](../../code/calc/bounds/dealt-tokens.py)</sup>

## A hidden coin on capped inputs

For the third row of the table, we sketch a test built around a coin hidden from all signers. The test works on capped inputs, and no signer has to prove a score.

Every signer maps its score to a public keep bit and a small secret *level* $`a \ge 0`$. The level represents a further pass probability $`\lambda^a`$ for a constant $`\lambda`$ just below 1, so that a higher level gives a lower probability. The group opens a secret geometric variable less the sum of the levels, and it passes if that value falls inside a window. The principle is the one behind [the exponential variable of the single-scalar test](../../tour.md#5-testing-in-secret): tested in this way, a geometric variable passes with probability proportional to the product of the $`\lambda^a`$.

Starting the window at 0 reproduces the local tests. The honest levels, however, almost surely add up to at least some known value; lowering the window by that value lets more attempts pass. Whether a level matches its score is never checked. Each level is written as a few bits carrying public weights, and each of those bits is sent masked by a bit that its signer dealt earlier. The one check made is that every dealt value is a bit. So levels are capped inputs, from 0 to a top level, and the most favourable claim open to a corrupt signer is level 0. Absent the bit check, such a signer could claim a negative level and push any attempt into the window. The shift is calibrated to the $`h`$ honest signers only. That absorbs $`f`$ such claims, and the test still pools the randomness of the honest signers. Calibrated to $`T`$ honest signers instead, the shift would let eight corrupt signers among 17 tilt every released sum along the key by about $`2^{-7}`$ deviations.<sup>[computed](../../code/calc/variants/hidden_coin_levels.py)</sup>

The key is that of Rime on a ramp, under an honest majority: $`T = 2f + 1`$ of $`N \gt T`$ parties sign, and at most $`f`$ of all $`N`$ are corrupt. Both the coins and the bits encoding the levels are produced by the preprocessing of [majority Moulin](../test-hidden/moulin-majority.md), before the message. A signer set collects them in a *pool*: the coins and, for every attempt, one *slot* of bits.

The signature distribution rests on MLWE at other distributions or sizes, and the mechanism that computes it needs only the standards, on the premise that the proof of the preprocessing extends to bits that one signer deals under tags and to the check on these bits. The form has the status of an idea. Its target is static corruption and classical queries, and the only messages it considers are those that no honest party approved.

The coin pools only the honest signers' randomness. Each attempt also carries more bits, and each signer set needs one more round and a pool, so the coin is justified only where own coins need many attempts.

## Limitations

- **Levels must stay secret.** An honest level is revealed if a slot or coin is used more than once, or if the [coordinator](../../terms.md#coordinator), the untrusted party that forwards messages, can shift a dealt bit. Once that happens, a [release](../../terms.md#approval), a party's final message toward a signature, leaks the key, and for Rime on a ramp's parameter sets at 9 of 13 and above it does so faster than it would without any rejection test. Should the sum of the honest levels become known, the leak is 1.7, 8.9 and 10 times as fast at 9 of 13, 13 of 19 and 17 of 25 (top levels 5, 6, 6), and about a thirtieth as fast at 7 of 10 (top level 3). Learning one level, or merely its lowest bit, has much the same effect (10 and 7 to 8 times at 17 of 25).<sup>[computed](../../code/calc/variants/hidden_coin_levels.py)</sup> For this reason each slot and coin has to be used only once, and the dealt bits must carry tags. Each signer marks a slot as used as soon as it binds that slot to a session, even if the attempt then stops. If it did not, cheaters would reuse a slot from a dead session, have two honest signers open a single spare coin on complementary bits, and recover the sum of the honest levels from the difference. Testing the degrees of the dealt bits calls for a blind, nobody may be asked to disclose a pool, and level sampling runs in constant time. Cloning or resetting a pool, or a random source that repeats across pools, reopens the leak. In the preprocessing, each coin comes out under a fresh mask of its own, since a coin that shows disables the test, and the dealt bits require dedicated pseudorandom values. If these duplicate the values behind anything else dealt there, the coordinator can recover the bits, and through them the levels.
- **No release without the true opening.** A signer opens only attempts that it kept, on masked bits that are each 0 or 1, and only from a pool whose check has passed. Before answering, each signer checks independently that its own bits and shares appear among those listed, that the shares are consistent with degree $`f`$, and that the value falls inside the window. It takes $`f`$, the shift, the weights and the window from its parameter set, never from the request. In the preprocessing the same holds for the degree, the pairwise keys, the dealers (all $`T`$ signers) and the distribution of the coin, which come from the parameter set and the record of the key. Each response mask is derived from a label obtained by hashing the pool, the slot, the coin, the bits of the signer's own opening and the listed shares, so the masks cancel only if all honest signers saw a single common opening. Pools and sessions admit exactly $`T`$ signers, and each attempt is opened on only one coin. With this key, no signer responds on keep bits only, whereas Rime on a ramp does. The ramp's key check and approvals stay, and a signer's state binds to one session and answers once. Without any one of these rules, a lying coordinator acting with $`f`$ corrupt signers can have responses released untested, and those releases leak the key.
- An adversary that corrupts more than $`f`$ parties reads the coins and can disable the test.
- The construction needs certified tables, and we give no parameter set for it.
- A pool belongs to one signer set. [Pingo](../test-hidden/pingo.md) addresses the same setting under the same assumptions and comes with a proof. At Rime on a ramp's parameter set for 17 of 25, the coin's commitments alone exceed 45 kB: 2,112 bytes for each of the 21.5 attempts that the tests alone need with that set's loosened tests (the table above instead counts shifts of equal length). So Pingo sends less.<sup>[computed](../../code/calc/variants/hidden_coin_levels.py)</sup> The ramp with [earned responses and matched tables](../test-split/rime-earned-wider.md#matched-tables-instead-of-a-key-check) is an idea with no pool. It needs spare sessions and a public file, and under it an accept bit is counted as a release.

## Open questions

The case of few corrupt signers is unresolved. For one or two corrupt signers among 17, the lower bounds, 129 and 640 attempts, are much less than the 23,500 and 46,200 of our rules for tokens seen by their holders.<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup>

The single-signer bound invoked throughout comes from [local nonces](local-nonces.md). The joint test on checked inputs is taken from [Glaze](../test-hidden/glaze.md), and the masked sums from [Rime on a ramp](../test-split/rime-wider.md). [Glaze on a ramp](../test-hidden/glaze-ramp.md) is the source of the secret coin and of the label on the response masks. The protocol of [Dwork et al., 2006](../../references.md#dkmmn06) (section 1) shares the inputs, checks only that they are bits, adds exponential noise generated in shares and opens the sum. Instead of proving a secret sum true, [Prio](../../references.md#prio) bounds what a cheater can add to it (section 1), and it checks a range through bits (section 5.2). Splitting a test into a cheap public factor and an expensive one is the technique of [delayed acceptance](../../references.md#delayed-acceptance).
