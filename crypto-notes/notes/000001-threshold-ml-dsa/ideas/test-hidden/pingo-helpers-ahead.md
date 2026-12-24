# Pingo with helpers that leave before the message

We present a variant of [Pingo](pingo.md) in which $`f + 1`$ signers, possibly only one of them honest, check each other's contributions to the rejection test on shares that helpers left behind before the message. It builds on Pingo and on [helped Moulin](moulin-helped.md).

In [Glaze](glaze.md), signers generate their nonces individually, and each feeds one input, its local value $`\theta_i`$, into one rejection test that they run jointly. Pingo has each signer prove its $`\theta_i`$ correct, with the key holders checking these proofs on shares. That check works only if an honest majority is online at the last step.

In this variant, $`2f + 1`$ *holders* preprocess before the message. Later $`f + 1`$ of them, the *signers*, compute the signature between themselves, after the other $`f`$, the *helpers*, have gone. Their absence does not stop the check from working, since the check is linear in masks fixed before the message. A helper precomputes its part of the check, leaves it under pads with the coordinator, and departs.

The verifier is FIPS 204 as published, at ML-DSA-65, under one long-term key. The adversary statically corrupts up to $`f`$ of the $`N \ge 2f + 1`$ key holders, in any roles, and the coordinator is untrusted. A deviation by any party aborts the run, and the abort does not identify the cheater. The scheme comes in a *plain form* and a *secret-challenge form*. The second adds two rounds, and in it helpers leave much less behind.

## Conditional release of a response

Signer $`i`$ encrypts its response under a key $`\xi_i`$ of its own and sends the ciphertext. The goal is to reveal $`\xi_i`$ only if every $`\theta_i`$ has been proved. The mechanism has three parts.

Among the holders, values are shared with Shamir sharing, where a random polynomial of degree $`f`$ is evaluated at one point for each holder. In a sharing of $`x`$, holder $`j`$'s point is written $`x(j)`$.

Acting as prover, a signer masks every entry of its proof before sending it, and the holders obtain shares of these masks from seeds. A holder's share of an entry is the public masked entry minus the holder's point of the mask, so Pingo's *check value* is linear in these shares. After all proofs are in, public weights $`\pmb{\gamma}`$ are set by a hash, giving the check value $`\Delta = \langle\pmb{\gamma}, \mathbf{r}\rangle`$. The vector $`\mathbf{r}`$ lists every mask together with the constant 1, whose weight carries the public values. Correct proofs make $`\Delta`$ zero. False ones make it zero only under a rare hash.

When all holders are online, they open the key plus $`\lambda\Delta`$ for a random shared multiplier $`\lambda`$. The opened value equals the key when $`\Delta = 0`$ and is random otherwise.

## Precomputing the helpers' part of the check

An example is 3 of 5: five holders preprocess, three of them sign, and two leave as helpers. Being of degree $`2f`$, the product $`\lambda\Delta`$ can be opened only from all $`2f + 1`$ points, the helpers' among them, with Lagrange coefficients $`L_j`$. Inside each term the weights $`\pmb{\gamma}`$ can be applied last:

```math
\lambda\Delta = \sum_{j=1}^{2f+1} L_j\,\lambda(j)\,\langle\pmb{\gamma}, \mathbf{r}(j)\rangle = \sum_{j=1}^{2f+1} \langle\pmb{\gamma},\, L_j\lambda(j)\mathbf{r}(j)\rangle .
```

$`\pmb{\gamma}`$ is the only quantity determined after the message. The multiplier $`\lambda`$, like a holder's points $`\mathbf{r}(j)`$ of the masks, is fixed before it. A helper therefore precomputes its products $`L_j\lambda(j)\mathbf{r}(j)`$ and hides each under pads that it shares with the signers. The result, its *deposit*, is left with the coordinator, following [helped Moulin](moulin-helped.md#macs-prepared-by-the-majority). Once the message is known, the coordinator weights the deposits by $`\pmb{\gamma}`$, and each signer does the same to the products and pads it holds. In the sum the pads cancel, leaving $`\lambda\Delta`$.

Deposits are left unchecked. A false deposit offsets the sum by an amount known to the cheater, and to cancel $`\lambda\Delta`$ the cheater would have to guess $`\lambda`$.

## One multiplier for a pool

Deposits go toward a *pool*, the material the holders preprocess together before any message for use in many attempts (an attempt pairs one nonce with one challenge). The goal is one multiplier $`\lambda`$ shared across the pool.

Opening all signers' keys under the same $`\lambda\Delta`$ would let a corrupt signer subtract its key from the opened value, learn $`\lambda\Delta`$, and recover an honest signer's key. Distinct multipliers, one to a key, prevent this but multiply the deposits by $`f + 1`$. One more round avoids both, a device borrowed from [helped Moulin's four rounds](moulin-helped.md#online-signing-in-four-rounds). The signers open two values, one after the other.

1. They open $`e = \lambda\Delta - a`$. The term $`a`$ is a fresh shared one-time mask and hides the product.
2. They open $`\xi_i + \nu_i(e + a)`$ for all signers $`i`$, with $`\nu_i`$ a fresh shared random factor. By this step $`e`$ is public, which leaves $`\nu_i a`$ as the one product of secrets, and the helpers also deposited that product.

Correct proofs and a correct $`e`$ give $`e + a = \lambda\Delta = 0`$, and each opening comes out as the key $`\xi_i`$. In any other case the opened values are all uniform, and all the cheaters learn is that one guess of $`\lambda`$ was wrong. That is why one multiplier is enough for the pool as a whole.

## Series of blocks sharing one set of masks

Attempts after the message run in *blocks*. An attempt is *called* when the signers go on to open it, and no attempt uses up its masks unless it is called. Each set of masks needs a deposit from a helper, which is why sets should be few. This is the reason for a *series*: several blocks that share one set of masks. A series stops at its first call, and the blocks left in it are dropped. Attempts are wasted this way, but hardly any bytes, as long as blocks that wait with their commitments sent lie in other series.

One more link is needed. Each $`\theta_i`$ is sent under the cover of 13 random bits that belong to its attempt, and the same bits hide the random coin of that attempt's rejection test. These bits are what the proof must read, but the masks of the proof come from the series. To bridge the gap, a series carries bits that belong to it and not to an attempt, 13 to a signer, and those are the bits the proof reads. The prover goes on to show the xor of the series' bits with those of the called attempt, and with this xor the series' bits become the attempt's. In the same two rounds a second check value, over a field of $`2^{256}`$ elements, tests this xor. All signers' bits pack into one element of that field, which means one deposited value for each attempt covers this check.

## The plain form

1. *Pool.* All holders generate the coins and toss the rotations, the way Pingo does. They confirm the toss to the signers with MACs: without them a lone honest signer would have no way to detect a false toss. Helpers make their deposits and go.
2. *Commit, Reveal, Score and Prove* are taken from Pingo and run among the signers.
3. *Open.* Each signer runs Pingo's public tests on the proofs, checking their lengths, paths and window, and sends its share of $`e`$.
4. *Answer.* The signers send their shares of the keys $`\xi_i`$ and their encrypted responses.

## The secret-challenge form

*Folding* is how the proof is checked. A fold brings a long inner product down to a shorter one by evaluating polynomials at a random point, its *folding challenge*, not to be confused with the coin of the rejection test. The plain form takes every folding challenge from a hash after the message, which is too late for a helper. This forces a helper to deposit for the masked entries one by one, and most of its deposits go toward one vector of 257 entries in the proof: the direction of the latent.

In the secret-challenge form the first fold has width 16, and its challenge $`z`$ is generated in advance, in shares. The direction is arranged as 17 rows of 16 entries. The fold treats each row as the polynomial of degree 15 through its 16 values and evaluates that polynomial at $`z`$, with the effect that a row's masks enter the check through one sum. A helper folds each row's masks on its side, and 17 deposits do the work of 257.

This brings in new products to check. These sums are weighted by polynomials in the secret $`z`$, and two rows multiplied together give degree 30. This means the holders need shares $`\mu_u`$ of $`\lambda z^u`$ for $`u`$ up to 30, with $`\lambda`$ the pool's multiplier. Each series spends 30 products on them, and a cheater can slip errors into them. The multiplier catches such errors. Correct powers satisfy $`\mu_1\mu_{u-1} = \lambda\mu_u`$, both sides being $`\lambda^2z^u`$, and any error leaves behind a multiple of $`\lambda`$ that no cheater can cancel.

The provers send their first folded polynomial after the message. The signers open $`z`$ only at that point, and the later folds draw their challenges from hashes. Until then $`z`$ must stay secret: a prover that knows $`z`$ can pass a false $`\theta_i`$. If $`z`$ is opened falsely, the check value picks up a term, and the keys $`\xi_i`$ stay hidden barring a rare hash or a correct guess of $`\lambda`$.

## Security

The argument is Pingo's, extended by one rule: the two openings above are the only route by which a response is released. Look at a run in which one signer is honest. Under their pads, the deposits of honest helpers are uniform, as is $`e`$ under the mask $`a`$. The factors $`\nu_i`$ make the final openings uniform unless $`e + a = 0`$, an event possible only with correct proofs, a rare hash or a correct guess of $`\lambda`$. The upshot is that a response is released only on proved values of $`\theta_i`$, in one view that an honest signer has checked. The release can be simulated given one honest signer, and no signature can be made without an honest approval. The argument reads a test on each input of each step, and [the proof](../../proofs/pingo-helpers-ahead.md#7-rules-and-attacks) lists these tests and rules with the attack that each stops.

The argument about the signature's distribution rests on either of two kinds of key:

- *ramp keys*, under MLWE with continuous errors, which is MLWE at other distributions or sizes; their key generation has two parts more than Pingo's;
- *short keys* built from stock pieces, under the same MLWE problem as ML-DSA-65. They come as [pairs and a triangle](pingo-wider-check.md#keys-and-seeds-when-helpers-are-present), with one such piece assigned to each of $`f - 1`$ pairs and another to each side of a triangle. They let some sets of signers sign, not all. The same layout also takes Gaussian pieces, and then rests on the problem of the ramp keys.

On top of this, both kinds need SelfTargetMSIS. The machinery that computes the signature needs ML-KEM, identity signatures and a random oracle, in short the standards and no more.

[Theorem 3 on keys and parameter sets](../../proofs/glaze-helpers-whole.md#4-the-theorems) states the bound for static corruption and classical queries, including key generation, for 18 parameter sets ranging from 3 of 5 to 9 of 17. [A further proof](../../proofs/pingo-helpers-ahead-as-specified.md) extends it to the 17 sets of [the specification](../../specs/glaze-helped-ahead.md) and accounts for the values revealed by running time. Both forms have [implementations](../../code/glaze/helped/src/ahead/README.md). [The joint computation of the powers](../../lean/Pingo/Powers/Main.lean "Pingo.Powers.realizes") is machine-checked in Lean on ideal streams. [A refinement proof](../../lean/ties/Refine/PingoHelped/Ahead.lean "Refine.PingoHelped.Ahead.session") relates the code to a Lean model of the specified steps for twelve of the sets, without a security game. It relies on [premises](../../lean/TIES.md#pingo-with-helpers-ahead) about floating point, about termination of the loop that rounds a nonce, and about the calls into ML-KEM and ML-DSA-87. The premise about this loop is that it terminates within [2^56 iterations](../../lean/BOUNDS.md#s38) for every seed, and no theorem establishes this. In the model, as in the code, a signer samples the challenge from [256 bytes](../../lean/BOUNDS.md#s3) of stream and falls back to a lighter challenge if those bytes are exhausted.

## Comparison with other designs

With ramp keys, a signer sends 14 to 18 kB per signature at 3 of 5 and 123 to 224 kB at 9 of 17, depending on the form and the number of rounds. That last ramp is absent from the specification, whose triangle with Gaussian pieces needs 51 to 84.5 kB at 9 of 17.<sup>[computed](../../proofs/glaze-helpers-whole.md#5-costs), Table 5</sup> The heaviest load falls on a signer in the secret-challenge form and on a helper in the plain form. With three signers, [Rime with share estimates](../test-split/rime-shorter.md#share-estimates) sends roughly the same amount in as many rounds (17 kB), without needing a helper. With four or five signers, the secret-challenge form sends less than Rime.<sup>[estimated](../../code/calc/variants/helpers_ahead_costs.py)</sup> Where rounds are scarce, the plain form works well.

[Pingo for helpers and larger groups](pingo-wider-check.md) sends less, provided the helpers can still answer in the last round. [Graupel](graupel.md) dispenses with helpers entirely. It works on an encrypted seed and assumes circular security, for which no reduction to LWE is known. Its traffic is much the same at three signers and lower in larger groups.

The design is confined to approximately nine signers. A holder's stored seeds grow as $`\binom{2f}{f}`$, which is 12,870 at nine signers, and with a ramp key the number of attempts before a pass [climbs](../../proofs/pingo-helpers-ahead.md#6-rows) from 3 at three signers to 50 at nine. For larger groups [Frazil's form for few signers](frazil.md#signing-with-f--1-signers) does better, and it requires no more than the standards. [On pair keys](../across/large-few-signers.md) it gets to 34 of 100 if all 100 preprocess.

Checks precomputed attempt by attempt and nonces relayed by helpers both come out worse. Each would be expensive even if Glaze's pad had zero cost.<sup>[estimated](../../code/calc/variants/wider_check_levers.py)</sup> Besides, helpers that have departed have no way to check that pad, the sole weight of $`\theta_i`$ that is non-linear in the challenge.

## Limitations

- The stores of any $`f + 1`$ holders pin down the key, short keys included, and one honest approval is enough to make a signature.
- A cloned or reset signer, together with $`f`$ cheaters, lets slip its share, the multiplier of its pool or the challenge $`z`$ early. Knowing the multiplier or the challenge lets any $`\theta_i`$ pass. So a pool lives in memory only: it is never stored, copied or resumed, a restart drops it, and a helper erases it as it sends its deposits.
- Concurrent calls do the same. A call must test its series and mark it spent as one atomic operation.
- Repeated random bytes leak. Repeats at all honest holders betray the multiplier. In the secret-challenge form this happens even when there is no message to sign. The plain form leaks it through two openings on an approved message. A signer whose random bytes repeat can become a copy at a time when no helper is alive. To stop these repeats, each host writes a number over 16 of the 64 random bytes that start a pool, raises it durably before use, so that no two runs share it, and restores no process from a snapshot.
- Key generation opens sums without testing them. That lets one corrupt holder spoil a key as it is made, or wield a veto over it.
- A false deposit ruins a series or a pool, with no cheater identified.
- A pool is tied to one set of signers, and losing any of them or the coordinator means losing the pool.
- Adaptive corruption costs the proof a guess of the corrupt set, a loss of 3.3 bits at 3 of 5 and 14.6 at 9 of 17. For forgery, holders may belong to other committees with the same long-term seed, subject to rules for their hosts. The main rules are that every approval names its committee, taken from the record kept by the application, and that a holder enters a committee for one group of operators only. If the name is missing and callers derive the key's identifier solely from a group, then one approval meant for another committee, together with $`f`$ corrupt signers, suffices to sign under this key.<sup>[proof](../../proofs/pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption)</sup>
- Strong unforgeability, cloned or reset states and quantum adversaries are outside what the proofs cover. Timing must tell nothing about any secret, a requirement shared with Pingo.

## Related work

From [helped Moulin](moulin-helped.md#online-signing-in-four-rounds) we reuse deposits, one key for a batch (in our case the pool's single multiplier), the opening under a one-time mask and a fresh factor for each signer. Helped Moulin builds on [Dalskov and Escudero](../../references.md#escudero-dalskov), [SPDZ](../../references.md#spdz), [Beaver](../../references.md#beaver) and [Chida et al., 2018](../../references.md#chida18). The mask $`a`$ is the one-time mask written $`\phi`$ on its page. Helped Moulin uses these components to protect a nonce held in shares; we use them to protect a proof about a nonce held in pieces. Without any helper, and under LPN, [Glaze with proofs by vector OLE](glaze-cheaper-parts.md) checks the values $`\theta_i`$ on MACs toward each verifier. The encrypted response is also an example of [conditional release](../across/conditional-release.md).

Our check is an instance of verifying fully linear proofs on MACs made for the prover's masks during preprocessing. Mac'n'Cheese ([Baum et al., 2021](https://eprint.iacr.org/2020/1410)) studies this with one verifier, and [Escudero et al., 2024](../../references.md#epsw24) with many. [Boyle et al., 2021](../../references.md#bgin21) use, instead of these MACs, a trusted dealer who knows the masks and leaves early. The dealer also fixes the folding challenges. In section 4 Boyle et al. show that the parties can generate these challenges in shares, and we do so for the first challenge. In [Boyle et al., 2025](../../references.md#bghin25) the dealer may be corrupt if no party is. In our protocol the dealer's work is done by several helpers, who then leave, and any of them may be corrupt.

The folded check has the form given in [Boyle et al., 2020](https://eprint.iacr.org/2020/1451). Checking all products with one folded check is taken from [Goyal and Song, 2020](https://eprint.iacr.org/2020/134). Both works descend from [Boneh et al., 2019](../../references.md#bbcgi19). [The protocol and lemmas](../../proofs/pingo-helpers-ahead.md#8-credit) cite the other sources.
