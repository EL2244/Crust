# Robust signing on packed shares

Below is a robust form of [packed Moulin](moulin-packed.md), in which signing completes even while up to $`f`$ parties stay silent or send false values, at the loss of some batches of preprocessing. The hard part is repetition. A robust coordinator must be able to ask a second group of parties for an opening when a member of the first falls silent. With packed shares, that second request can reveal a secret. We let the request be repeated safely by pairing a public test of the coordinator's replies with masks that are created at the point of use and keyed by a hash of the transcript. The design grows out of [Gyre](../test-opened/gyre.md) and [packed Moulin](moulin-packed.md).

## Setting

Two honest-majority designs prepare nonces for a standard ML-DSA-65 signature in *batches*, before the message is known. Both tolerate $`f`$ cheaters.

- [Packed Moulin](moulin-packed.md) packs several secrets into each share. This holds its traffic down among 25 to 100 parties, and the machinery it uses is standard. A batch ends, though, as soon as one party falls silent, and among 25 parties with threshold 17, eight cheaters can force many sets of signers to fail.
- [Majority Gyre](../test-opened/gyre.md), which is Gyre adapted to an honest majority, is robust. After the message it never aborts. Before the message, cheaters can make it lose at most $`f`$ batches, provided no two batches are open at the same time. Nothing in it is packed, and its traffic is many times larger.

Robust packed signing brings the two together. If a party falls silent, a robust coordinator turns to another group of parties for the same opening. The example below shows that with packed shares this second request can betray a secret, and the design makes that repeat safe.

There are $`N = 3f + 1 \le 127`$ parties, with threshold $`T = 2f + 1`$. The adversary statically corrupts up to $`f`$ parties, and may corrupt the coordinator as well, which is trusted for liveness only. If the coordinator is honest and links are timely, the design outputs a signature however the cheaters behave. Safety holds without a clock or a log (a record that all parties read in the same order), and any message may be delayed for an arbitrary time. Verifiers run unmodified FIPS 204 at ML-DSA-65, under one long-term key. The building blocks are ML-KEM, ML-DSA identity keys and SHA-3, the last modelled as a random oracle in all uses other than the signature's hash.

## Packed multiplication and the reopening attack

Start with 10 parties, of whom $`f = 3`$ may be corrupt. With Shamir sharing, a party holds one point on a polynomial of degree 3 whose value at 0 is the secret. A *packed* sharing puts $`\kappa = 2`$ secrets $`x_0, x_1`$ at two points $`\sigma_0, \sigma_1`$ not assigned to any party. Such points are called *slots*, and $`\kappa`$ counts the secrets carried by one polynomial. For three points to reveal nothing, as before, the degree must be $`f + \kappa - 1 = 4`$. A message then carries two values.

For the product of $`x`$ and $`y`$, the parties each multiply their two points. Their products lie on a polynomial of degree 8, for which a *group* of nine parties is needed. The batch has already dealt:

- two random *targets* $`\tau_0, \tau_1`$ in a sharing of degree 4;
- a *mask*: a random polynomial of degree 8 that takes the targets as its values at the slots.

The nine parties each subtract their point of the mask and send the result to the coordinator. The coordinator interpolates, then reads $`x_0y_0 - \tau_0`$ and $`x_1y_1 - \tau_1`$ at the slots. The mask hides all other evaluations. The coordinator puts the two values into the slots of a new polynomial of degree 4, and over a private channel sends each party one point of it. The parties add in their shares of the targets, after which they hold the products.

Consider a coordinator that returns to one honest party $`h`$ a share that is off by an amount $`\delta`$ of its choosing. A later multiplication of that share by $`y`$, in a group that includes $`h`$, shifts the slot values by $`\delta`$ times $`y(h)`$ times a known weight.

A robust coordinator must ask a second group for the same opening when a party falls silent. If that group does not contain $`h`$, subtracting one answer from the other lets the coordinator compute $`y(h)`$, a share of the other factor. Among the openings in the batch are squares, and these determine the nonce's values up to sign. This one share, combined with the three corrupt points and the opened squares, recovers the signs of the nonce (measured: [script](../../code/calc/security/attacks-robust-packed-near-forms.py)). A second share of $`y`$ could come only from a second product with $`y`$. It is precisely the repeated request demanded by robustness that the attack uses.

## Countermeasures

The following four terms are used below.

- Each party hashes the replies it receives from the coordinator in the course of a batch, and this running hash is that party's *transcript*. Honest parties that received the same replies arrive at the same transcript, the true transcript. If the coordinator sends some parties replies that differ from those it sends the rest, it puts them on a *divergent transcript*.
- Here a *MAC* is a short code that one party computes on a message for another party, using a key the two of them share. Its receiver can verify it, and the coordinator has no way to forge it.
- A value is sent *unmasked* if it is sent without any mask that depends on the transcript.
- Near the end of a batch, each party *locks* on it, and locking cannot be undone. Up to that point, a party may vote to abort the batch and disclose its seeds, so that cheaters can be identified. From then on, the party will use the batch and never disclose them.

Gyre, a design without packing, has robust preprocessing for two reasons. An honest party uses only shares that have been tested against a polynomial that all parties can see, and masks are all keyed by the transcript. With both in place, a request repeated to another group tells nothing new. Neither condition holds for a packed batch of Moulin, and robustness brings in a third weakness. Each of the three discloses the key, the signs of the nonce or a share, and for each there is a countermeasure.

### Untested shares from the coordinator

The attack in the 10-party example targets this weakness. As a countermeasure, the coordinator is tested in the same way as a dealer. The test adds three steps to each reply but no rounds.

1. The coordinator hashes, separately for every party, the shares it returns to that party, and adds these hashes to the transcript.
2. Random weights are then derived from a hash of the transcript, and the coordinator publishes the weighted sum of all the polynomials whose points it returned, one sum for each degree.
3. Each party tests the shares returned to it against their hash and against these sums.

The weights are powers of one random element in a field of about $`2^{351}`$ elements. When the weights take this form, shares that do not lie on their polynomials get past the test with negligible probability, even when the coordinator learns the weights before deciding which parties receive the reply. The hashes bind the shares before the weight is drawn. Consider $`d + 2`$ parties and their shares of $`K`$ values. If the shares of some value are on no polynomial of degree $`d`$, at most $`K - 1`$ choices of the random element place the weighted sum on one. A union bound over every set of $`d + 2`$ parties and every hash call deals with the coordinator's choice. After the test, honest parties on the same transcript all hold points of the same polynomials, and a request sent again contributes no further information. A wrong value on a polynomial of the correct degree is not caught by this test. The end-of-batch check, described below, detects such a value.

### Masks dealt for one fixed group

A silent group member prevents the opening, and using the mask again for a second group produces two openings under the same mask. The countermeasure generates each mask when it is used. Values are divided into blocks, each opened through a named group of $`g = 2(f + \kappa) - 1`$ parties. Each member computes its part of the mask from pseudorandom streams it shares with each of the other members, with the transcript, the group and the block as input, where the block is named by its place in the layout of the round, whatever the request asks for. This is safe only because a party takes one reply from the coordinator in each round and never revisits an earlier round. Without that, the same honest parties could be induced to open one target on two transcripts, and the difference would reveal a secret. Along with its masked point, a party sends the values of its part at the slots, and with these the coordinator can strip the mask at the slots. The targets are no longer built into the mask. They become standalone packed values, and the parties subtract them from the products so that the products stay hidden.

Figure 1 depicts the outcome for the 10-party example, in which $`g = 9`$. Another group on the same transcript opens the same two slot values under a fresh mask. A divergent transcript gives nothing away while it is held by few honest parties. The points of a group lie on one polynomial of degree $`g - 1 = 8`$, and the mask leaves $`g - \kappa = 7`$ evaluations free outside the slots. Three corrupt points and four honest ones use up those seven, and it would take a fifth honest point for anything about the slots to become visible.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/robust-packed-views-dark.svg">
  <img src="../../figures/robust-packed-views.svg" width="640" alt="Three panels with ten parties, three of them corrupt. In the first, nine parties on one transcript send masked points of a product, and one curve through them shows two opened values at two slots that belong to no party. In the second, another group of nine on the same transcript sends points under a fresh mask: the curve differs, but the two values at the slots are the same. In the third, only four honest parties hold a divergent transcript. With the three corrupt points they fix too little, and curves through their points reach any values at the slots, so nothing shows.">
</picture>

Figure 1: Masks generated at use, for 10 parties (3 of them corrupt) and two slots. Any group on the true transcript opens the same values, while a divergent transcript held by too few honest parties reveals nothing.

### Honest parties outside the quorum

Packed Moulin leaves a few values unmasked when it sends them, for example the answers of its rounding audit. This does no harm in Packed Moulin, which uses a batch only if every party has supplied a MAC. An honest party led onto a divergent transcript would withhold its MAC, so whatever it revealed would belong to a discarded batch. A robust signer, by contrast, uses a batch as soon as $`2f + 1`$ parties agree. Up to $`f`$ honest parties may then sit on a divergent transcript of a batch in use, and any unmasked value sent there leaks.

One rule, governing what may be sent, is the countermeasure. Before the lock, a share or seed goes out only when masked by a pseudorandom stream with the transcript among its inputs, or after its holder has gathered MACs on its transcript from $`T = 2f + 1`$ parties. A dealer deals a single time, under its pairwise streams with the batch's name among their inputs, and seeds of an abandoned batch go out on $`T`$ votes. After the lock, a share or seed goes out only on $`T`$ MACs from parties that have locked. Because every party keeps the outputs at degree $`f`$, each step after the lock is an error-correcting opening that $`2f + 1`$ honest parties are able to complete.

Smaller rules close further attacks:

- each dealer signs its ciphertexts, since with unsigned ones a single batch can give away the key;
- the coins of each fresh encapsulation read the pair, since with one string of coins for all receivers a corrupt receiver opens every batch key of that dealer;
- every party checks what it received against the hash listed for it by the coordinator, which knows the weights when it builds its reply and could otherwise shift one party's values by a vector that the weighted sum maps to zero;
- parties sign their last points and their votes, since a false MAC there stalls an honest coordinator and identifies nobody;
- a vote counts only if it comes from the live process that joined the batch, since a restarted process has forgotten its lock and could vote to open a batch in use, which gives the key;
- for the same reason a party shows its seed only after its own vote and then takes no other step, a party whose test has failed never locks, and every MAC and signature covers a label of its kind, since the echoes before and after the lock can read one transcript;
- a party refuses a batch with more than $`3f + 1`$ members or fewer than $`T`$ dealers, and any group of the wrong size, with a repeated member or with a party outside the dealers, and it never reads a missing key as zeros, since the count in the security argument needs these bounds and a key read as zeros leaves a mask known;
- a party takes $`T`$, $`f`$, the committee's record, $`\rho`$, $`\mathbf{t}`$ and the name of its sharing from its own storage, and refuses a task that names others;
- the streams that hide a party's part of a sum also read the kind of sum, since one stream on two kinds gives exact equations on the key from each batch (measured: [script](../../code/calc/security/attacks-robust-packed-near-forms.py));
- each row of dealt values serves one kind of value, since a leftover target that serves as the source of a square shows coefficients of the key's mask up to sign;
- one set of $`2f + 1`$ parties, named in the transcript, rounds once, and the salt of the audit (below) enters the transcript before the MACs on which audit answers leave, since answers that leave with no MACs on the salt give $`\mathbf{s}_1`$;
- a party forms the message from its approval, fixes $`\mu`$ and spends the attempts in the step in which it echoes their use, since one member that lags and takes $`\mu`$ from a later approval gives a noisy equation on the key in each accepted attempt.

## Batch structure

A batch prepares 32 attempts of the [single-scalar test](one-scalar-test.md), Moulin's rejection test. An attempt here means one nonce used with one challenge. Once the countermeasures are in place, a batch proceeds in five phases.

1. Dealing. Parties deal random values by packed and plain sharings. These are checked like the coordinator's replies, with three weighted sums, a separate one per degree and modulus. Each sum is hidden by a dealt blind of its own degree and modulus, which serves nothing else and is not among the values that it weighs. One sum for both degrees would give away the key's mask, and so the key, once $`\kappa \ge 2`$.
2. Multiplication through groups, following the example.
3. Rounding. The batch computes in a large field, and a set of $`2f + 1`$ parties converts the nonce's masks to integers mod $`q`$. Each rounds its part under private noise, which no check on shares can detect. Hence the batch rounds more *candidates* than needed. A random salt, drawn late in the batch, picks a fifth of them for an *audit* that opens them and checks their rounding.
4. Check and lock. A single check folds every product into one equation over five values, called the *ends*. The masks and masking pairs of the check are dealt in the extension field of its weights, each pair at the degree of the values that it hides, since masks from the smaller field or of a lower degree show the key. After an echo, each party signs its points of the ends with the batch's name and its transcript. A party locks only if it holds such signatures from distinct members on its own name and transcript, with $`2f + \kappa`$ points on one polynomial for each packed end and $`2f + 1`$ for each other end, if its own points lie on these polynomials, and if the equation holds. At the lock it erases the batch's seeds and streams and all shares but the outputs.
5. Use. Once the message is known, error correction opens each value.

The coordinator records the cheaters it has identified and picks $`\kappa`$ to match the parties that respond. Each party is handled on its own schedule. A party's deadline starts from the message sent to it, which lets a party lag without being treated as silent. Given timely links and a single batch open at a time, the coordinator then loses no more than $`f`$ batches, aside from rare failures that identify no cheater. The reason is that each failed batch identifies a new cheater or finds a new silent party, and on timely links a silent party is corrupt. This parallels [ROAST](../../references.md#roast), which loses at most one session per cheater.

## Security argument

We sketch the argument, which turns on one count. Transcripts make up a *chain* when each one extends its predecessor, like the transcripts that an honest party produces one after another. An honest party's transcripts do form a chain, because it takes one reply a round, its transcript absorbs every reply, and a process joins one batch only, whose list holds the fresh hello of that process. Within a batch, the transcripts under which values are revealed all belong to one chain, by the following count.

Denote by $`c \le f`$ the number of parties that are actually corrupt; at most $`3f + 1 - c`$ parties are honest. For values to be revealed under a transcript, enough honest parties must act under it. The threshold is $`2f - c + \kappa`$ honest parties sending masked points, and $`2f + 1 - c`$ for sums sent under transcript-keyed streams, for values sent on MACs or for a use of the batch. Two transcripts that lie on no common chain have no honest party in common. Together they would call for $`4f + 2 - 2c`$ honest parties, more than there are. The 10-party example, with all three cheaters present, has seven honest parties, and a transcript needs at least four of them.

This means that no mask, target or audited candidate is shared by two transcripts that both reveal values. A *relation* is any statement covered by the check, for instance a product. Errors introduced by cheaters are fixed before the next random weight is drawn, and in consequence the final check catches any error that makes a relation false. Rounding errors are not part of any relation, and the most they can do is make attempts fail.

The rest follows the argument for [majority Moulin](moulin-majority.md). Outputs are correct whenever the check passes, no batch is both used and aborted, and openings after the lock are all correct. At its core is the same reduction as for majority Moulin, in which the signature's hash is programmed. Its end point is either key-only forgery of a standard key given $`\mathbf{t}`$ (the standards themselves) or the lattice problems of ML-DSA-65, MLWE and SelfTargetMSIS.

How parties are linked sets the security margin. If a fresh ML-KEM encapsulation is made for each batch and pair, each one adds a term to the bound. Gyre's *lasting links* hold on to an encapsulation for each pair from batch to batch. They would add one term for each pair to the bound and leave the traffic almost unchanged, as fresh encapsulations make up a small part of a batch.

## Cost and comparison

When all parties respond, the cost is much the same as for packed Moulin, which aborts, by [a count of bytes](../../code/calc/variants/robust_packed_costs.py). Packing uses spare evaluation points, which silent parties take away; at $`N = 3f + 1`$ with $`f`$ parties silent, not one product is packed.

For one class of engines this loss cannot be avoided unless secrecy is allowed to depend on a clock. Silent parties may be honest and merely slow. That leaves the responding parties to tolerate all $`f`$ cheaters without help from the silent ones. Our [lower bound](../../proofs/lower-bounds/robust.md#5-silence-limits-packing) applies to any engine that reads products of packed factors through a linear map from points, masks and the products each party forms from its own points, in which nothing else a party holds depends on the factors. Beaver triples fall outside its scope.

Leaving aside rounding errors that the audit lets through, the worst that $`f`$ cheaters can do on timely links is to:

- go silent, making the cost that of the unpacked case;
- delay their responses up to the deadlines;
- make a few attempts fail;
- make $`f`$ batches fail each time the coordinator starts, if batches are open one at a time.

Majority Gyre sends more traffic than this design while most parties respond, but Gyre's proof does not program the signature's hash and this design's argument does. The design falls behind [robust Frazil](frazil-robust.md), which prepares from seeds and also finishes when cheaters are present. Robust Frazil sends [a small fraction](frazil-robust.md#cost) of this traffic in exchange for more computation.

[Moulin on a quorum](moulin-quorum.md) is partly robust. One silent party is enough to abort its batches, and only its online phase carries on. On the other hand, it tolerates a stated number of cloned parties, and key generation and resharing fall under its bound.

When a polynomial carries a lone value, [majority Moulin's](moulin-majority.md) unpacked circuit would open fewer values and do without targets. [A count of bytes](../../code/calc/variants/robust_packed_costs.py) estimates the saving. The security argument above does not cover this switch.

## Variants

### The Gyre circuit

The engine can run [the Gyre circuit](../test-opened/wrapped-response.md), placing one attempt in each slot. That circuit makes the nonce from shared bits and rounds it exactly, so there is no need for the audit. The core is then the standard signer. Its unforgeability would follow [Gyre's online game](../../proofs/gyre.md#2-online-game), with $`\mathbf{t}`$ given, from ML-DSA-65's lattice problems and without programming the hash, with one MLWE term for Gyre's short masks in every attempt. This form is a sketch. After the lock, a batch obeys Gyre's rule and is devoted to one message at any time. Packing the circuit may add rounds.

### Subset seeds

For groups no larger than about a dozen parties, there is nothing to deal. Every set of $`N - f`$ parties holds a long-term seed, from which [pseudorandom secret sharing](../../references.md#pw-prss) derives shared values and masks without any exchange of messages. Any $`2f + 1`$ responses open a product. If the list of a failed batch includes every honest party, replay identifies a sender of false points: each seed has $`f + 1`$ honest holders, and the claims they agree on decide the key that the seed supplies for this batch. The seed itself is kept secret throughout. A batch's name hashes a fresh hello of each listed process, and its keys read this name. A party tags a batch as open or its attempts as spent, never both. It shows the keys of a batch only on $`2f + 1`$ tags *open* of listed parties, and reads its share of the key only on $`2f + 1`$ tags *spent* on one attempt and message, since a batch that is both opened and used gives the key. This form has no need of a clock of any kind. For the rounding it can run the Gyre circuit or a binary adder, although with the adder, identification by replay is open; in small groups Moulin's test would work as well, its rounding derived from the seeds. This form is a sketch. For every value, a party expands $`\binom{N-1}{f}`$ seeds, 495 for 13 parties and 3,003 for 16. Beginning at 13 parties, the computation is heavy, as it is for [the stateless signer](../../proofs/stateless.md#7-limits).

## Limitations

- The key follows from any $`f + 1`$ shares, and corruption is static. The argument admits only classical hash queries and inherits majority Moulin's limits of $`2^{64}`$ batches and $`2^{64}`$ attempts.
- Adaptive corruption is open. [The steps that serve the stateless signers](../../proofs/adaptive-robust.md#2-why-nothing-is-lost) take the engine's hashes to be programmable oracles and use a weaker notion of signing. Under that notion a message is taken as signed once $`f + 1`$ parties have echoed or approved it while they were honest. The static argument counts $`2f + 1 - c`$ honest echoes, $`c`$ being the number of corrupt parties.
- A batch lives in memory. On disk are stored a key share with its salt and the list of hashed shares, the seeds of two keys, $`\rho`$, $`\mathbf{t}`$ and the committee's record. One honest restart while $`f`$ parties are silent is fatal to a batch. A copy of a running process is classed as corrupt, and so is any member whose fresh random bytes repeat. A disk that is read later is taken to be corrupt from the outset.
- A finding that some party cheated convinces nobody but the coordinator. If no coordinator is trusted, each of $`f + 1`$ parties runs batches itself, with up to $`f + 1`$ times the traffic, and a message may collect several signatures.
- A message approved by some honest parties but not all can stall a batch, so the approval check must be one that yields the same result at every honest party.
- Small rounding errors escape the audit, and their effect on the signing success rate remains open. According to [majority Moulin's sketch](../../proofs/moulin-majority-sketches.md#the-audit), larger errors let cheaters make at most four attempts fail for every detection, on average.
- Key generation is taken to be ideal. If it runs on the same engine, unpacked, it moves $`\mathbf{s}_1`$ from the large field to $`q`$ by opening one difference. The weights that test this move come from a seed that opens only on $`T`$ MACs on the transcript that holds the difference, the points of the test come with MACs, and a member locks only if the test holds; otherwise a false share passes ([script](../../code/calc/security/attacks-robust-packed-near-forms.py)) or the key shows. A coordinator can still launch many runs, and cheaters can hunt for seeds that make runs fail while nobody is identified. Each task names a list of salted hashes of the shares, because a member that opens a false share alongside true ones reveals its true share; the list is distributed with the share and never replaced.

## Related work

Testing the coordinator. [Goyal, Liu and Song](../../references.md#gls19), section 2, consider a cheating reconstructor that returns inconsistent values and defend against it with full-degree masks and a batched check of its replies. Testing by one random linear combination is in the style of [Damgård and Nielsen](../../references.md#dn07) and [Shoup and Smart](../../references.md#pw-shoup-smart). In the [hashed check of verifiable secret sharing](../../references.md#pw-hash-vss) (Figure 1 there), a dealer first hashes its shares and then publishes one combination, which each party checks at its evaluation point. [TurboPack](../../references.md#turbopack) (appendix D.3, Protocol 12) tests the packed sharings dealt by its reconstructing party with one random combination, using a separate coin and round. Because our test of the coordinator derives its coin from the transcript hash, it adds no round.

Masks. [Benhamouda et al.](../../references.md#gprss), section 1.2, assign a masking polynomial to each subset of parties, letting a reconstructor of packed sharings proceed without stragglers. We let a packed opening be requested again by combining two techniques: returned shares that stay private under a public test, and masks generated at use and keyed by the transcript. Coins keyed by the verifier's messages, in [Canetti et al.](https://eprint.iacr.org/1999/022), section 2.2, are a related form of masks keyed by the transcript.

Other robust protocols. [SPRINT](../../references.md#sprint) and [Groth and Shoup](../../references.md#gs23) construct robust Schnorr presignatures from packed or batched sharings, running over broadcast or a blockchain. [Boyle et al.](../../references.md#bgin20) and [Fantastic Four](../../references.md#fantastic-four) work on replicated shares and complete even when cheaters are present, by identifying a pair of parties that contains one.
