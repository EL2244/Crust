# Seeds checked by the committee

This page builds on [what a seed must do](seeds.md) and on the [split seed](seeds-from-one-key.md). It offers two constructions of a per-view random seed, and neither uses a proof system. In both, the committee checks each party's published data itself.

## Setting

A chain that proceeds in *views* often needs a fresh random *seed* in each one, for instance to elect the next leader. In each view a leader proposes a block and the *committee* votes on it. The committee consists of $`N = 3f + 1`$ parties, at most $`f`$ of them corrupt. Corruption is static: the corrupt parties are fixed before the run. A certificate is made up of $`T = N - f`$ votes.

In these designs the votes deliver the seeds. Attached to each vote is a short *token*, the voter's share of that view's seed. Any $`T`$ tokens from a view fix the seed, and fewer give no information about it. Any $`T`$ votes contain $`f + 1`$ honest ones, and so a seed stays secret from everyone until $`f + 1`$ honest parties have voted, the release point of BLS.

All seeds come from one long-term key that the committee holds in shares, so the key is set up once for all views. The threat is a false token: it would alter the seed, and the $`T`$ tokens by themselves give no sign that one of them is false. As a defence, each party publishes data that pin its future tokens before they are due, and it must convince the others that these data come from its share of the key. The [split seed](seeds-from-one-key.md) uses a zero-knowledge proof for this. Here the committee checks the claim directly. The claim is cast as a polynomial of low degree, and each party evaluates it at its own point.

The check comes first, then two designs that use it:

- *All keys* uses hashes and no other primitive, and its work climbs steeply with the size of the committee.
- The *committee-checked split seed*, shortened to *checked split seed*, uses one lattice key and is meant for larger committees.

## Pinning tokens in advance

A view's value must be kept secret until $`T`$ tokens are known, so it lies on a polynomial of degree $`T - 1`$, with each token a point on that polynomial. Through any $`T`$ points passes some polynomial of that degree, and so nothing in $`T`$ votes is redundant: a false token escapes notice unless public data pin it.

The views to come are known from the start. Before a *window* of, say, 8,192 views begins, each party pins its tokens for that window. It publishes two values for each view in the window:

- a *digest*, a hash of its token and a secret mask;
- a *check value*, the mask plus a MAC key times the token.

These published data make up the party's *rows*. The MAC key comes from hashing the digests. By the time the MAC key exists, the party is already bound to its tokens, and it cannot tailor its check values to that key.

Anyone can test a token against the rows as soon as a vote opens it. The check value minus the MAC key times the token is the mask, and hashing the token with the mask must reproduce the digest. No false token passes this test.

Each window leaves one claim to check: that the rows were computed from the party's true share of the key, and not from tokens it chose freely. The check values are linear functions of the party's secrets, and the committee tests this linear claim.

## Checking a linear claim on shared data

The *sender* is the party whose rows are under test, and we begin by stating the claim abstractly. The sender has a secret $`k`$ that is already shared among the committee by a polynomial of degree $`f`$, and at that degree the $`f`$ corrupt parties learn nothing from their points. The sender claims a value for $`\Phi(k)`$, where $`\Phi`$ is a linear map obtained from a hash. In all keys, $`\Phi`$ computes a random combination of the window's check values. In the lattice design it is made of random projections, described below, folded together by another random combination. Both designs cover all of the window with one test.

The test runs in five steps.

1. *Sharing.* The sharing polynomial is $`k(Y)`$, of degree $`f`$, with $`k(0) = k`$. Party $`v`$ holds $`k(v)`$, and the sender knows all of $`k(Y)`$.
2. *Masking.* Before the challenge, the sender draws a one-time polynomial $`M(Y)`$ of degree $`f`$. It sends $`M(v)`$ to each $`v`$ over a *link* (a private encrypted channel between the two parties) and publishes the hashes of these values, one at a fixed place for each party, so that it cannot pick among several after the challenge.
3. *Challenge.* A hash of the rows and of these hashes determines $`\Phi`$. In this way the sender is bound before $`\Phi`$ is drawn.
4. *Response.* The sender publishes $`W(Y) = \Phi(k(Y)) + M(Y)`$. In the lattice design it records a hash of its rows and $`W`$ before sending them, and for that window it sends no different ones. The reason is that two builds that draw the same $`M`$ under different $`\Phi`$ give an exact equation in $`k`$, and enough such windows allow the key to be solved for. Linearity of $`\Phi`$ means that applying it to each coefficient of $`k(Y)`$ gives a polynomial of degree $`f`$ whose value at $`v`$ is $`\Phi(k(v))`$. The mask $`M(Y)`$ is of degree $`f`$ too, and adding it keeps $`W`$ at degree $`f`$. $`W(0)`$ is the claim $`\Phi(k)`$ hidden under $`M(0)`$. Designs put different conditions on the opened claim. In All keys, $`W(0)`$ must equal the combination of the published check values. In the lattice design, $`W(0)`$ is the combination of the opened projections, each of which must be small.
5. *Test.* Party $`v`$ checks that $`M(v)`$ matches its hash, rejects any $`W`$ of degree above $`f`$, uses its two values to compute $`\Phi(k(v)) + M(v)`$ and compares the sum with $`W(v)`$. If the two agree and the opened claim meets the condition of step 4, it *echoes*: it sends the rows and $`W`$ to all parties by reliable broadcast.

Reliable broadcast here means Bracha's protocol. A party that holds $`T`$ echoes or $`f + 1`$ readies sends a second message, a *ready*. It *delivers* (accepts the rows) upon holding $`T`$ readies. There is no delivery with fewer than $`T`$ echoes, and among any $`T`$ echoes at least $`f + 1`$ come from honest parties whose tests passed. With $`f + 1`$ points fixing a polynomial of degree $`f`$, a delivered $`W`$ is the true one, and $`W(0)`$ is correct. At $`N = 7`$ and $`f = 2`$ (so $`T = 5`$), delivery needs five echoes, at least three of them honest, and three points fix a polynomial of degree 2. For each sender and window a party sends one echo and one ready at most, counts the first of each kind from each peer, and writes its own to disk before they leave. One that loses them, or runs in two copies, counts among the $`f`$: two valid windows of a cheater can then be delivered, with equal values, and a vote may pass under only one.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seeds-echo-check-dark.svg">
  <img src="../../figures/seeds-echo-check.svg" width="640" alt="Seven parties, of which two may be corrupt. A false polynomial W, wrong at zero, meets the true curve at two points only, so at most two honest parties echo it, and delivery needs three.">
</picture>

**Figure 1.** Agreeing with the true polynomial in at most $`f`$ points, a false $`W`$ that is wrong at zero cannot collect the $`f + 1`$ honest echoes needed for delivery. The drawing uses $`N = 7`$ and $`f = 2`$.

It is not enough for the echo to name the rows: it must also name $`W`$. A cheating sender can always fit a false $`W`$ through the points of any $`f`$ parties, and by doing this for each such set of parties it can give each set a different false $`W`$. No honest party then fails its test. Echoes that named only the rows would all agree, and rows that have nothing to do with the key would be delivered. Naming $`W`$ splits the echoes among the false polynomials, and none gathers enough.

The test above is a proof on secret-shared data [[Boneh et al. 2019](https://eprint.iacr.org/2019/188), sections 6.3 and 7] structured as verifiable secret sharing [[Gennaro, Rabin, Rabin 1998](https://mit6875.github.io/PAPERS/GennaroRabinRabin.pdf), appendix D; [Atapoor et al. 2023](https://eprint.iacr.org/2023/992); [Shoup, Smart 2024](https://eprint.iacr.org/2023/536), section 7.1].

## All keys: a construction from hashes

The first design uses pseudorandom secret sharing [[Cramer, Damgård, Ishai 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf)]. The PRF keys are indexed by the sets of $`f`$ parties, one key to a set, and a key is held by the $`N - f`$ parties outside its set. The output of a key is multiplied by a fixed polynomial of degree $`f`$ that vanishes at the $`f`$ points of the set lacking the key, so the parties in that set can do without it. Each party adds up the terms of the keys it holds. The sums are Shamir shares of one and the same value, and no message is sent. The long-term key is the entire family of PRF keys, of which each party holds $`\binom{N-1}{f}`$. Each key is dealt by one of its holders, under a public commitment. A party uses a key only if it opens a commitment that $`T`$ parties have acknowledged and a finalized block records, so all honest holders have the same key. The keys of a dealer with too few acknowledgements are dealt again, each by $`f + 1`$ other holders.

The degree of this sharing, $`f`$, is too low, since $`f`$ corrupt parties would need only the first honest token to open the value. To raise it, each key yields $`f + 1`$ values in every view, and these are read as the coefficients of a second polynomial of degree $`f`$. The product of the two polynomials has degree $`2f = T - 1`$, the degree required for a quorum [[Benhamouda et al. 2021](https://eprint.iacr.org/2021/1223), footnote 2].

The rows follow the description above, and the check values draw their masks from the keys that also give the tokens. The test is run as described, and no private values are sent:

- In the random combination of check values that $`\Phi`$ selects, every key of the sender accounts for one summand, which any holder of that key can compute.
- The sender scales each key's vanishing polynomial so that it equals 1 at zero, multiplies it by the key's summand, and adds up the products. The outcome is a polynomial $`W`$ of degree $`f`$ that equals the combination at zero.
- The terms of the keys that party $`v`$ lacks vanish at the point of $`v`$, so $`v`$ can evaluate $`W`$ there from the keys it holds.

Alongside its rows, the sender publishes $`W`$ and signs a hash of both. A party tests rows only under that signature, since its verdict on rows that another wrote would confirm a guess of a token. No echo is used. Instead, a party whose test passes signs a hash of the rows and $`W`$, and the rows are valid once $`T`$ distinct parties have signed that hash.

Nothing here involves noise, so the seed can fail to be unique only if the hashes are broken or a signature is forged. A token is only 64 bits long, short enough that an attacker could test guesses against the digest. For this reason the digest also takes in a secret salt of 24 bytes, which travels in the vote with the token.

The construction is heavy on computation. In every view a party goes over all of its keys, both to form its rows and to test those of the other parties. A party holds 3,003 keys when there are 16 parties, 116,280 when there are 22 and 735,471 when there are 25. Accordingly, All keys is suited to small committees.

*Sparse keys* widen the range of All keys somewhat. Benhamouda et al. base them on covering designs (section 3.4). Each key has only $`f + 1`$ holders, and the much smaller family at each party still hides a polynomial of degree $`2f`$. A key can then end up with only one honest holder, so its term is trustworthy only if every holder of the key has tested it. If some holders are silent, a zero-knowledge proof over hashes acts in their stead, as proposed by [Micali and Sidney 1995](https://doi.org/10.1007/3-540-44750-4_15) for disputed pieces (section 3.4). The set-up needs such a proof too. These proofs put the machinery on rung 4b of the [assumption ladder](../ground/assumptions.md). This form is a sketch, and every step up in $`f`$ still doubles the families.<sup>[computed](../../code/calc/seeds/hash_seeds_families.py)</sup> Families between the two forms hold fewer keys than All keys and tolerate fewer silent parties.

<a id="windows-on-pair-keys"></a>
*Windows on pair keys* do without the long-term key and deal the secrets as the chain runs. Each party shares [Varve's](varve.md) pads and masks for one window after another, over links built from ML-KEM keys, and publishes its check values for the echo test. A seedless side agreement picks out the parties whose pads define the window. Votes stay at 32 bytes. The building blocks are hashes, ML-KEM and signatures, and views are unlimited in number. The drawbacks are that secrets are dealt ahead of time and that votes wait on the side agreement, whose leaders are known beforehand. Uniqueness of the value rests on what parties write down. Until a window closes, any $`f + 1`$ stored records open it. Given the recorded traffic, $`f + 1`$ of the ML-KEM keys named in a listing open each window of that listing in which some party outside the agreed set has rows. $`f + 2`$ of these keys open all of its windows.<sup>[computed](../../code/calc/variants/larger_seeds_inputs.py)</sup> We put this form forward as an idea.

## The checked split seed: a lattice key shared twice

The checked split seed builds on the split seed. Views have labels that are known in advance. To answer, a party takes the inner product of the hashed label with its key share, adds small noise, and reduces modulo a prime $`Q = PG + 1`$. Each coefficient of the answer is written as $`G\mathsf{t} + o`$, with $`o`$ below $`G`$:

- the top digit $`\mathsf{t}`$, less than $`P`$, acts as the party's token;
- the low digit $`o`$ is made public in the party's rows.

Combined, the answers of $`T`$ parties reproduce the view's value up to a small error. The seed is derived from the top digits.

In the checked split seed, a view's rows hold the low digits, a digest and a check value $`\mathsf{t}' + \Delta\mathsf{t}`$. Its mask $`\mathsf{t}'`$ is itself a top digit, read off the answer under a second, smaller lattice key, and $`\Delta`$ is a short MAC key.

The test above works only when the sender's secret is shared at degree $`f`$. Here that secret is itself a share. Resharing it makes the key a polynomial $`K(X, Y)`$ of degree $`T - 1`$ in $`X`$ and $`f`$ in $`Y`$. For party $`i`$, assigned the point $`\alpha_i`$:

- its answer is the share $`K(\alpha_i, 0)`$;
- it knows the polynomial $`K(\alpha_i, Y)`$, which reshares that share at degree $`f`$;
- it holds one point of each other party's polynomial and tests that party's rows there.

Generating such a key uses sharings of degree $`f`$ only [[Das et al. 2023](https://eprint.iacr.org/2022/1389)]. Being uniform, the key needs no range proof. An honest party that joins late, like one in [HAVSS](https://eprint.iacr.org/2019/1015), decodes its polynomial from the others, so the only sharings ever opened belong to cheating dealers. Key generation needs each party to join an attempt once, and no process to be copied or read.

Two claims, each stating that a certain vector linear in the share is short, tie the rows to the share.

- *Correct low digits.* With $`u`$ the exact inner product, the answer is $`u`$ plus noise, and $`u - o`$ is $`G\mathsf{t}`$ minus that noise. Multiplying by $`P`$ sends $`G\mathsf{t}`$ to $`-\mathsf{t}`$, as $`PG \equiv -1 \pmod Q`$. This keeps $`P(u - o)`$ small compared with $`Q`$ for any value of the hidden digit, since that digit is below $`P`$. A wrong $`o`$ makes it large.
- *Correct check values.* In the same way, $`u' - o'`$ differs from $`G\mathsf{t}'`$ by a small amount for the second key. Multiplying a check value by $`G`$ and subtracting the corresponding combination $`(u' - o') + \Delta(u - o)`$ of exact inner products and low digits gives something small. With a wrong check value, a multiple of $`G`$ is left over.

The sender proves a hidden vector short by opening, under a one-time mask, a *projection* of it: its inner product with a random vector whose entries are $`-1`$, $`0`$ and $`1`$. The result must be small [binary in [Baum, Lyubashevsky 2017](https://eprint.iacr.org/2017/759), ternary in [Lyubashevsky, Nguyen, Seiler 2021](https://eprint.iacr.org/2020/1448), Lemma 2.5]. A large coordinate in the hidden vector means that changing the random entry there moves the result a long way. Of the three possible entries at that coordinate, at most one passes.

The argument has one gap. For a coordinate near $`Q/2`$, the results for the entries $`-1`$ and $`1`$ lie about $`Q`$ apart, and modulo $`Q`$ that gap is tiny. To deal with this, the scheme reads the top digit of twice the value: doubling cancels a shift by half the modulus. This caps a cheater's chance of passing any one projection at $`1/3`$, and each claim runs enough projections to bring the chance below the target. Apart from public terms, a projection is linear in the share, as $`\Phi`$ above is. A further random combination folds them all into one $`W`$, and each party tests $`W`$ at its assigned point and echoes, as described above.

## Rounding and the anchor

A separate problem comes from rounding. A *quorum* means any $`T`$ votes of a view. The error in the value a quorum gives depends on which $`T`$ votes it contains. Because of this, when the true value is close to a multiple of $`G`$, two quorums can round to different top digits. Placing $`G`$ roughly 80 bits above the errors makes this rare but does not rule it out.

However, the low digits are public, which lets anybody total those of a quorum and check whether the sum is clear of a multiple of $`G`$.

- A clear sum is used unchanged.
- A sum that is not clear gets corrected by its difference from an *anchor*, meaning the sum of a single quorum that a finalized block of the chain names.

With $`\Gamma`$ a bound on the error of any quorum, a sum is clear if each of its coordinates lies at least $`2\Gamma`$ from a multiple of $`G`$, and the rule needs $`G \gt 4\Gamma`$. The anchor is the first quorum that the finalized chain names for the key and the window. The block names the digests of its $`T`$ sets of rows, and a party votes for the block only if it has delivered these rows and holds them.

For instance, suppose $`G = 1000`$ and the true value is $`5{,}998`$. One quorum obtains $`6{,}001`$ and reads 6 as its top digit, while another obtains $`5{,}997`$ and reads 5. Both low parts, 1 and 997, are public and close to a multiple of $`G`$. With the first quorum as anchor, the second divides the difference $`997 - 1`$ by $`G`$, rounds the result to 1 and adds it to its top digit, after which both read 6.

Under this rule, every certificate of a view produces the same value under one key, provided its rows and tokens are valid and honest noise stays within its bound. The rule also eliminates the split seed's range of disagreeing views without costing any bytes. In the checked split seed it additionally permits a smaller $`G`$. The anchor does have limitations:

- Uniqueness now relies on the safety of the chain.
- A view whose sum is not clear has no seed until the anchor is final, so leader election needs a fallback. How such a view is finalized is open.
- By delaying the anchor until after the seed is released, an attacker can pick among neighbouring values, usually two.

## Security

The arguments in this section are sketches. In the checked split seed, uniqueness of the value comes from a count over random-oracle queries. The rare views near a multiple of $`G`$ are set aside from this count, and the anchor takes care of them. The exceptions are a forged signature, a break of ML-KEM, which underlies its key and links, and a break of the PRF or of module-LWE, which the argument needs for the coins of honest noise. Tests by honest parties fix the opened projections, which bound the errors, and the MAC pins the tokens. Labels hash the final record of the key, and no window is made before that record is fixed. Otherwise a corrupt dealer could read honest low digits and choose its part of the key to put values near a multiple of $`G`$. The chain must also fix one key for each epoch, since under two keys a view has two values.

The secrecy argument needs a reduction that produces an honest party's published check data without knowing that party's key. Two facts make this possible:

- Like an ML-DSA signer, the sender applies rejection sampling. It redraws projections and masks until every opened projection falls in an inner interval on which that projection is uniform.
- The values of $`W`$ at 0 and at the points of the corrupt parties determine it.

After that, a single module-LWE step per party makes the masks of the check values uniform, and [the smoothing argument of the split seed](seeds-from-one-key.md#secrecy) hides the top digits.

Hence the core of the checked split seed relies on module-LWE in degree 256, which is rung 3 of the [ladder](../ground/assumptions.md). The checked split seed's other components, namely ML-KEM, ML-DSA signatures, a PRF and random oracles, sit on rung 1. All keys is on rung 1 throughout. Against adaptive corruption, the key must be somewhat larger and the projections more numerous ([adaptive seeds](adaptive-seeds.md)). If the attacker can query the hash in superposition, no argument we know of shows that a 24-byte digest still binds a token. One idea, unproved for these seeds, is to use 48-byte digests and a round of fresh nonces after the keys are fixed. At that point [the rules for quantum queries start afresh](../../proofs/quantum-seeds.md#1-model-and-measure).

## Costs

As a point of comparison, [Varve](varve.md), our prepared seed, keeps 32-byte votes on rung 1 but serves only the views it has prepared. Both designs here need only one long-term key for all views, and their overheads differ:

- All keys puts the burden on computation, which grows as $`\binom{N-1}{f}`$.
- The checked split seed has its core on rung 3, and it replaces the split seed's public keys with a large secret key. It also sends each checker private values meant for that checker.

## Limitations

Apart from the third, these limitations apply to both designs.

**Any $`f + 1`$ stored shares, or disks of keys, suffice to compute all seeds over the lifetime of the key.** BLS needs $`T`$ of them. [Echoes make part of this unavoidable](../../proofs/seed-bounds.md#1-echoes-with-no-proof). In any design where rows are accepted on $`T`$ echoes, where honest rows are accepted while any $`f`$ other parties are silent, where an echo depends only on the state of the party sending it and on hashes, where nothing beyond the rows is needed to pin a token, and where cheaters can produce the rows of another setup, $`f + 1`$ states fix every token. Fixing a token falls short of computing it, as BLS shows: its public keys fix each token as well. The states in the two designs on this page go further and compute it, because they hold all keys or interpolate the key. Varve has the same exposure while its table is being prepared.

**No mask may be used twice.** Two windows that share a mask reveal their tokens. To prevent this, the checked split seed hashes its published low digits into the labels from which its masks are derived, and each refresh of shares starts a new set of labels. All keys derives its masks under a label that names the set-up, the party, the window and a version, which the party draws afresh each time it makes rows and stores with them before they leave. Two sets of rows under one label with different salts would have one mask and two MAC keys, and the difference of their check values gives every token. In the checked split seed, whatever else a digest hashes is fixed by the name, the party, the window and the position. If it changed, the same masks would come under a new MAC key and show all tokens of the window. We do not know whether any refresh can keep the values of future views.

**The private values of a test in the checked split seed are exact equations in the key.** They are the values $`M(v)`$ that the sender sends over links, and they must be erased once the test is over. Those of $`f + 1`$ checkers, kept from enough windows or read later from compromised links, reveal the key. Each pad on a link serves one plaintext, also after a restart, and the two directions of a link use different pads: under one additive pad the network reads the difference of two points of the key, and with $`f`$ corrupt parties such differences can give the key. Link secrets need the same protection as shares: they last as long as the key. The secret at either end of a link decrypts its recorded traffic, unless the transport underneath adds forward secrecy. A party's long-term secret for links is also worth a stored share: it opens the ciphertexts that carry the party's points of the key, and with $`f`$ corrupt parties this gives the key.

**Neither design has a public key.** A client learns the seed from $`T`$ later votes that sign it together with its view, so that they cannot be shown for another view. Votes are also held back until the rows of their window are delivered, and labels have to be known in advance. [Votes with an attached proof](self-contained-votes.md) remove both limitations, and [one root per term](term-roots.md) fixes the public data of many views in one go.

## Approaches that fail

*A private MAC on noisy answers* would check each lattice answer directly, under a key that only the verifier holds, and would do without rows. The catch is that the check has to tolerate noise, which lets a false answer pass whenever the key lies in an interval of the cheater's choosing. A verifier that stops for good at its first refusal is left with an error $`\varepsilon`$ and needs a slack on the answer that grows as $`1/\varepsilon`$. A verifier that never stops lets the cheater find the key by bisecting on its verdicts.

*Codes in place of lattices* make each answer linear in the share up to independent noise, which their Lagrange weights do not enlarge. Sparse noise, however, is detectable by parity checks among the public answers, and the positions free of noise are exact equations in the shares. Noise of low rank fails in the same way.

*A trapdoor preimage as the proof* makes each vote a short preimage of the hashed label under the party's matrix. This would let anyone compute the party's answer from the vote and a public key with fixed noise. The trouble is that two agreeing quorums lead to equations in that noise in every view. If these equations are independent, enough views suffice to recover the shares.<sup>[measured on a toy](../../code/calc/security/attacks-seed-preimage-proof.py)</sup>

## Credits

The committee's test, a proof on secret-shared data in the form of verifiable secret sharing, is patterned on Boneh et al., Gennaro, Rabin and Rabin, Atapoor et al. and Shoup and Smart (all cited above). All keys is based on the pseudorandom secret sharing of Cramer, Damgård and Ishai, raised to quorum degree and made sparse as Benhamouda et al. do. The key of the checked split seed takes its design from Das et al. and HAVSS, and its projections from Baum and Lyubashevsky and from Lyubashevsky, Nguyen and Seiler.

Where codes replace lattices, we use the observation of [McEliece and Sarwate 1981](https://doi.org/10.1145/358746.358762) that shares of one polynomial form a Reed-Solomon codeword, a fact that brings its decoding tools into play. The simplest code, a repetition code, also appears in section 2 of [Gilbert, Robshaw and Sibert 2005](https://eprint.iacr.org/2005/237), on HB. There the exact inner product is read off from repeated noisy answers to one challenge, and the key follows by elimination. A leak related to that of the private MAC occurs in [Gennaro and Wichs 2013](https://eprint.iacr.org/2012/290): verification queries uncover a hidden check set position by position, and a bound on the number of queries is met by longer tags (section 3.2).

[Brilliant, Knight and Leveson 1989](https://doi.org/10.1109/32.41339) describes both parts of the anchor rule, but not combined: flagging a value near the threshold, and agreeing on one value before comparing (see [Koren and Krishna 2007](https://doi.org/10.1016/B978-0-12-088525-1.X5000-7), section 5.3.1).
