# Exact public rejection tests for three parties

We describe a threshold signer for three parties, any one of whom may be corrupt, that runs the rejection tests of the FIPS 204 signer in public. If no party deviates or aborts, the distribution of its signatures is exactly that of the standard signer. It modifies [Nunatak with unsent bits](nunatak-unsent-bits.md), and we assume the reader knows that design as well as [exact tests](../test-hidden/exact-tests.md). Below it is named *the standard's tests on cells*.

The ML-DSA signer draws a nonce, computes a response and keeps the response only if a few tests pass. A group that reproduces the standard's distribution exactly has to decide every one of these tests to the last unit. It must also conceal the side on which a refused value left its range, since that side depends on the secret. Both goals can be met with secret comparisons. This design makes the tests public instead. The parties begin by opening just the high bits of each tested value. They open more bits only for coefficients whose test remains undecided, going down to the last bit if need be.

## Setting

Any two of the three parties can approve a signature. The adversary corrupts at most one party, statically, and controls the network. All three parties need to be online. The verifier is unmodified FIPS 204 at ML-DSA-65, under a single key generated jointly by the three parties. The signature distribution and the machinery that computes it both rely on the standards themselves: the FIPS 204 signer with a typical matrix, together with ML-KEM, a PRF, a generator, a hash and two random oracles that are never programmed.

## Replicated pieces, cells and arcs

The construction reuses the tools of Nunatak with unsent bits, a design for the same three parties.

Each value is split into three *pieces* whose sum is the value. A party holds two of the pieces and lacks the third, which gives every piece two *holders*.

For a public test of a value, each party receives only the high bits of the piece it lacks. Those high bits pin the piece down to an interval, which is its *cell*. The low bits, left unsent, work as a mask. Each piece is first shifted by a public *offset*, which makes these bits uniform and independent of the piece. No party chooses the offsets: they are a hash of three strings, one from each piece, which open together with the high part of the commitment. Adding the three cells confines the value to an interval on the circle modulo $`q`$, its *arc*. For most coefficients the arc lies entirely on one side of the test's bound, which decides the test while the value stays hidden.

Although unsent bits has low traffic, its signatures differ measurably from the standard's distribution. The difference has three causes:

1. The response wraps modulo $`q`$, and the nonce accordingly ranges over $`q/8`$ values, slightly fewer than the $`2^{20}`$ of the standard's range. The nonce therefore misses both ends of that range.
2. Opening the high part of the commitment involves the parties adding their pieces in binary adders and rounding. Because these adders drop low digits, the tests must leave a margin for the error.
3. As the last six bits of a value in doubt are never opened, any test in doubt counts as a failure.

The three changes that follow remove these causes one at a time, in the order given above.

## Three changes

### Opening the response modulo $`2^{20}`$

The nonce is taken as a sum of three pieces modulo $`2^{20}`$, a modulus equal to the size of the standard's range. With this choice, $`\mathbf{y} + c\mathbf{s}_1`$ modulo $`2^{20}`$ is uniform for every key. Reduction modulo $`2^{20}`$ joins the two ends of the range into a circle. The 393 residues that the standard rejects lie in a single arc around the join, so a rejected value does not reveal on which side it left the range.

However, the commitment needs $`\mathbf{Ay}`$ modulo $`q`$. Over the integers, the three pieces add up to the nonce plus a multiple of $`2^{20}`$, called the *carry*. Using the nonce modulo $`q`$ requires the parties to subtract the carry as a residue modulo $`q`$. One party adds the two pieces it holds and enters the carry of this addition itself. The carry of the second addition is converted into such a residue, a step termed *lifting*. This carry is opened under a two-bit mask, with one bit known to a single party and the other known to the remaining two. That single party additionally inputs its mask bit as a residue modulo $`q`$, at a cost of 23 bits, and from this the residue of the carry can be computed.

### An exact digit for the low part

The commitment $`\mathbf{w}`$ is split into a high part $`\mathbf{w}_1`$, which is opened and hashed, and a low part, which the tests bound. After multiplication by 16, the low part covers all of $`\mathbb{Z}_q`$, though only in steps of 16. The gaps between the steps are filled by a hidden digit $`u \in [0, 16)`$. The digit is itself a sum of pieces modulo 16, whose carry is lifted in the same way. It is never opened on its own: a digit shown next to the tested value would reveal whether that value has wrapped modulo $`q`$.

Each value of $`\mathbf{w}_1`$ now occurs together with each residue exactly once. (The digit can move $`\mathbf{w}_1`$ by one at an end of the range, where the standard's test fails in any case.) It follows that, for a uniform $`\mathbf{w}`$ and a uniform digit, the tested value is uniform conditioned on $`\mathbf{w}_1`$, and it remains so after the shift by $`16c\mathbf{s}_2`$ that signing introduces. With no structure left to preserve, a full adder over all 23 bits rounds without error, which removes the need for the margin that the second cause required.

### Opening the band in steps

A coefficient is *in doubt* if its arc includes a test bound or the point from which a hint is needed. Together, the coefficients in doubt make up the *band*. After the first cells, the *first band* consists of a small fraction of all coefficients. The parties send four extra bits for these coefficients only, narrowing their arcs so that many fewer remain in doubt. One more step reduces them to a handful, which are opened in full. There is no need for a cap, and a coefficient being in doubt is never treated as a failure.

## A signing attempt

Every piece has two holders. One of them sends values of the piece to the party without it, while the other *vouches* for those values by sending a MAC on them. In this way every party sends one piece and vouches for one.

1. A party takes a message for one batch, and only if its own application approves it or both other parties have sent it a MAC of approval for that message and batch. It marks the attempt as used in the act in which it forms its messages of this step. The sender transmits its piece of $`\mathbf{w}_1`$, its string for the offsets and its MAC on both under a pad whose key is supplied by the second holder, which also sends its own MAC on them, under a pad from the sender. Should the two holders have received different messages, the pad fails to match and the piece remains closed.
2. Every party computes the challenge independently. The pad of step 1 and all later MACs depend on the message digest; otherwise one piece could show cells under two challenges $`c`$ and $`c'`$, whose overlap reads $`(c - c')\mathbf{s}_1`$.
3. The widest cells come next, and then the steps on the band. Each of these steps involves two MACs on the same cells. One holder sends the cells with the first, and the other holder sends the second. Before each of these steps and before the release, a party tests both MACs of the step before it, step 1 included, reads the values only then, and erases the attempt if one MAC fails. It also erases the attempt once an arc fails or more than 55 decided coefficients need a hint. Each MAC is made under the pair key of its two parties and computed over a running digest of the key's name, the attempt, the message digest, the party that will output and the values of all three pieces so far, and also over the step and the names of both its parties. Otherwise a MAC that a party made could return to it passed off as its peer's, and the adversary could pick the band or bring about a false pass. With these MACs the band is always derived from true values, and no check is deferred until the end.
4. When all arcs pass and no more than 55 coefficients need a hint, the attempt is *released*, meaning that one party receives the remaining bits of the response, again with both MACs, and outputs the signature if they hold.

A party answers each step of an attempt once, in order, on the values in its own memory, and a restart drops all attempts. It keeps with each attempt the name of the key whose matrix the batch read, and no message can name another key for it.

Attempts draw on material that is prepared in batches, before the message, through [pseudorandom secret sharing from seeds](../../proofs/seed-engine.md). The check of a batch tests every input of the party that adds two pieces: its carries and products, that each residue equals the bits that it stands for, and that the bits it enters for the rounding give a number below $`q`$. Without the last test this party can move $`\mathbf{w}_1`$ at values that can pass. Key generation is one such batch. A party publishes the key only after MACs from both others that they have stored it, and others take it only on reports of all three.

## Security

A released attempt is easy to simulate. By design, and in all runs of a toy model, an attempt is released if and only if one pass of the signing loop in the standard, run on the same nonce, ends in a signature, in which case both show the same triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$.<sup>[measured on a model](../../code/calc/variants/exact_cells_toy.py)</sup> All a simulator needs for an accepted view is one call to a stock signer, and it samples a fresh hidden digit $`u`$.

A rejected attempt opens cells, and the opened contents must leave the secret vector hidden. The condition is that the unopened bits outnumber the bits of the vector they hide, as it was for unsent bits. A vector in $`R_q^6`$ has 6 times 256 coefficients modulo $`q`$, about 35,326 bits. The widest cells hold back 16 bits of each of the 1,280 coefficients of the response and 18 bits of each of the 1,536 coefficients of the low part, and four of those 18 belong to the digit. That makes $`16 \cdot 1280 + 14 \cdot 1536 = 41{,}984`$ bits. With each step on the band opening a few bits in a few coefficients, the surplus erodes slowly. In [band opening](band-opening.md), a surplus of this kind brings the real and simulated views statistically close, and the present argument is a sketch modelled on that one. It reduces to a stock forgery any forgery on a message that no honest party approved, up to a statistical term for that closeness and the terms for the preprocessing and the symmetric primitives. The reduction holds for every signing hash and assumes that no memory is copied, and the stock forgery and the statistical term count once for each run of key generation. With nobody corrupt, it also covers a message that only one party approved, at a factor 3 for guessing that party.

The statistical term comes with two conditions. It is an average over matrices $`\mathbf{A}`$, and this brings in a premise for ExpandA as the standard defines it. The other condition is that the band be opened over several steps: in [the model](../../code/calc/variants/exact_cells_toy.py) the first band holds about 240 coefficients of the response and 184 of the low part. Opened in one step, it would consume about $`240 \cdot 16 + 184 \cdot 14 \approx 6{,}400`$ bits out of a surplus of 6,658, nearly all of it. Larger bands would consume all of it, so the count would bound nothing.

[A lower bound](../walls/rung-one-costs.md#statistical-closeness-to-the-standard-signer) puts public tests no closer than $`2^{-11.5}`$ to the standard's distribution when their pass rate is 0.13 or higher, unless some attempts show a triple that no stock signer gives. Its hypotheses concern masks on at least nine integers, hidden from the test, and opened values that take any one value with probability at most $`8/q`$. Here, wherever a coefficient is still in doubt, its mask is opened with none of it kept hidden. The digit $`u`$ is no part of this mask. Hence that bound does not apply.

## Cost and comparison

The construction's tests are public, nothing is compared in secret, and the output matches the standard's distribution exactly. It sends more bytes than unsent bits, and the gap widens when no outside coordinator can aggregate the parties' messages for a batch.

[Yedoma](../test-hidden/yedoma.md) evaluates the standard's tests in secret, and its distribution differs very little from the standard's but is not equal to it. If one party is corrupt, the present construction wins on exactness. If two are corrupt, a party is missing many pieces, leaving masks but no cells to open, and [a rough count](../../code/calc/variants/exact_cells_costs.py) suggests that Yedoma's secret tests cost less.

## Variants

- Four concurrent attempts spend more bytes to save rounds after the message. They run as an ordered set, one set at a time on a message and the same at all parties. A party releases an attempt only after it has closed all earlier ones of the set, and then closes the later ones. Otherwise the first release to arrive would favour values far from the bounds.
- Two steps on the band, not three, save rounds but put real and simulated views further apart.
- Three servers can carry out the construction for any group, acting on the approvals of $`T`$ signers. A server takes a message for a batch only on MACs from $`T`$ distinct signers of the list fixed with the key, and a signer stores the public key only on MACs from all three servers. Two servers hold the key.
- The key can lie with four or five parties, in one piece for each, so that every party lacks one piece. Three distinct parties sign, and the digest under the MACs names them. Among five the batch fixes the three in advance, since two sets of three may share only the corrupt party and would then use one attempt under two challenges. Two parties still hold the key. This is a sketch.
- A version for two signers needs no third party. Its key is dealt, and its preprocessing would rest on assumptions on rung 4a of [our ranking](../ground/assumptions.md).

## Limitations

- Any two of the three parties jointly hold all three pieces, and with them the key. The key can also be computed from two challenges on one attempt, as happens after a copy of memory, and from attempts used under a key other than the one for their batch: an attempt made under another matrix $`\mathbf{A}'`$ reveals $`c(\mathbf{A}' - \mathbf{A})\mathbf{s}_1`$ wherever a coefficient is opened in full on a pass. The seeds rebuild the pieces of the key and old nonces, so a later read of two disks gives all of them.
- All three parties must remain online, and an attempt can be stopped by anyone on the network between them. The protocol offers no identifiable abort, and it has no repair for a party that loses its pieces, after which the key never signs again.
- A corrupt party can bias signatures and keys by choosing when to abort. It gets to see the challenge and the high bits of $`\mathbf{z}`$ before a release, and the public key before storage.
- Approval is granted a batch at a time, and several signatures on the approved message can come out of one approval.
- Corruption is static, the machinery has classical oracles, and $`\mathbf{t}_0`$ is public.

## Related work

- [Unsent bits](nunatak-unsent-bits.md) is the design that this one modifies; its signatures can be distinguished from a single signer's. [The dealt band](dealt-band.md) is a related design with an honest dealer: it opens two bands in turn, and the dealer needs no key but could read it from one signature.
- Lemma 6 of [SUCRE](../../references.md#sucre) states that the response modulo $`2\gamma_1 = 2^{20}`$ is uniform, and passes exactly when the response does. Its authors report that SUCRE tests it in the clear on one masked device, under a shuffle and a new rounding assumption.
- Drawing further bits only while a rejection test is undecided, to obtain an exact sample, appears in [Brassard, Devroye and Gravel](../../references.md#bdg16), whose parties are honest and hide nothing.
- A value sent by one holder and confirmed by a hash from the other appears in [Mohassel, Rosulek and Zhang](../../references.md#mrz15) and in [SWIFT](../../references.md#swift). A party that adds its two pieces before a binary adder is the passive-security form of [ABY3](../../references.md#aby3). Lifting a carry and subtracting it follows [edaBits](../../references.md#edabits).
- [Trilithium](../published/published-stock.md) also keeps the signer unmodified, with two signers and a helper. The authors of [Quorus 2.0](../../references.md#quorus-2) report that it reaches the same distribution under an honest majority of any size, in four online rounds (per attempt, by our reading) after fewer than 20 rounds before the message.
