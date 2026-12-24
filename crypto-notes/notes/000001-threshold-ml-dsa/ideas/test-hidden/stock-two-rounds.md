# Two rounds with the stock tests

Below we outline a threshold signer that runs FIPS 204's rejection tests jointly, with two rounds per attempt under an honest majority, together with a proof sketch that does not program the hash, for a form with a slightly stricter bound on hints. The design starts from [exact secret tests](exact-tests.md) and from [Moulin in two rounds](moulin-two-rounds.md#sending-the-response-with-the-test-value), where the test result is delivered with the opened value.

The stock signer (FIPS 204 without modification) repeats attempts until one passes. Each attempt pairs one nonce with one challenge $`c`$. An attempt tests 2,816 coefficients, and $`c`$ enters into each of those tests. A group holding shares of the key can open masked values after $`c`$ becomes public. A further round is needed to learn whether they passed, and the response $`\mathbf{z}`$ may be released only after that. Two published threshold designs work this way: Triptych ([Li et al., 2026](https://eprint.iacr.org/2026/3084)) and Beskar ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)). Each of them releases $`\mathbf{z}`$ under keys that open when the tests pass. Triptych needs four rounds per attempt, Beskar three.

In the present design, garbled-circuit *labels* deliver the test result together with the masked values. A label is a key that encodes one value of a hidden quantity but does not disclose which value it is. Each masked value travels with one label for every garbling party, and the signers send their shares of both. By combining these labels with tables prepared before the message, the coordinator derives the label for "no test failed". No label but that one unlocks $`\mathbf{z}`$, so $`\mathbf{z}`$ opens in the same message that carries the test. The next section shows that most coefficients cannot fail, which leaves only a few that need labels.

For the proof, the round count matters. A reduction is said to be *non-programming* if it is classical and black-box, keeps the key and does not program the hash. If the stock signer is strongly unforgeable, a non-programming reduction that programs no other oracle [cannot cover one round](../walls/rung-one-costs.md#one-round-signing) when the coordinator and one of two or more signers may be corrupt and the signers query the hash as a random oracle on fresh messages. The smallest number of rounds such a proof could cover is therefore two. Two-round majority Moulin matches this count. It differs in that it tests one scalar, signs from a distribution narrower than the stock signer's, and programs the hash in its proof. The design here retains the tests exactly as FIPS 204 specifies them, and the aim is to see whether a non-programming proof can cover them.

We work with $`T`$ of $`N`$ signers, where $`N`$ is at most 100 and $`f \lt T/2`$ of them are corrupt. Corruption is static, and the coordinator is untrusted. A message is signed once the honest signers of a set have approved it in round 1, so $`T - f`$ honest approvals suffice for a signature.

## Coefficients near the edge of the range

A coefficient whose final value lies within $`\beta = 196`$ of the edge of its range is rejected by the signer, and $`c\mathbf{s}`$ changes a coefficient by $`\beta`$ at most. Hence a coefficient of $`\mathbf{y}`$ or of the low bits $`\mathbf{w}_0`$ whose start lies more than $`2\beta`$ from its edge passes no matter which challenge is drawn. Fewer than four coefficients, on average, start within $`2\beta`$ of an edge: the two zones of a range hold $`4\beta = 784`$ values, and $`1280 \cdot 784/2^{20} + 1536 \cdot 784/523776 \approx 3.3`$. These *near coefficients* are the only ones needing a test after $`c`$ is known.

Their positions must be kept secret. A list of them, joined to a passing response, would betray the sign of $`c\mathbf{s}`$ at those positions. To that end, preprocessing flags them in shared form, and a routing network moves them into 32 *slots*, one near coefficient to a slot. Attempts that carry more than 32 flags are discarded before the message. Overflow seldom happens. Even so, the nonces that survive are conditioned on its absence. If an attempt overflows with chance $`\xi`$, $`n`$ attempts weaken the argument by a factor $`(1 - \xi)^{-n}`$. By $`n = 0.7/\xi`$ or so this loss comes to one bit, which caps how many signatures may be issued.

Each slot stores the distance $`d_j`$ from its coefficient to the edge, and to $`d_j`$ one must add the coefficient of $`c\mathbf{s}`$ at the coefficient's secret position $`i`$. In a product $`cs`$, coefficient $`i`$ is $`\sum_k \pm c_ks_{i-k}`$, which is the inner product of $`c`$ with $`s`$ reversed and rotated by $`i`$. The signs arise from the negacyclic wrap-around in the ring. In the rotated copy $`S_j`$, $`c`$ plays no part, so preprocessing computes $`S_j`$ on shares. After $`c`$ becomes public, the value under test

$`x_j = d_j + \langle c, S_j\rangle`$

is linear in the shares, and a party computes its share of it locally. The value is small enough to be represented modulo $`961 = 31^2`$, or equivalently as two digits in base 31. With base 31, each of the tables below has 31 rows. The points of a sharing, 0 among them, must differ by units in each ring, since a party at the point 31 would read $`\mathbf{s}`$ modulo 31 in its share. A sharing with more than 31 points therefore uses the Galois ring of degree 2 over $`\mathbb{Z}_{961}`$. Garbling keys are then uniform elements of this ring, and no coordinate of a label is dropped, since otherwise the corrupt parties could pick points at which they know a garbling key.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/stock-two-slots-dark.svg">
  <img src="../../figures/stock-two-slots.svg" width="640" alt="The range of one coefficient, with narrow zones at both ends. On average, fewer than four of 2,816 coefficients lie in such zones, and a routing network moves them into secret slots.">
</picture>

**Figure 1.** Near coefficients in one range, routed into secret slots. Everything else in the test happens before the message, and the slots are the only part tested after the challenge.

## The two rounds and the digit-wise test

In round 1, $`\mathbf{w}_1`$ is opened. It was rounded in secret. Each signer checks it with a MAC specific to that signer, a secret inner product that the other parties evaluate in shared form, and it answers round 2 only if this check holds.

The test happens in round 2. A slot fails if $`x_j \lt 403 = 13\cdot31`$, equivalently if its high digit in base 31 is smaller than 13. In each slot, $`x_j`$ is opened under a uniform mask, and each garbling party sends its label, which it builds from local products. At least $`f + 1`$ parties garble, so one of them is honest, and each mask and coin has parts from at least $`f + 1`$ parties. The coordinator never learns $`x_j`$. It works through the opened value digit by digit, with tables whose 31 rows correspond to the 31 values a digit can take.

As an illustration, say $`x_j = 500 = 4 + 31\cdot16`$ and the mask digits are $`z_0 = 29`$ and $`z_1 = 7`$. Another secret, $`\lambda' = 3`$, is added to the high digit to hide the carry. With it, the mask's high digit as opened is $`z_1 + \lambda' = 10`$.

1. The value that is opened equals $`500 + 29 + 31\cdot10 = 839 = 2 + 31\cdot27`$.
2. A carry from the low digits occurred if and only if the opened low digit is smaller than $`z_0`$. The lookup at low digit 2 returns this carry, $`[2 \lt 29] = 1`$, plus $`\lambda'`$. To the coordinator, the result, 4, is uniformly distributed.
3. The coordinator subtracts 4 from 27 and is left with $`23 = 16 + z_1`$, the high digit of $`x_j`$ under its mask.
4. The entry in row 23 is a key multiplied by the bit $`[(23 - z_1) \bmod 31 \lt 13] = 0`$, and a zero bit means that the slot passes. The entry is covered by a mask that disappears only in the sum over slots.

As the rows depend only on masks, they are built during preprocessing. Failing slots contribute their keys. The masks cancel in the sum over slots, and the result is a label on the number $`F`$ of failing slots. A share of $`\mathbf{z}`$ is masked by a seed that is encrypted under the label of $`F = 0`$. This way, $`\mathbf{z}`$ opens in round 2 exactly when no slot fails.

## The hint count

Still to be handled is the FIPS 204 test that rejects any attempt with more than 55 hints set. The design comes in two forms, and this test is the only thing separating them.

*Form R* does its hint count in the open, after $`\mathbf{z}`$ has opened. That way its signing matches the stock signer's, save for the rare attempts discarded for carrying more than 32 flags. The drawback is that on attempts with more than 55 hints it publishes $`\mathbf{z}`$, something no stock signer ever returns. The argument for form R deals with this by following the one for form H below, with a *wide signer* (a stock signer minus the hint count) substituted for the stock oracle. Once the hash is programmed, forging against the wide signer [reduces to key-only forgery](../../proofs/exact-rounds-steps.md#1-the-wide-signer).

*Form H*, two rounds with a bound on hints, does not open such a $`\mathbf{z}`$. It puts a count $`C`$ into the final label, and $`\mathbf{z}`$ opens only if $`F = 0`$ and $`C \le 55`$.

The count is computed in secret. A hint can be set only if the low bits lie within $`\lvert c\mathbf{t}_0\rvert`$ of an edge, and $`c\mathbf{t}_0`$ is public once $`c`$ is. Preprocessing exploits this. It fixes seven distances from each edge, and for each pair of a coefficient and a distance it prepares a shared bit recording whether the coefficient is closer to the edge than that distance. After the challenge, the signers sum over the coefficients the bit for the first fixed distance beyond $`\lvert c\mathbf{t}_0\rvert`$. Errors in this count can only go upward. That leaves form H with a bound slightly stricter than the standard's, so form H rejects some attempts that the stock signer accepts.

The bits come from $`\mathbf{w}_0`$. The hint, by contrast, depends on $`\mathbf{w}_0 - c\mathbf{s}_2`$. The two can disagree only on coefficients close to one of the fixed distances, and a second pool of 64 slots, built like the first, corrects them. The bits enter after the challenge and the corrections enter in table rows, so preprocessing tests that both read one key. Otherwise a cheater reads the two parts of $`C`$ apart, and many signatures give $`\mathbf{s}_2`$. This pool can overflow too, and its chance of overflow adds to $`\xi`$.

## Security of form H

The count is released in the clear when the norm tests all pass. When a test fails, a failing slot masks the count with a secret that belongs to that slot. As with $`F`$, the count depends only on which of a small number of wide intervals each coefficient of the response and of the low bits falls into. Because the nonce's entropy greatly exceeds what $`\mathbf{w}_1`$ and these intervals reveal, the sketch takes them to follow, averaged over $`\mathbf{A}`$, a distribution statistically close to that of uniform values, no matter which hash function is used.

The simulator exploits this: it draws uniform values, uses the stock oracle's signature in their stead when they pass, and makes $`F`$, $`C`$ and $`\mathbf{z}`$ public in the way the protocol does. No oracle is programmed and nothing is rewound. The bound ends at the unforgeability of the stock signer with $`\mathbf{t}`$ given. It takes pairwise keys from ML-KEM, and models a second hash and the PRF as random oracles apart from the standard's hash, with classical queries. The sketch thereby offers, under an honest majority, a non-programming proof for attempts of two rounds, the fewest that the [bound on such reductions](../walls/rung-one-costs.md#one-round-signing) admits.

## Rules for the preprocessing checks

Preprocessing leaves each party with shares of the sharings that preprocessing produces, and a batch's *holders* are the parties with shares of it. A share that no test constrains is *free*. Both forms may use packed sharings among all $`N`$ parties, in which one sharing holds many values, and packing alongside free shares must be handled with care. Packing shares a mask or key in two forms. A cheater can read the key when nothing ties the two together. As a guard against this, a check with a random coin ties them, reading the shares of all holders. Soundness of these checks is ensured by three rules.

### Agreement before the coin

In packed and unpacked sharings alike, a check must not reveal its coin before all holders have their shares and identical opened values. If a coordinator sends one honest signer different opened values, then that signer's share of a slot's tested value $`x_j`$ shifts, and the corrupt parties can convert the labels into valid labels of a shifted value by means of their shares of a garbling key. A failing slot can then pass, and $`\mathbf{z}`$ is opened on an attempt that failed. The countermeasure is an exchange before each coin: all holders send one another a MAC on a digest of the opened values and stop if two digests differ, and both rounds depend on this digest. Each MAC is under a pairwise key and names its sender and receiver, or the coordinator could return a holder's own MAC to it. The key is first read after the first check has passed and one more such exchange has confirmed it, and a second check covers the products with the key. Even one unresponsive holder halts a batch.

### Authenticated dealings

Masks built from bits that $`f+1`$ dealers share under both moduli convert a slot's values between the moduli $`q`$ and 961. A dealer knows the bits it contributes. If the coordinator and one cheater could [shift a dealing in transit](../../specs/moulin-majority.md#12-rules-that-no-test-enforces), as they are able to in majority Moulin's batch, a bit shifted by one would satisfy the checks for one of its two values and not the other, and the fact that it passed would reveal an honest dealer's bit. Dealt shares must therefore travel on authenticated channels, and these must be private as well.

### No cloning or reset

Cloning or resetting a signer is forbidden. A copied process or a repeated session identifier causes two challenges on one nonce, or reveals a garbling key. For the same reason a signer marks an attempt as used when it sends round 1, answers round 2 once, and drops all batches at a restart. A key serves one form of the protocol and nothing else. The identifier of a batch holds a fresh nonce from each holder. Pads and keys from pairwise keys read it, and each hash call on a garbling key names it with the attempt, slot, table, row and garbling party.

On detecting a deviation, either form aborts, and no cheater is identified. The sketch takes key generation and the shared arithmetic modulo 31 and 961 as ideal steps.

## Cost

The expense is concentrated in preprocessing. Every batch rounds all of $`\mathbf{w}`$ in secret, routes the near coefficients into slots, and garbles 31-row tables per slot and per garbling party. Form H also needs 14 shared bits per coefficient, a bit per distance for its seven distances from each edge, along with the second pool of 64 slots. Reusing attempts is impossible. Two-round majority Moulin does reuse the attempts on its lists, by shifting them late, yet a shift of that kind does not commute with secret rounding. Hence, to keep the rounds per signature few, many attempts must run in parallel.

Cheaper verdicts on the standard tests leak. Unmasked low digits give the key.<sup>[measured](../../code/calc/security/attacks-stock-two-low-digits.py)</sup> If hints are counted on $`\mathbf{w}_0`$ with a margin, the verdict depends on $`c\mathbf{s}_2`$.

## Comparison with other designs

If both forms are packed among all $`N`$ parties, the most similar design is [helped Gyre](../test-opened/gyre-helped.md) in its packed form. Like form H, it leaves the hash unprogrammed. Its test is public, so it needs no slots and no garbled tables, and it takes three rounds to sign and two to reject. [Majority Gyre](../test-opened/gyre.md) opens values under a public window and is robust after the message when the coordinator is honest, while both forms here abort.

The Yedoma designs go further. [Yedoma in fewer rounds](exact-fewer-rounds.md) combines form R's distribution with form H's non-programming reduction, in four rounds at best for a block of attempts that signs. [Yedoma in two rounds](exact-two-rounds.md) counts the hints in secret; it uses seeds and keeps the standard's distribution. The design here runs in exactly two rounds per attempt, with pairwise keys between parties in place of seeds, for up to 100 parties.

## Related work

Triptych determines beforehand which side of the range each near coefficient lies on and how close it is (their §4), then releases $`\mathbf{z}`$ under a key that opens on a pass, using four rounds per attempt. To simulate rejected attempts we rely on the statistical result of Quorus 2.0 ([Bienstock et al., 2026](https://eprint.iacr.org/2026/3044)). [Mithril](../../benchmarks/published.md#mithril) and [Pebble](../../benchmarks/published.md#pebble) each need two rounds after the message per run, based on local tests, for at most six and at most three parties respectively. Under other conditions, two further published designs also reach two rounds. THED ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)) is built on fully homomorphic encryption and is secure against passive parties. TALUS ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109)) keeps nonces away from the edges and limits the number of uses of each key.
