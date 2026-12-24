# Sealed attempts: threshold ML-DSA with an offline dealer

In *sealed attempts*, a threshold signer for ML-DSA, a machine holding the key prepares signing attempts offline, and a named set of $`T`$ parties completes them online. Its starting point is [two rounds with the stock tests](stock-two-rounds.md). That scheme runs the standard's rejection tests jointly, and this one turns them into precomputed tables. An unmodified FIPS 204 verifier accepts the signature.

An offline machine that holds the key cannot sign messages that do not yet exist, but it can prepare for them. An *attempt* pairs one nonce $`\mathbf{y}`$ with one challenge $`c`$. Once $`c`$ is public, the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ is linear in shared secrets. The same is true of everything else in the attempt except the standard's rejection tests, which are not linear. Working offline, the *dealer* of sealed attempts samples nonces before any message arrives, converts each of these tests into a small lookup table, and places everything, masked, in a public *store*. A named *signer set* of $`T`$ parties later signs any message, each party with one seed from the dealer.

In the trust model the dealer holds the key and is honest. The adversary may statically corrupt the coordinator, the store and any $`T - 1`$ parties of the signer set. The security argument, sketched below, treats ML-DSA as unforgeable when the hash $`H`$ is programmed and the adversary is limited to classical queries. It also models ExpandA as a random oracle to make the matrix uniform. It ends at key-only forgery, which [the ladder](../../security/ladder-hidden.md) places on rung 1 (the standards themselves). The remaining ingredients are a PRG, a second programmed hash $`G`$ and a secure channel for handing out the seeds.

## Coefficients that can fail a test

The key moves any coefficient by $`\beta = 196`$ or less. A test rejects a coefficient when it ends within $`\beta`$ of the edge of its range. For the nonce $`\mathbf{y}`$ that edge is $`\gamma_1`$, and for the low bits $`\mathbf{w}_0`$ of the commitment it is the end of the cell. Any coefficient that fails must have started within $`2\beta`$ of its edge. With $`\mathbf{y}`$ in hand, the dealer can tell which coefficients are at risk, and any one nonce contains few of them.

The dealer shuffles a nonce's risky coefficients into 21 *slots* and puts dummies that always pass in whichever slots are left. With probability [about 2<sup>−37</sup>](../../code/calc/variants/sealed_near.py), a nonce has more than 21 risky coefficients, and in that case the dealer throws it away and samples a new nonce.

In any slot, passing or failing is determined entirely by the shift $`(c\mathbf{s})_j`$ that the key adds. As an inner product $`\langle c, \mathbf{a}\rangle`$ with a rotated key polynomial $`\mathbf{a}`$, the shift stays within $`[-196, 196]`$, a range of 393 possible values. To accommodate them the dealer works modulo the prime $`p = 397`$, picks a random mask $`r`$, and fills a table $`\mathsf{Tab}`$ with an entry for every value of the masked shift $`v = \langle c, \mathbf{a}\rangle + r`$.

The table holds pieces of a key. A 198-bit key $`\kappa`$ releases the response, and $`\kappa`$ is the sum of one piece from every slot. At every $`v`$ where the coefficient passes, a slot's table stores that slot's piece. At the values where it fails, the table stores a random string. The result amounts to a one-time truth table ([Ishai et al., 2013](https://doi.org/10.1007/978-3-642-36594-2_34)) for an interval.

To illustrate, look at a nonce coefficient 300 below $`\gamma_1`$. To pass, it must end more than 196 below: any shift of 103 or less passes, and any of 104 or more fails. Under the mask $`r = 350`$ the failing shifts become $`v = 57`$ to $`149`$ modulo 397, and no shift maps to the four values after that. Random strings fill these entries, and the piece fills the remaining 300.

At no point online is the shift itself revealed. With $`\mathbf{a}`$ and $`r`$ shared among the parties by the dealer, each party holds a share of $`v`$ that is linear in $`c`$ and can be computed as soon as $`c`$ is known. The masked value $`v`$ is the one thing opened, and its mask hides the shift.

## Shares and state

Each secret, table entries included, is the sum of $`T`$ values that the parties expand from their seeds and a *correction* that the dealer puts in the store. The honest party's value hides the correction. That leaves the store free to be public, and the coordinator fetches what it needs from it. Accordingly, no two signer sets share a store.

Attempts carry numbers, and each party logs the last one it has opened in a record that never moves backward.

## The release verdict

As soon as $`c`$ is known, there is a masked shift $`v_j`$ for each slot $`j`$. The parties open their shares of this shift to the coordinator, who sums them and sends back a value $`v'_j`$. The coordinator may be dishonest and return a false value. The parties guard against this with a verdict that both looks up the tables at the returned values and checks those values:

```math
\sum_j \mathsf{Tab}_j[v'_j] + \sum_j \Delta_j(v_j - v'_j) .
```

In the first sum, each slot contributes its table entry at the returned value. The second follows [SPDZ's check](cover.md). The $`\Delta_j`$ in it are secret vectors that the dealer shares in advance and that are used only once, and a false $`v'_j`$ contributes a multiple of an unknown $`\Delta_j`$. This makes the verdict equal to $`\kappa`$ if all the $`v'_j`$ are correct and all slots pass, and uniform in any other case. The coordinator learns which case holds from a public digest of $`\kappa`$.

A party's share of the verdict is computed locally. The party expands its share of table entry $`v'_j`$ from its seed, and with shares dealt ahead of time, $`\Delta_jv_j`$ is linear in $`c`$.

## Signing

Once the message is known, an attempt goes through the four steps below.

1. **Opening of $`\mathbf{w}_1`$.** Each party logs the attempt as used, locks in the message and sends its share of a 32-byte key. The high bits $`\mathbf{w}_1`$ of the commitment are kept in the store, encrypted under a pad computed from this key with the hash $`G`$. Each party tests the key and ciphertext against its *tag*, which is a hash the dealer keyed with that party's seed. The parties all go on to decrypt and hash to $`c`$.
2. **Opening of the shifts.** Each party sends its shares of the 21 values $`v_j`$, one to a slot. The coordinator answers with the $`v'_j`$.
3. **Opening of the verdict.** The parties send their shares of the verdict defined above.
4. **Response.** When shown $`\kappa`$, a party checks it against a second tag from the dealer before sending its share of $`\mathbf{z}`$ modulo $`2^{20}`$. The coordinator computes the hint and verifies.

## Security

Apart from $`\mathbf{w}_1`$, the verdict and an accepted $`\mathbf{z}`$, all opened values are uniform. A false $`v'_j`$ leaves the verdict uniform, as do two honest parties whose views differ. In this way no response that fails a norm test is released. The high bits of a rejected attempt are [drawn without the key](exact-tests.md), and an accepted one is simulated from the public $`\mathbf{t}`$ by programming $`H`$. These steps outline a reduction from any forger against sealed attempts to a forger against ML-DSA proper [whose only input is the public key, with all of <b>t</b>](../../proofs/key-only.md).

The nonces that the dealer discards put a limit on how far this argument goes. If a nonce overflows the slots with probability $`\eta`$, repeating the draw multiplies the chance of any event by at most $`1/(1 - \eta)`$, or about $`e^{Q\eta}`$ for $`Q`$ attempts. With 21 slots, $`\eta`$ is [smaller than 2<sup>−36.9</sup>](../../code/calc/variants/sealed_near.py) for all but a fraction $`2^{-355}`$ of matrices, so the reduction loses less than a factor of 2 over $`2^{36}`$ attempts, with the attempts of all signer sets of the key counted together. Raising the slot count to 28 stretches this to $`2^{57}`$ but [makes the store almost a third larger](../../code/calc/variants/sealed_gate_costs.py). Both numbers fall short of the $`2^{60}`$ attempts expected of a long-term key. This makes the design suitable for keys whose lifetime is bounded. Only dealt attempts count, so the dealer keeps the cap, over all signer sets of the key. A key that also signs in another form is not treated.

A message is deemed signed once the honest parties of a signer set have all carried out step 1 on it within the same attempt. The adversary is taken to be classical, and strong unforgeability and a key that also signs in another form are outside the analysis.

The verdict cannot do without the $`\Delta_j`$ terms. Leave them out and a coordinator could return false $`v'_j`$ that put the failing slots inside their passing intervals, whereupon the tables would give $`\kappa`$ and a rejected response would be released.

## Cost and comparison

Online, an attempt reaches its verdict after three rounds and responds in a fourth, for any $`T`$; beyond its share of the response, a party [sends almost nothing](../../code/calc/variants/sealed_scalar_costs.py). Parallel attempts save rounds but drain the store faster, because every attempt opened on a message is used up.

The drawback is trust: the dealer holds the key. Withholding the key from a dealer who knows the nonces would gain nothing, because $`\mathbf{z} - \mathbf{y} = c\mathbf{s}_1`$. Sealed attempts have this in their favour: designs that need less trust send roughly as much or more. [Frazil for outside signers](outside-tables.md) and [Nunatak by three helpers](../test-opened/nunatak-wider.md) assume merely that no two of three helpers collude, and their signers send as much or more ([4.3 kB in a run](outside-tables.md#costs) of the first, beside a response share of 3.2 kB here). [Unaided Moulin](moulin-unaided.md) needs no trusted party, but it sends far more bytes, keeps persistent records and requires a setup involving every party. In [Trilithium](../published/published-stock.md), a published design, the provider does not know the key or the nonces. The same is true of the single dealer of Nunatak, a sketch that requires its dealer not to collude with any signer. Both designs are more expensive. Relative to a server that keeps the key and tallies approvals, the benefit is that the machine with the key stays offline and never receives a message.

## Limits

### One store per signer set

Each store is tied to a single signer set. If some parties are absent, signing requires a prepared set that excludes all of them. According to the [tables of covering designs](https://ljcr.dmgordon.org/cover/table.html), 13 sets of 17 cover any two absent parties out of 25, the minimum possible, while 57 cover any three, with 54 as the lower bound. The store must be that many times larger.

Here is a sketch of how to avoid this. Let $`f`$ be the number of corrupt parties. When every two signer sets have an honest party in common ($`2T - N \gt f`$), one store of Shamir shares of degree $`T - 1`$ could be used for all sets. At 17 of 25 this brings $`f`$ down from 16 to 8. The approach depends on three rules. Every reply includes a zero-sum mask, bound to the attempt, the step, the set and the message, whose pairwise terms cancel in the sum. A party keeps a single record covering all sets. The response goes out modulo $`q`$ rather than modulo $`2^{20}`$ as in step 4.

Under these rules the earlier argument goes through. Any two sets have an honest party in common, and that party opens an attempt a single time. No more than one set and one message can therefore get every honest reply. All other replies keep a mask that is never cancelled, and are uniform. For that single set and message, the tags determine one $`c`$ and, as with additive shares, nothing but sums is revealed. With $`f' \le f`$ corrupt parties, if honest members are shown different $`v'_j`$, some entry is read by at most $`\lfloor(N - f')/2\rfloor \le T - f' - 1`$ of them. Those members' shares are independent of the corrupt parties' shares and of the value, so the sum in step 3 is uniform.

The key's safety depends on the masks. If they are left out, then after one set finishes, the parties outside it are shown the same $`\kappa`$ under another message. Once the points of the finished response are subtracted, their replies expose their shares of $`\mathbf{s}_1`$. At 17 of 25, these eight parties plus the eight corrupt ones fall one short of 17, and a second attempt on another set makes up the difference. [A script](../../code/calc/variants/sealed_attempts_toy.py) runs this final step using an ideal verdict.

### Records and repeated steps

Rolling back a party's record is forbidden, also after the seed is erased, as is running any step twice or out of order. A party tests the last step of an attempt and moves it on in one atomic step before the message leaves, and a tag that fails ends the attempt. If one attempt is answered under two challenges, the key is revealed. A party therefore takes only attempt numbers that rise strictly and lie above its record for the set, and it tests and advances the record in one atomic, durable step before its first message. If the challenge stays the same, a repeated answer in step 3 returns $`\kappa`$ on attempts that failed, and rejected responses are thereby released. The state kept between steps is therefore confined to one process. Restarting voids the recorded attempts. A party keeps the message and the attempt from the request, and $`c`$ as it computed it, and never takes them again from the coordinator. Both tags cover the set and the number of the attempt. Without the number, the $`\kappa`$ of an attempt that passed, shown with its tag, would release the response of one that failed.

### Seeds and attempts are dealt once

A party will act on a seed only if it comes from the dealer, and only the first time, for a replayed seed can reset its record to the initial state. A party has no means of testing a seed against the public key, which is why an operator appoints one dealer for a key, once and for all. A party takes step 1 only on a message that its caller approved for this key and this set, and it forms $`\mu`$ from that message itself. Otherwise the coordinator collects a signature that nobody approved. Each approval names the signer set, because one that names only the message can be spent under another key for which the party holds a seed. The dealer writes no attempt in two versions while the key lives, because from two versions any reader of the store can derive polynomials of the key. A dealer that derives seeds and draws from a secret binds them to the key, the number of slots, the signer set and, for draws, the number of the attempt, or else one nonce could answer two challenges and expose the key. It never seals an old seed to a party's new key, an act that would replay the seed, and a party that loses its record discards the key of its channel, so that no old seed can come back. A set lists $`T`$ distinct members of the group, or the public corrections place the key with fewer than $`T`$ parties. The argument takes the dealer to compute without faults.

### Stopping and exhaustion

Unless parties refuse such jumps, one request for the highest-numbered attempt carries a party's record past all attempts, and from then on the set needs new seeds. Attempts can be bound to clock periods instead, though the attempts of idle periods then go unused. The key can be computed from all $`T`$ seeds of a set together, and the store's capacity is finite.

## Related work

Preparation that precedes the message is [on-line/off-line signing](../../references.md#cmtw06) (Even, Goldreich and Micali, 1989; Shamir and Tauman, 2001), and [Crutchfield et al., 2006](https://eprint.iacr.org/2005/418) gave it a threshold form. [Beaver's commodity server](../../references.md#commodity-based) is a server that prepares and afterwards keeps out of the way. [Agrawal, Stehlé and Yadav, 2022](../../references.md#asy22) sign using dealt randomness in an amount proportional to the number of signatures.

[Boyle, Gilboa and Ishai, 2019](https://eprint.iacr.org/2019/1095) build two-party interval gates on masked inputs, drawing on the tables of [TinyTable](https://eprint.iacr.org/2016/695). The most similar construction is [Beskar](https://eprint.iacr.org/2026/3023), a very nice design. For every checked coefficient it builds a masked table modulo 397, by MPC with an honest majority and no dealer, and it releases each share of $`\mathbf{z}`$ under a key that opens only on a pass. If the dealer knows the nonce, tables for its 21 slots suffice. Releasing on a true pass is [conditional disclosure](../across/conditional-release.md), a notion from [Gertner et al.](../../references.md#cds) (STOC 1998). Of the [published signers](../published/published-stock.md), TALUS screens prepared nonces according to their distance from the edges. Kao instead has an HSM run the test on the low bits online.

This design is extended by three others of ours. The [warded signer](../test-split/warded-signer.md) brings in a helper that participates online, the warden. A sketch argues that the signer stays secure if the warden is broken. The two designs could be merged: an offline warden would deal Gaussian nonces, in the way the dealer here deals nonces, and would garble, digit by digit, the one comparison it makes. [The test on one number](sealed-scalar.md) leaves the dealer with a much smaller store to keep and makes it possible to split the dealer in two. [A hint check](sealed-gate.md) puts in one more round and frees the argument from having to program the hash.
