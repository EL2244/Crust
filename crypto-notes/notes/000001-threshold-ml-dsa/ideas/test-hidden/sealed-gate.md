# Sealed attempts with a hint check

This page extends [sealed attempts](sealed-attempts.md), where an offline dealer prepares ML-DSA signing attempts for $`T`$ parties, by checking the hint count before the response is released. After the change, the security argument ends at a stock signer and does not program the standard's hash, and [the costs of such proofs](../walls/rung-one-costs.md) explain why ending there matters.

An ML-DSA response can be rejected by either of two norm tests or by a count of *hints*. Each hint is a one-bit correction that travels in the signature and lets the verifier recover the high bits of the commitment. A *stock* signer follows FIPS 204 unmodified and rejects when more than 55 hints are needed. In sealed attempts the two norm tests run in secret, while the hint count runs in public after the response is released. This page puts the hint count before the response. The response goes out under a mask, and from it the verification equation computes the low bits, themselves under a second mask. Every party can count hints from these masked low bits.

## Background: sealed attempts

An *attempt* pairs one nonce with one challenge. In sealed attempts, each attempt is prepared offline by a dealer who knows the key, before any message exists. Having drawn the nonce $`\mathbf{y}`$, the dealer knows which coefficients of the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ fall near a bound of the norm tests. Such coefficients are each given a *slot*. A slot's *shift*, which is the matching coefficient of $`c\mathbf{s}_1`$ (of $`c\mathbf{s}_2`$ for the test on the low part), is all that decides whether it passes.

The dealer cannot know the shifts, the challenge $`c`$ being a function of the message. It encodes the two tests instead, as small tables of keys, and puts these, like the rest of its material, in a *store* that need not be trusted. When the message has arrived, $`T`$ parties open the shift of each slot under a mask, and the tables release a key only if every slot passes. The response is opened in a later step.

The hint count resists this kind of preparation. It compares $`c\mathbf{t}_0`$, which the dealer cannot know in advance, with all 1,536 coefficients of the low part of the commitment, and opening those coefficients would double the amount each party sends. That is why sealed attempts count hints last, in public, on the opened response. By then, a response that fails the count has already been revealed, even though no stock signer would output it. A proof is then left with two options: to program the standard's hash $`H`$, or to end at a wider signer that allows any number of hints.

## Masked response and masked low bits

Besides the nonce, the dealer draws two masks for each attempt: $`\mathbf{m}`$, shaped like the response with 18 bits in each coefficient, and $`\mathbf{m}'`$, shaped like the low part with 11 bits in each coefficient. It stores $`\mathbf{b} = \mathbf{A}\mathbf{m} - \mathbf{m}'`$. After the norm tests pass, the parties open the masked response $`\tilde{\mathbf{z}} = \mathbf{z} + \mathbf{m}`$. No signer sends anything further, and the verification equation gives

```math
\mathbf{A}\tilde{\mathbf{z}} - c\mathbf{t} - \mathbf{b} = \mathbf{w} - c\mathbf{s}_2 + \mathbf{m}' = 2\gamma_2\mathbf{w}_1 + \mathbf{v}, \qquad \mathbf{v} = \mathbf{r}_0 + \mathbf{m}' .
```

In this identity $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ is the commitment and $`\mathbf{w}_1`$ its high bits, while $`\mathbf{r}_0`$, the low part of $`\mathbf{w} - c\mathbf{s}_2`$, is the input to the hint count. The 11 bits of $`\mathbf{m}'`$ mean that $`\mathbf{v}`$ locates each coefficient of $`\mathbf{r}_0`$ to a window of $`2^{11} = 2{,}048`$ values.

This suffices for a conservative count, in which a coefficient counts as one that *may take a hint* if some value in its window would take one. That count never falls below the true number of hints, which guarantees that whenever it is at most 55, a stock signer would output the same response. The *hint check* releases $`\mathbf{m}`$, and with it $`\mathbf{z}`$, only in that case. Counting conservatively does nothing except reject a few attempts that the standard would accept, [about one in 87](../../code/calc/variants/sealed_gate_costs.py).

Widening a mask has a different cost on each side, which is why the two masks differ in width. On the response, a wider mask adds little traffic. On the low part, it widens every window, and the conservative count then rejects more attempts.

## Protocol

Two keys impose the order of the tests. The parties' shares of $`\tilde{\mathbf{z}}`$ and the stored $`\mathbf{b}`$ are encrypted under a pad, and the key $`\kappa_1`$, which the tables release, strips the pad away. A second key, $`\kappa_2`$, is released by the hint check, and the mask $`\mathbf{m}`$ is a hash of $`\kappa_1`$ and $`\kappa_2`$. Until both tests are over, $`\mathbf{z}`$ stays hidden.

The hint check must hold up against a dishonest coordinator. The coordinator computes $`\mathbf{v}`$ and announces it, and the parties count hints on the announced value, so a false value with fewer possible hints would release the wrong attempts. Against this, each party's share of $`\kappa_2`$ is released bound to the true $`\mathbf{v}`$ by a MAC, a secret matrix $`\Delta''`$ with nine rows.

An attempt goes through these steps.

1. **Opening of $`\mathbf{w}_1`$.** The store has $`\mathbf{w}_1`$ in encrypted form. A request specifies the message and the attempt and gives a digest of that encrypted $`\mathbf{w}_1`$. Each party marks the attempt as used and contributes its share of a 32-byte key. It checks the reply against the digest and hashes to the challenge $`c`$.
2. **Shift openings.** The 28 slots ([enough for 2<sup>57</sup> attempts](sealed-attempts.md#security)) open their shifts, each under a mask modulo 397, the least prime above the 393 possible shifts.
3. **Verdict.** Each party sends its share of one sum, the [verdict sum](sealed-scalar.md#sealing-an-attempt). The sum is $`\kappa_1`$ if the slots all pass, each opened value was true, the request carried the dealer's digest and the parties all hold the same request, and uniform in any other case.
4. **Masked response.** Each party sends its share of $`\tilde{\mathbf{z}}`$ under the pad.
5. **Hint check.** The coordinator announces $`\mathbf{v}'`$. Each party counts the coefficients of $`\mathbf{v}'`$ that may take a hint and, with a count of at most 55, sends its share of $`\kappa_2 + \Delta''(\mathbf{v} - \mathbf{v}')`$.

When the announced value is the true one, the last term drops out and the shares add up to $`\kappa_2`$; with any other value the key comes out wrong. A MAC is needed on $`\mathbf{v}'`$ alone. A party forms its share in step 5 locally, given that the true $`\mathbf{v}`$ is linear in $`c`$ and in dealt values and that the product of $`\Delta''`$ with $`\mathbf{s}_2`$ is dealt once per set. The response is not checked, and a false share spoils a signature without revealing anything.

The tables hold 397 keys each and fill most of the store. A variant uses *tables on two digits*. There, a slot opens its shift modulo $`23^2`$ as two digits, followed by a masked carry in one more round, and 46 keys suffice for its table.

## Security

The parties are grouped into named sets of $`T`$. The argument, which we sketch, permits static corruption of $`T - 1`$ of them, of the coordinator and of the store, with the offline dealer honest and holding the key. All opened values are uniform, with four exceptions: $`\mathbf{w}_1`$, the verdict, the pair $`(\tilde{\mathbf{z}}, \mathbf{v})`$ after the norm tests truly pass, and $`\mathbf{m}`$ after the conservative count is truly at most 55. An accepted attempt is a pass of the stock signing loop on the same nonce. For each attempt a reduction queries its stock signing oracle at most once, [fits masks around the answer](../test-opened/gyre-reduction.md#simulating-an-accepted-attempt-from-a-signature), and shows it if it passes the hint check. It simulates the rest of the views without the key.

The case that needs care is an attempt that passed the norm tests but failed the hint check: it has already revealed $`(\tilde{\mathbf{z}}, \mathbf{v})`$. One relation, $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, connects these values. Between them, the two masks carry more entropy than that relation fixes, enough to hide it statistically, as in [band opening](../test-opened/band-opening.md). [A lemma](../../proofs/sealed-gate.md) bounds the distance at these widths. Since the norm tests ran in secret, the masks never need to be opened early.

A message is deemed signed when the honest parties of one set have all carried out step 1 of an attempt on it. At its end the argument arrives at the unforgeability of the stock signer with $`\mathbf{t}`$ public, plus a [regularity condition on the matrix](../test-opened/gyre-reduction.md#acceptance-probability-and-oracle-calls): the standards themselves. The argument holds for any function $`H`$. With $`H`$ arbitrary, two messages may share a challenge, and the verdict sum must bind the message itself. The only hash that the argument programs is the protocol's own, $`G`$, which it programs at six points of an attempt; $`H`$ is never programmed.

## Cost and comparison

In sealed attempts, the hint check lengthens each attempt by one round. Neither the traffic a signer sends nor the size of the store grows with $`T`$, but the coordinator's traffic and the dealer's work do. Tables on two digits make the store [several times smaller](../../code/calc/variants/sealed_gate_costs.py), but add another round to each attempt.

Apart from the reduction, the hint check brings nothing that would justify its cost. The form [with one number](sealed-scalar.md) costs less on every measure, but it programs $`H`$. [The dealt wrap](../test-opened/dealt-wrap.md), a dealt design that pays one MLWE term per attempt, takes its security from ML-DSA's lattice problems and does not program $`H`$. Once its filter is applied, it [sends marginally less and draws on a much smaller store](../../code/calc/variants/dealt_wrap_costs.py). In return for the size of its store, the hint check earns a reduction to the standards themselves.

The comparison with designs that have no dealer turns on trust. [Nunatak by three helpers](../test-opened/nunatak-wider.md#nunatak-by-three-helpers) withstands one corrupt helper out of three; [Gyre with key-less helpers](../test-opened/gyre-helped.md) eight out of 25. This design cannot withstand a corrupt dealer. Two designs that trust an honest majority instead of a dealer, [helped Gyre with band opening](../test-opened/gyre-helped.md#costs) and [Nunatak with unsent bits](../test-opened/nunatak-unsent-bits.md), also reach a reduction to the standards, but their signers send far more traffic.

A [plain reduction](../walls/rung-one-costs.md) keeps the key, ends at the stock signer and does not program $`H`$. Such a reduction needs a response that [fills the stock box](../walls/rung-one-costs.md#filling-the-box). The [lower bound on a signer's bytes](../walls/signer-bytes.md) is limited to reductions that program no other oracle, and the reduction in this design programs $`G`$.

## Limitations

- The key is in the dealer's hands. A store is good for one signer set and is then spent. Anyone holding all $`T`$ seeds of a set can compute the key, as with [sealed attempts](sealed-attempts.md#limits). An online server that holds the key and counts approvals arrives on the same rung of assumptions. This design's advantage is that the dealer is offline and never sees a message.
- An attempt may be used with one challenge at most. Should step 4 be answered under two challenges $`c`$ and $`c'`$, the pad cancels and the two answers differ by $`(c - c')\mathbf{s}_1`$, from which the key can be computed directly. To prevent this, each party stores a seed, $`\mathbf{t}_0`$ and a persistent record of used attempts, which is never rolled back. A party takes a seed only once and keeps one live copy of its record. The state of an open attempt lives in the memory of one process and is never stored or copied. A restart closes whatever attempts are open. A party will take an attempt number only if it lies strictly above its record for that set, and it advances the record with one durable write before it replies. In later steps it loads the message, the attempt, the digest, $`\mathbf{w}_1`$ and $`c`$ from the state it stored, never from the coordinator.
- A party takes step 1 only on a message that its caller approved for this key and this set. Otherwise the coordinator collects a signature that nobody approved.
- [Seeds and attempts are dealt once](sealed-attempts.md#seeds-and-attempts-are-dealt-once), following the same rules as sealed attempts, and a breach of those rules leaks the key. A set also lists $`T`$ distinct members of the group, and the seed of each member is sent to a channel key that the member made itself. If a set fell short of this, the public corrections would place the key with fewer than $`T`$ parties. The name of a set includes the public key, a digest of $`\mathbf{t}_0`$, the parameters, the form, the dealer, the list and a fresh identifier, and it is enclosed in the signed ciphertext of the seed. Each stream, and each input of $`G`$ apart from that digest, encodes its use and the name, and the number of the attempt if it serves one. A party takes a given name only once and keeps it on record after the set has ended. Should it lose its records, it discards its channel key so that no old seed can come back.
- A key serves one parameter set and one form of tables, and it signs in no other way. $`G`$ is kept apart from $`H`$ by domain separation.
- Steps 2, 3 and 5 are taken in this order and never repeated: a party tests the last step of the attempt and moves it on in the act that sends. A second answer to step 3 releases $`\kappa_1`$ on an attempt that failed the norm tests, as [in sealed attempts](sealed-attempts.md#records-and-repeated-steps), and a repeat of step 2 that sets a party back to before step 3 has the same effect. If step 5 is answered twice, the long-term matrix $`\Delta''`$ leaks along one direction, which opens the hint check on another attempt. With tables on two digits, the carry step is not repeated either, and it runs on the same list of shifts as step 3. If either rule is broken, the rate of releases reveals the key. Each party works out the digits itself and tests the range of each value, and in both forms of tables it counts the values of each list. On top of this, the verdict sum holds a MAC term on each carry. If these are missing, failed attempts are opened. The mask on a carry is newly drawn for each slot of each attempt. If a mask were reused, the carries would point to a slot whose coefficient lies near a bound.
- The inputs to the hint check are integers. If no range test is made, values shifted by $`q`$ pass the MAC and lower the count. The count is also lowered by a false $`\mathbf{t}_0`$, and to prevent this each party compares $`\mathbf{t}_0`$ with a digest contained in the name of its set.
- Counting falls to the dealer. Any nonce with more coefficients near a bound than there are slots is thrown away, and this adds a factor to the bound. The factor is small only up to a fixed number of attempts, which is why the dealer keeps a persistent count spanning all sets of a key and stops dealing at that number ($`2^{57}`$ attempts at 28 slots).
- The argument stops at an idealized stock signer that reveals $`\mathbf{t}_0`$ and draws uniform nonces, with statistical terms averaged over matrices, [as for Gyre](../test-opened/gyre-reduction.md#from-the-game-to-fips-204). Its scope is classical queries.
- The distribution of signatures is not exactly that of a stock signer. The conservative count turns away a small share of stock passes (the ones with many hints), and this pulls the signature distribution slightly away from the standard's.
- Anyone on the path, coordinator and store included, can abort a set, and the culprit is not identified.

## Related work

This design shares the related work listed for [sealed attempts](sealed-attempts.md#related-work). [Gyre's filter](../test-opened/gyre-reduction.md#the-acceptance-condition) is a public count on masked low bits, and a conservative one. With masked signers, the same equation shows the low part to be public after the response is opened ([Azouaoui et al., 2022](https://eprint.iacr.org/2022/1406), section 3.2). Our design masks both sides, with one mask on the response and another on the low part, and after the secret norm tests these masks hide by entropy. A MAC is added on the low part only.

[Two rounds with the stock tests](stock-two-rounds.md#the-hint-count) uses a second pool of slots to bound the hints in secret. From that design we copy the opening of shifts in two digits with a masked carry, which in turn draws on [Li and Liu, 2024](https://eprint.iacr.org/2023/1584) and [Ball, Malkin and Rosulek, 2016](https://eprint.iacr.org/2016/969).

Published threshold schemes do something else with rejected attempts:

- [*Quorus 2.0*](../../references.md#quorus-2) proves that rejected attempts can be simulated statistically, and [Devevey et al., 2023](https://eprint.iacr.org/2023/245) (section 4.1) carry out such a simulation for nonces with more min-entropy than the commitment.
- [*Quorus*](../../references.md#quorus) and [*Beskar*](../../references.md#beskar) (the latter by its authors' account) add a small error to $`\mathbf{A}\mathbf{y}`$, which brings the high bits of rejected attempts under MLWE, and count hints in the clear after $`\mathbf{z}`$ has been opened.
- [*THED*](../../references.md#thed) is another that reports testing hints in the clear.
- [*SHIELD*](../../references.md#shield) (section 4.2.2) counts hints in secret, using garbled circuits.
