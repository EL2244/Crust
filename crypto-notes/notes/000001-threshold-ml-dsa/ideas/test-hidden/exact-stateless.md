# Stateless Yedoma with unique signatures

[Yedoma](yedoma.md) evaluates the tests of the standard in secret. Below, we adapt it into a stateless signer for $`3f + 1`$ parties, $`f`$ of them corrupt, which outputs exactly one signature on any given message.

A stateless signer forgets everything between requests. Nothing stops a corrupt coordinator from sending the same query to the same honest parties repeatedly, or from copying or rewinding them. Unique signatures call for two properties:

- *Determinism*: the signature is the same whichever parties take part.
- *Replay security*: a repeated query tells the coordinator nothing new.

Determinism needs hardly any change to Yedoma, whose rounding and tests are exact. For replay security, each value stays hidden until its check has passed, down to the final step of that check. A party takes part in signing only a message that its application approves, under the key identifier and the version of the rules that the request names, so a signature needs the approvals of $`f + 1`$ honest parties. The signer outputs the standard's signature on the first nonce to pass. Any second signature on that message would amount to a strong forgery against the standard signer, or to a guess at a response of that signer that was never released.

## Determinism across signing sets

Yedoma represents numbers as secret-shared bits held by the parties. It draws the nonce from a list of shared residues, opens the top three bits of each, and evaluates the standard's tests in secret.

In what follows, a *session* is one run of a few attempts, whose shared random bits come from a list of *dealers* chosen by the coordinator. Because every sum and every bound is computed exactly, a session may use different dealers, or represent a residue $`s`$ as the integer $`s + q`$, and no result changes. Only the shared values inside the circuit differ. By contrast, stateless signers built on [a binary adder](../test-opened/stateless.md#four-parties-and-a-binary-adder) round each piece separately and need a fixed grouping of the pieces.

The message need only fix two things: the residues the nonce is drawn from, and the ten-bit mask under which the low part is opened to count the hints, a count the standard bounds. If this mask were fresh in each session, repeated queries could narrow down the low part. Like the nonce, it is derived instead from residues that the message fixes. The remaining randomness is fresh in each session, and this includes the masks that hide each part of the test's verdict. Attempts run in order, and only the first to pass is released. As the message fixes the nonces, all sessions agree on which attempt this is.

## Changes for replay security

We use *view* for the set of messages a party has received so far. The [clock-free variant of Yedoma](exact-no-clock.md) keeps state, and its quorum assumes that each party remembers the one view it holds. Once the state is gone, the coordinator can query any view as many times as it wants. The stateful protocol opens some values on responses not yet checked, among them the top bits of the shared residues. Here they are opened only after a check. Three steps of the protocol need more than that.

One of them involves the verdicts of the test. The stateful protocol opens a verdict without checking it, on the grounds that a false opening only shifts the tested value and is equivalent to one query about a uniform value. Replaying gives many such queries, and a search over them recovers the value. In this design a verdict is unmasked only once its check has passed.

Another involves the dealers' proofs. A dealer proves its bits well formed with a proof that ends in one shared value, which must be zero. On a forged dealer message, a mask derived from the earlier parts of the message hides this value. Two forgeries that agree up to the last part, on the other hand, receive the same mask, and the pair of them reveal it. Here the values of all dealers are multiplied by one *blind*, a secret random factor, so that all one can learn from them is whether they are zero.

The third concerns the final step of the multiplication check, which folds many products into one claim $`XY = Z`$ on shared values. The stateful protocol opens $`X`$ and $`Y`$, each under a mask, and also opens $`Z`$. The echo restricts this to one view. A replay brings two random challenges for the same mask, which is enough to reveal $`X`$. Our protocol leaves the final step unopened. To reduce a product to a sharing of degree $`f`$, we open it under a fresh mask, as is done for an AND gate. The parties continue as follows:

1. They multiply the claim by a secret factor $`\Lambda`$ and reduce $`\Lambda X`$ before $`W = (\Lambda X)Y - \Lambda Z`$. A party that injects an error can make a false claim cancel only by guessing $`\Lambda`$.
2. Separately for each party $`v`$, they reduce $`W`$ times a blind specific to $`v`$, so that all $`v`$ learns is whether $`W`$ is zero.
3. They send their shares of this value to $`v`$ under one-time pads. Party $`v`$ reconstructs the value and accepts if it is zero.

Any $`2f + 1`$ responses are enough to complete steps 1 and 2, and any $`2f + 1`$ correct responses are enough to complete step 3. One replay tests one guess.

When all parties respond, a cheaper check that involves all of them is enough. If that check stalls or fails, the coordinator falls back to the general protocol with the folded check described above, and the only thing lost is computation. When a folded check fails, each sender [accounts for its shares](exact-no-clock.md#dealers-checks-and-accounts) and a cheating party is excluded for as long as the coordinator keeps its record.

## Security

Fresh randomness comes from PRF seeds, distributed so that at least one seed is held by none of the $`f`$ corrupt parties. Every other seed is given to the adversary. Because masks depend on the view, on every view the correct response to a degree reduction is fresh and uniform. A check passes only on a *correct* view, meaning one where every response and dealt bit up to that check is correct. On correct views, each session reveals, for a given attempt, the same top bits of the residues fixed by the message, high bits, verdicts and masked low part, plus fresh uniform values. Together these form one honest view of Yedoma. The reduction ends at the strong unforgeability of the standard signer with all of $`\mathbf{t}`$ public, for a typical matrix and every fixed hash function of the signer, and it makes at most one query per attempt to that signer. The secure computation takes a PRF and one further hash, modelled as a random oracle. A second signature on a message is a strong forgery, or else a guess at a signer response that was never released, which the bound counts separately.

## Cost and comparison

With no assumption other than the standards, the protocol is robust, stateless and unique. Its drawback is a large number of rounds, all of which come after the message. From seven parties upward, it has lower communication than the stateless signers built on adders and on [Gyre](../test-opened/stateless.md), which depend on ML-DSA's lattice problems.<sup>estimated from counts: [this form and Gyre](../../code/calc/variants/names_stateless_costs.py), [adders](../../code/calc/variants/stateless_seven_costs.py)</sup> Signers with [local nonces](stateless-local.md) need no secure computation of the nonce, and serve up to 13 parties. Their security relies on lattice problems at other parameters, and they program the hash. [Stateless Frazil](frazil-stateless.md) also programs the hash, bases uniqueness on ML-DSA's lattice problems, and exists only as a sketch. It needs tens of rounds, whereas this protocol needs many more. With 25 parties, eight of them corrupt, [the seeds](../test-opened/stateless.md#the-general-form) come to roughly a million, which restricts the protocol to around 25 parties. Finding a variant that needs fewer seeds remains an open problem.

## Application to a random beacon

When the message is known beforehand, as with the number of a Simplex view, the number of rounds is less important. The hash of the signature on that message can then serve as a consensus seed, which is how [the stateless beacon](../test-opened/stateless.md#a-random-beacon) works. All steps other than the last, which releases the response, are precomputed. Release happens only after one further approval, for example the view's certificate, and each party's vote is its contribution to the release. With correct votes the first release always verifies, whereas false votes force a search or an additional round. If votes are packed, the seed [starts to open at the first honest vote](../../proofs/exact-stateless.md#4-the-theorems). That the seed stays uniform until an honest party releases follows from the theorem, and the votes are a sketch.

## Limitations

- The key can be recovered from the stored state of any $`f + 1`$ parties.
- One incorrect computation on a replayed request counts as a corruption, as it does for [all stateless signers](../test-opened/stateless.md#limits). Two builds that disagree on some input also count as a corruption.
- Uniqueness is computational and is not checkable by a verifier. It is scoped to one key identifier, one setup and one version of the protocol rules.
- Keys are dealt by a trusted dealer that is distinct from the dealers of bits.
- The setting of [the theorem](../../proofs/exact-stateless.md#4-the-theorems) is static corruption, classical queries, and versions of the rules that admit neither sessions packed on slots nor votes. Its bounds on views are averaged over matrices, and for ExpandA that is an assumption.
- One silent or lying party is enough to force the fallback to the general protocol, and that party is not identified.
- Progress needs an honest member as coordinator, honest parties that run the version it serves, and $`2f + 1`$ honest approvals that last, under the key identifier and version that it serves. The coordinator alone is convinced by the names it finds.
- Any member can order sessions and accounts without end, so the host must bound them. With a corrupt coordinator these bounds are the only limit on the PRF term of the theorem for streams from AES.

## Credits

The protocol brings together [Yedoma](yedoma.md) and the rules of [stateless signers](../test-opened/stateless.md), whose pages acknowledge the prior work they draw on. [The proof](../../proofs/exact-stateless.md) gives the sources and related work for this protocol and for the hidden final step of its check.

See also [a variant of Frazil in tens of rounds](frazil-stateless.md).
