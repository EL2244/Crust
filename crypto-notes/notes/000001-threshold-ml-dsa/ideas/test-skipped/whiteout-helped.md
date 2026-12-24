# Helped Whiteout

In Helped Whiteout, $`T`$ of $`N`$ signers, named in advance, can sign with a key that has a leakage cap, and the key lasts for about as many signatures as it does when all $`N`$ sign. No MPC is used. The design extends [flooding](flooding.md) and [Flurry](flurry.md).

Whiteout and [Flurry](flurry.md) sign under a *capped* key. Each signature leaks a little information about the secret, and flooding, wide noise in the nonce, keeps those leaks small. The holders tally the leaks against a budget and retire the key when that budget is exhausted. In all that follows, $`N`$ parties hold shares of the key, $`T`$ of them sign, and as many as $`f`$ may be corrupt. The principal case is $`f = T - 1`$: all signers except one are corrupt.

A capped key lasts long when all $`N`$ holders sign and runs out quickly when only $`T`$ do. The difference has two causes. First, a corrupt signer knows the noise it added and can subtract it, so the honest signers' noise is all that hides the key. Second, the honest parties must split one budget among themselves.

A holder can contribute noise without being online when the message arrives. It can draw its piece of the nonce early, publish the piece's image, and distribute the piece among a named set of signers in the form of *pads*, each computable by only one of those signers. In this way every nonce holds noise from all of its makers, possibly all $`N`$ holders, with $`T`$ of them answering. The resulting signer is *helped Whiteout*.

## Distributing nonce pieces as pads

The idea can be seen at 2 of 3, with signers 1 and 2 and with party 3 as the *helper*. Prior to any message, party 3 draws its pieces $`\mathbf{y}^{(3)}`$ and $`\mathbf{y}'^{(3)}`$ and publishes their image as its contribution to the joint commitment. Next, it divides $`\mathbf{y}^{(3)}`$ into pads. Pad $`\mathbf{p}_i`$ is derived by hashing the key that party 3 shares with signer $`i`$, and no party besides those two can compute it. Party 3 publishes one more value, the correction $`\pmb{\delta} = \mathbf{y}^{(3)} - \mathbf{p}_1 - \mathbf{p}_2`$.

During signing, each signer adds its pad to its response and the coordinator adds $`\pmb{\delta}`$. All of $`\mathbf{y}^{(3)}`$ then ends up in the sum. No part of the piece stays with party 3, which may be offline.

If signer 2 is corrupt, it knows $`\mathbf{p}_2`$ but not $`\mathbf{p}_1`$, and so the part $`c\mathbf{s}_1`$ of signer 1's response reaches it hidden under $`\mathbf{y}^{(1)} + \mathbf{y}^{(3)}`$ instead of under $`\mathbf{y}^{(1)}`$ alone.

In the general case, the parties prepare a *batch* of several dozen nonces for one named set of signers. The *makers* of a batch are the $`m`$ holders who draw pieces for it, that is, its signers and their helpers. The value $`m`$ is fixed along with the key and obeys $`m > (N + f)/2`$, and the next section gives the reason. When all $`N`$ holders are makers, the $`f`$ corrupt parties know the pieces they drew, but the $`N - f`$ honest pieces go on hiding the key, so $`(N - f)/N`$ of the noise stays hidden. At 13 of 25 with $`f = 12`$ the result is 13 parts in 25. If the signers are the only ones to contribute noise, the figure is one part in 13.

Shorter responses than in Whiteout are also possible. The coordinator needs their sum $`\mathbf{z}`$ and nothing more. That sum lies in a known range, so it need be correct only modulo some number above that range. A response shrinks from 3,680 bytes to 3,200 when $`\mathbf{s}_1`$ is shared modulo the prime $`2^{20} - 3`$. This saving is available to Whiteout and Flurry.

## Accounting for the budget

Following Whiteout, a session with challenge $`c`$ incurs a *charge* $`\lvert c(\zeta) \rvert^2`$ at each of 128 roots $`\zeta`$. Every party maintains a *ledger* on disk, holding the sum of charges at each root together with the list of batches that are still open. Processing a batch involves five steps, of which the first two run once and precede any message, the next two run for each session, and the last ends the batch:

1. Hello: each party sends its ledger and a fresh random string.
2. Deal: the coordinator sends a request that names the makers and signers, lists each maker's string and includes a single merged ledger. Each party checks that its string stands at its place and that this ledger is no smaller than its own, gives up the string, reserves the worst-case charge for the batch, refuses if the sum would exceed the budget, and records this on disk before it sends anything. Helpers send images, corrections and, per signer, a *tag* (a MAC under their pair key) showing that they took part. Signers commit to pieces of their own.
3. Reveal: a signer holding every helper's tag and approving the message binds its nonce to this one request and opens its commitment.
4. Answer: the signer tests all openings of the bound request, forms $`\mathbf{w}`$, steers it and computes $`c`$ itself, and gives up the nonce. If the charge of $`c`$ is within the worst case that was reserved, it sends its response with pads and masks added.
5. Close: at each signer, the process that dealt erases what remains and sends, under a tag for each holder, a *report*, which is the sum of the charges it answered plus the worst charge for every nonce that it opened and that ran into a false opening or got no Answer. Afterwards, every party replaces the reserve with the largest of $`f + 1`$ reports from the signer set that its ledger lists for the batch.

To merge ledgers, the largest sum is taken at each root and the union of the open batches is formed. In this way the count passes from one batch to the next through any party that dealt both.

Each pair of sets of $`m`$ makers overlaps in at least $`2m - N`$ parties. Because $`m > (N + f)/2`$, this number is greater than $`f`$, and hence any two batches have an honest maker in common. Line up the batches that all their honest makers dealt. The count holds provided that each batch shares with the one before it an honest maker whose disk moved only forward from its own Deal of the first to its own Deal of the second. This condition, the *premise on disks*, means that one steady disk carries the count, without any party dividing the budget.

Not knowing which parties are corrupt, an operator needs a simpler rule. Among the shared parties, $`f`$ may be corrupt and one must stay steady; the other $`g = 2m - N - f - 1`$ may roll back. For the entire lifetime of a key, all its operators keep the same one of the following two rules:

- designate $`g`$ disks beforehand and never allow any other disk to move back; or
- take turns over their own links, so that at any moment at most $`g`$ parties are recovering from a restore (a party is recovering until every maker has dealt a batch listing a Hello string that the party drew after the restore), provided that no older process or stale copy deals ([the argument](../../proofs/whiteout-helped.md#2-model-and-theorem); [the operators' steps](../../proofs/whiteout-helped.md#4-the-operator-and-the-coordinator) are a sketch).

For 17 of 25, with $`f = 16`$ and all 25 parties acting as makers, $`g`$ equals eight. Whichever rule is used, every write has to replace exactly the state its process last saw, as a single atomic step that compares the whole state.

## Protocol rules

Every rule below blocks an attack that would otherwise reveal the key.

- The largest report is taken. A corrupt signer may report too little, and it may also report too much, which costs no more than the reserve. However, a single corrupt party beyond $`f`$ is enough to make all $`f + 1`$ reports zero, after which sessions go uncharged, and enough such sessions reveal the key, even with fewer than $`T`$ corrupt.
- Each nonce retains its helpers. A party rejects any request that does not list exactly $`m`$ makers with $`T`$ or more signers among them, and the helpers' pieces of a given nonce are used in one session only. Otherwise the key could be hidden by a single piece, or all signers could be corrupt and strip a helper's pads. A helper derives its piece from its own key and the request, since one that redraws each time a request is repeated exposes its piece over time.
- The memory of a process is never copied or resumed, and coins never repeat; the proof's model covers neither. Together with $`f`$ corrupt signers, a copy made after Hello can close immediately, so that the original can sign without being charged. With a copied token, $`T - 1`$ corrupt signers obtain the key. The closing copy reports an unused batch, which makes the largest of the $`f + 1`$ reports zero. After subtracting the masks that the other signers know, two answers on one token differ by the share times a known multiple of $`c - c'`$ (both steps a sketch). Along with $`f`$ corrupt signers, a single restore that brings back Hello's seed also loses the count at all holders. Any stale copy of a disk that can still deal counts against $`g`$ at each later batch, so such copies add up over the life of the key. Shares and backups of a spent key must be erased.

## Security

The security argument mirrors Flurry's. Since the signer set includes an honest party whose pads the other parties cannot compute, every helper's correction appears uniform. Taken together, the corrections and responses disclose nothing beyond one sum, namely $`c\mathbf{s}_1`$ under the pieces of all honest makers. Hence a single noisy copy of the key suffices to answer every session. The count holds the leakage beneath the cap.

While the count holds, unforgeability reduces to MLWE, MSIS and SelfTargetMSIS at the ML-DSA-65 parameters, the lattice problems that underlie ML-DSA's security proof. For a longer lifetime, it depends on MLWE at other widths. In both cases the hashes are modelled as random oracles queried classically, a dealer supplies the shares and the pairwise keys, and corruption is assumed to be static. Under quantum queries there is [a bound with larger terms](../../proofs/whiteout-helped.md#2-model-and-theorem), restricted to the ML-DSA-65 parameters. The output is a standard ML-DSA-65 signature. The Gaussian $`\mathbf{z}`$ inside it shows that a group signed. Each signature implies that the message was approved by all honest signers of one set. Using Flurry's key generation instead of the dealer is [a sketch](../../proofs/whiteout-helped.md#1-the-protocol).

## Limitations

As many as $`N - T`$ holders can be offline at the moment the message arrives. The trade-off is that each batch is bound to a fixed signer set and the key has a finite lifetime.

- Each batch is usable by one named set only, and terminates as soon as any of its signers drops out. The group holds $`\lceil N/(N - T) \rceil`$ batches so that signing continues after a single crash. Continuing through any $`N - T`$ crashes would require a batch for every set.
- A single cheating maker halts a batch and remains unidentified. With $`m = N`$, losing one holder blocks every new batch.
- By claiming a full ledger, the coordinator can end the key single-handedly. A single maker presenting a false ledger at Hello can do the same, unless $`m \lt N`$ and the coordinator maintains an independent count.
- At $`f = T - 1`$ all signers must report, and a batch that one party has not settled returns to all through the merged ledger and is charged again. When a signer's report is missing or inflated, that signer's batch costs many times its number of sessions. With one cheating signer in each batch, the budget is used up quickly.
- Pair keys and a party's own key have the same lifetime as the signing key. A helper derives its pieces from its own key and the public request, so reading its disk at a later time opens every piece it contributed as a helper. From the start, such a party is counted among the $`f`$.

When $`N \ge 2f + 1`$, [helped Moulin](../test-hidden/moulin-helped.md) covers the same setting without a cap, at a much higher cost in bytes. Helped Whiteout is aimed mainly at $`f = T - 1`$, for example 16 of 25 parties corrupt. Here $`N \lt 2f + 1`$, which rules out helped Moulin, whereas helped Whiteout continues to let holders be offline at message arrival, at a few kilobytes per signature.

## Related work

The session follows [threshold Raccoon](https://eprint.iacr.org/2024/184), in the formulation of [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033). Each session is treated as one hint about the key, as defined by [Kim et al., 2023](https://eprint.iacr.org/2023/623).

[TALUS](../published/published-stock.md) (section 7.3) similarly aggregates nonce pieces from a larger committee and ties every nonce to one named quorum. Its enclave-free profile requires $`2T - 1`$ parties plus an MPC to handle carries, and retires a key after roughly $`2^{14}`$ attempts (section 8.3).

The pads are the hand-off used in [helped Gyre](../test-opened/gyre-helped.md#resharing-to-the-signers), following [Gordon, Starin and Yerukhimovich, 2021](https://eprint.iacr.org/2021/303). Keeping counters at peers, so that a rollback by one party does not lose them, is taken from [ROTE](https://eprint.iacr.org/2017/048). [Passelègue and Stehlé, 2024](https://eprint.iacr.org/2024/1984) has a keyless server add flooding noise, similar to the helpers' role here. Helped Whiteout combines these components under Flurry's argument.
