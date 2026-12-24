# Moving robust Pingo's long-term key across validator changes

The topic here is what becomes of robust Pingo's long-term ML-DSA-65 key as validators join and leave. We also explain why signers using local nonces can pass the key to only a few fresh committees. Readers should already know [robust Pingo](pingo-robust.md) and [old shares](../across/old-shares.md).

Robust Pingo has $`N = 3f + 1`$ validators, $`T = 2f + 1`$ of whom sign, and it tolerates up to $`f`$ corrupt validators. Validators come and go over time, but the key is meant to outlive them. The outcome depends on what changes:

- Where the committee's positions stay the same and only the machines in them are swapped out, a sketch argues that the key outlasts the machines, so long as at most $`f`$ positions are ever exposed to the adversary. For a 17-of-25 committee, [an estimate](../../proofs/pingo-key-moves.md#2-seats-a-newcomer-takes-over-a-place) finds that the bound retains its margin through some $`2^{34}`$ encrypted boxes of seeds and runs of moves.
- If a new committee replaces the old one outright, the key survives only a few such committees, and a lower bound, which takes a heuristic for when a key is hard, rules out anything better in kind for signers on local nonces.

## Background

Pingo signers draw their nonces individually, so-called *local nonces*, and each signer tests a short part of the key. That arrangement is why the key resists transfer. Uniform Shamir shares can be redealt any number of times, because a new uniform sharing tells nothing about the one before it. Short sharings lack this property. Any short sharing the adversary reads is one more noisy copy of the key, and once enough copies are collected they [average out](../across/old-shares.md#refreshing-short-shares) to the key.

## Replacing machines in fixed seats

A position in the committee is a *seat*. The machine in a seat can change without the seat changing. An *approval*, an entry in a final record like a chain, names the machine that fills a seat.

In robust Pingo the key is a *ramp key*, cut into pieces, with $`f + 1`$ seats holding each piece. The split guarantees that while at most $`f`$ seats are exposed (defined below) or unavailable, each piece still has at least one holder that is honest and available.

A newcomer counts on that holder. In taking over the seat of a departing machine, it fetches all the seat's seeds, encrypted under a fresh ML-KEM key, and compares what it receives with robust Pingo's *pair roots*. These date from key generation, when the seat's first holder and each other party listed one root over everything the two of them hold. With all the roots matching, the newcomer has the first holder's seeds (if that holder was honest during key generation). It writes them to disk, erases the ML-KEM key and only then signs that it has joined, and once this Join is kept on file with a higher order than the seat's earlier ones, the departing machine erases its state. In signing, requests and claims now name the machine of each seat, and each party tests that this machine was listed or approved for the seat. The handover adds nothing else to what a signature costs.

With nothing renewed, a seat read once is read for good. A seat counts as *exposed* once the adversary reads or runs any machine ever listed or approved for it, before that machine has erased its state. Two other events expose a seat: an approval that names a key its machine did not draw, and a fault of its machine that triggers an opening in one of robust Pingo's disputes. That the key stays secure while at most eight of the 25 seats are ever exposed is [a sketch](../../proofs/pingo-key-moves.md#2-seats-a-newcomer-takes-over-a-place).

Tolerating more than $`f`$ exposed seats over time, with at most $`f`$ of them in any one epoch, is an idea that needs three additions to the design:

- wider pieces, drawn at key generation for a fixed number of seats that may ever be exposed, which stays below $`T`$, since no piece is renewed and any $`T`$ seats hold all pieces;
- a final record in which each epoch's machines are named, none before it has fetched its seeds;
- fresh seeds for robust Pingo's check, drawn anew by fixed dealers before each epoch starts signing, under signed keys and a distinct name, and erased afterwards.

Honest parties must not take part in an epoch that has ended. One corrupt party can block the fresh draw of seeds without being identified. [The proof file](../../proofs/pingo-key-moves.md#2-seats-a-newcomer-takes-over-a-place) sketches its steps, and no bound is proved for it.

## Moving the key to a new committee

Next, a fresh committee takes charge of the key, and every epoch has one committee. The same final record of approvals is a prerequisite. The handover from one committee to the next is known here as a *move*.

In ML-DSA a response has the form $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$. It is the nonce $`\mathbf{y}`$ plus the challenge $`c`$ multiplied by $`\mathbf{s}_1`$, where $`\mathbf{s}_1`$ is the component of the secret key $`\mathbf{s}`$ that appears in responses.

### Protocol

The new committee generates a ramp key $`\mathbf{s}'`$ for itself. Both committees derive Shamir shares of their keys from their pieces at no cost. With these shares they open the difference $`\mathbf{s}_1 - \mathbf{s}'_1`$ as one sum under pairwise masks, and every member gives a proof, computed on shares, that its message is correct. Afterwards each party signs a *pass*, declaring that the checks on its part of the move succeeded and that it holds what it needs. The old committee erases its state once the final record shows a pass from every party in both committees, apart from parties that a dispute has named as cheaters.

After the move, the new committee signs with the new key. To the summed response the coordinator adds the product of the challenge and the difference. That converts $`\mathbf{y} + c\mathbf{s}'_1`$ to $`\mathbf{y} + c\mathbf{s}_1`$, which is a response under the old key, and the public key seen by the verifier does not change.

### Leakage and the variance budget

The sketch allows at most $`f`$ exposed seats in each committee, counted until that committee erases its state. The corrupt members of a committee hold some of its pieces, and from those they learn its key apart from a hidden sum. Opening the difference shows them $`\mathbf{s}`$ masked by that hidden sum, which acts as noise. A noisy copy of this sort is a *view of the key*. One view comes from each committee, and the precisions of the views (their inverse variances) add up.

A Gaussian secret counts as a *hard key* when the estimated cost of its MLWE instance is close to that of ML-DSA-65. The hidden sum of committee $`e`$ is taken to have $`w_e`$ times the variance of a hard key. The key stays hard whenever the values $`1/w_e`$ add up to at most 1.

In other words, key generation fixes a budget of 1 for the key, and committee $`e`$ consumes $`1/w_e`$ of it:

- $`E`$ equal committees each have $`w = E`$;
- a first committee at $`w = 1.5`$ leaves enough for a second at $`w = 3`$;
- a key generated at $`w = 1`$ exhausts its budget on the first committee and cannot be moved.

### Cost to the signers

The smaller a committee's share of the budget, the wider its hidden sum and the wider the parts that each signer must test. The width of what a signer tests goes up by a factor of $`\sqrt{w_e}`$, and the logarithm of the number of attempts grows by the same factor. Two or three committees can be afforded, but beyond that the cost goes up quickly, and at 17 of 25 [the parameter sets leave the premises](../../proofs/pingo-key-moves.md#3-a-move-by-the-difference) of Pingo's proof from $`w = 7`$ on. We have only sketched the move.

## Protocol rules for the move

The move hangs on many small rules. [Five tables](../../proofs/pingo-key-moves.md#1-setting) give every input of every step together with its test. Skipping one of those tests, or in some cases two or three in combination, can break a repair or a move. The five that matter most are listed below.

- A share of the budget is approved only once. Without this rule, abandoned moves would still produce views, and averaging those views would uncover the key.
- Before answering the challenge in the move's proof, all members confirm that they hold identical messages. Skipping the confirmation leaks the old key.
- Every tag carries the committee and the seat. Before opening anything, a member checks both sets and its own keys. A party reads the public keys of a seat only from the entry of a machine that is valid for that seat: the one listed at key generation, or one that was approved for the seat and has signed that it joined. Approvals go on file under the name of the first committee, because the public key can be copied by anyone.
- A new member opens no key that it has decrypted, not even in a dispute.
- Erasure waits for every party, because a piece may have only one honest holder and that holder may be late. A new party does not pass until its disk holds everything it needs to sign. A move is closed by the approval of a later committee. The purpose is to stop withheld passes from making the old committee erase in favour of an abandoned committee. The approval of a newcomer to a seat closes nothing.

## A lower bound for local nonces

The growth in cost is not peculiar to this design. The bound applies to any signer whose local nonces are independent and sub-Gaussian, whose signatures are not capped in number, and whose test is arbitrary. Such a signer [defines a short part of the key](../../proofs/lower-bounds/local-nonce-sharing.md#4-the-pieces-define-a-short-sharing), and the signer, or whoever reads it, learns that part from many passing attempts. An adversary who reads $`f`$ randomly chosen signers in each epoch observes their parts and averages them over the epochs.

Let one set of $`T`$ parties sign in each epoch, on nonces of equal widths. If the key is to stay hard for $`E`$ epochs, the mean variance of the parts must be at least

$`Ef(T - 1)/((T - f)T^2)`$

times the variance of the hard part of the key that must stay secret. For 17 signers with eight of them read, the factor is $`0.049E`$, growing by an equal amount with each epoch added. If all sets of 17 among 25 sign and eight random parties are read, [each epoch adds about 0.087](../../proofs/lower-bounds/epochs.md#2-the-bound). The bound relies on a heuristic for when a key is hard.

Using the same heuristic, the bound also counts the epochs for which a key stays hard after many millions of signatures. No result is proved for the range between a few committees and that limit.

## Limits

The list goes from the most severe limit to the least.

- A move runs with no margin. With the keys of $`f`$ corrupt parties plus one stolen signing key, a wrong difference passes the members' checks. After the old committee has erased, the key can sign only together with corrupt parties. Moves therefore do not combine with more than $`f`$ exposed seats.
- A new committee that fails after its passes can take the key down with it, and this risk stands until the approval of a later committee closes its move.
- Key generation fixes the budget. Each approved committee uses up its share whether or not it reaches an opening.
- Approvals must be final, and they come over a channel that needs no stored secret. The same goes for seats. A move adds a duty for the channel: it must check and display one set of passes. A fork brings a further view that the argument does not cover.
- Old stores, and those of a committee abandoned after its opening, count until they are erased. As with [robust Pingo](pingo-robust.md#limits), one recorded dispute on responses, taken with the stores of $`f + 1`$ members of its signer set, discloses the key. Reading a machine with a seat in two committees counts in each. Just one silent party, or the coordinator, can block erasure and the next move forever.
- Between the opening and the old committee's erasure, both committees can sign, and a departing machine that misses the update signs concurrently with its successor. This leads to no forgery, but two signer sets can now fail to share an honest machine, while a chain assumes they do.
- A new committee can generate its key only if all its members take part, and a corrupt party that blocks it is not identified. A coordinator can choose among several such keys, at a cost to the bound of one bit per doubling in each committee.
- The number of repairs and moves must stay small. For each encrypted box of seeds that an honest machine sends or opens, the reduction loses a factor on ML-KEM, and one repair involves many such boxes. Each member's run of a move costs the reduction one more factor. No step keeps this count, and a coordinator can push it up as it likes, so a host caps what it serves for one approval and one coordinator.
- The arguments are for a static choice of seats and classical queries only, and for the wider pieces the bounds of disputes are open.

## Three cases

In [the open case on chains](../chain/group-key-on-a-chain.md#savings-for-readers-and-the-open-problem), a robust signer puts one long-term key on every block for kilobytes, with eight corrupt parties and no outside helper. The results above split this case three ways.

- A committee with persistent seats gets robust Pingo, and newcomers take over seats, by a sketch.
- A few fresh committees take the move by the difference. That move is a sketch.
- A fresh committee every day: here local nonces fall short, by the bound and its heuristic, and this case is left to jointly secret nonces. [Robust Frazil](frazil-robust.md) has all 25 parties take part in preparing its nonces. [A move on rows](seed-key-moves.md) gives each new committee Frazil's key without any cost per signature. [Robust Frazil on a chain](../chain/frazil-on-a-chain.md) is aimed at this case and runs Frazil next to the chain's consensus.

## Other approaches

Two other approaches fare worse than the move.

- [Robust packed signing](robust-packed.md) would cost the same for any number of committees, with all 25 parties available, but it comes with no resharing.
- A root key could certify one key for each committee. With a root, however, two chain designs that sign under it, [tested batches](../chain/robust-lots.md) (as a sketch) and [range keys](../chain/range-keys.md), are already robust at lower cost, so we do not pursue this approach.

## Related work

The seat handover resends seeds as [Rime's repair](../test-split/rime-keys.md) does, in the tradition of [APSS](../../references.md#apss05) and [Stinson and Wei, 2016](https://eprint.iacr.org/2016/855). [Rime's renewal](../../proofs/rime-variants.md#10-renewal-for-fixed-committees) already applies the same public difference to small groups, and its widths grow from committee to committee.

We open a key minus a fresh sharing as [Goyal et al., 2022](https://eprint.iacr.org/2020/504) and [Yurek et al., 2023](../../references.md#yurek22) do. [The stateless signer](../test-opened/stateless.md) reshares onto new seeds along the same lines.

Closely related are other methods that renew short or uniform shares. [*Hermine*](../../references.md#hermine) refreshes short shares, and the number of refreshes is bounded. [The file on leaks](../../proofs/lower-bounds/leak.md#refresh) gives a sketch of a bound similar to ours, in the case where all signers but one are read. [Enrolled pads](../chain/enrolled-pads.md) move uniform shares when every member signs. Like the move, [Glaze's renewal](glaze-renewal.md) operates under a budget of views. It renews a key held in small groups, for ML-DSA-87's verifier on the narrower key at ML-DSA-65's level. [The proof](../../proofs/pingo-key-moves.md#6-what-dropped-rules-give-away-limits-and-credit) points to further sources and related work for the move by the difference.

The protocols and proofs are set out in [the proof file](../../proofs/pingo-key-moves.md).
