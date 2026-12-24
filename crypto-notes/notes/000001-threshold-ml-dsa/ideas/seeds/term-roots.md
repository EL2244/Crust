# Term roots: committing to a whole term of check data

Here the [committee-checked split seed](checked-seeds.md) is extended. Each party commits to the check data for an entire term under one hash root, which allows a verifier that holds only the roots to check a vote.

## Setting

In the [committee-checked split seed](checked-seeds.md), a committee of $`N = 3f + 1`$ parties, with up to $`f`$ of them corrupt, produces a shared random seed per *view*, meaning per round of consensus. For every view, each party publishes its *row*, the check data against which its vote for that view is tested. With the rows in place, a vote consists of a short 26-byte MAC token. When enough votes have arrived, they reveal the seed at the point in the protocol where BLS threshold votes would.

Rows are processed in *windows* of 8,192 views. A party's rows for a window count only after the rest of the committee has run an echo test on them. A window is *delivered* once the test has passed and the committee holds the rows. Consequently the public data change from window to window, and a verifier must keep up with them. [The seed with fixed public data](self-contained-votes.md) lacks this property, yet its votes are long. Between these two lies a design based on a Merkle tree.

## Construction

Since a party's rows depend deterministically on its share and the hashed view labels, the party can compute them well beforehand for an entire *term*, a run of $`V`$ views (a million, for instance) made up of many windows. It hashes all of them into a single tree. Every view forms a leaf; the leaves belonging to a window sit below a *window node*, and the window nodes sit below the party's root.

In term $`k`$ the committee runs the usual echo test on all windows of term $`k + 1`$. A proposer or a block then draws up a list of the parties whose windows were all delivered, and each entry pairs the party's root with the name of its key and the term. The list bears the signatures of $`T`$ parties, where $`T`$, the signing threshold, is large enough that any $`T`$ parties include at least $`f + 1`$ honest ones. A party signs a list only if it holds, for each listed party, the node of every window of the term, built from delivered rows, and it computes each root from these nodes itself. Signatures on roots taken as handed in would certify a false seed. For the whole of term $`k + 1`$, the public data are the $`N`$ roots and this one certificate. A verifier trusts such a list only while the key's name has not ended: $`T`$ leaked keys of a committee that has retired could sign false roots, and with them a false seed. For an ended name, the verifier looks up the roots in its own store, or in a block that is final under the present name or sits below an epoch's last block that it stored. A verifier that takes a list on its signatures tests that they come from $`T`$ distinct places of the committee, each under the key that the chain lists at this place. From a final block it takes roots without reading signatures. This is safe because the proposer and the voters of a new block make the same test on each list in it, under the name of the block's epoch or the next one. Without either test a false list passes, and with it a false seed.

A node storing every row of the term checks a 26-byte vote in the same way as before. A verifier holding only the roots needs more than that. For such a verifier, the vote also includes its leaf, which contains the view's digest and check values, along with the path from the leaf up to the root.

The path is $`\log_2 V + 2`$ digests long. Of the two extra digests, one is a hash of the low digits that the party publishes to open the seed. The other is the window's *first root*, a value that commits to the window's digests. The window's MAC key is the hash of the first root. The verifier rederives that key from the first root, tests the token against the view's digest, and hashes up the path to the party's root. It fills in the leaf's key, party, window and position itself, and reads the path's directions off the view's place. A party may hand out a leaf and its path at any time, but never a token or its mask, since a token leaves only in its vote. The verifier also takes the key's name from the view's epoch, and refuses a view past those that the epoch planned. The echo test is blind to digests, so if these ties were missing, a cheater could present its true tokens under digests that name another key, term or party, and the outcome would be a false seed.

With $`V = 2^{20}`$, the path is made of 22 digests of 64 bytes each. Hence a vote checked against the roots contains the leaf, the token and this path, regardless of $`N`$, while the path grows with the length of the term. To open the seed, the verifier takes the checked votes of exactly $`T`$ distinct parties in one view, with each signer's published low digits. It tests these digits against their hash on the path that passed with this signer's token, since unchecked digits give a false seed. The digits add to the vote a part that grows with the committee.

## Term length

With one view each second, $`2^{20}`$ views span approximately 12 days and $`2^{26}`$ approximately 2.1 years. For a prepared term the shares are frozen, and the next committee must be known one term early. This caps the length of a term at the span for which a chain keeps one committee. Long terms are appropriate only for chains whose committee holds steady for years.

## Security

Among the $`T`$ parties that signed the list, at least $`f + 1`$ are honest. Each of these delivered all windows of the term and reconstructed the window nodes from the delivered rows. A leaf records the key, the party, the window and the position. Taken together, these facts mean that a leaf under a certified root is a row that an honest party delivered for that view, unless the tree hash has a collision or the certificate is forged. The rest of the argument mirrors [the checked split seed's](checked-seeds.md): one view at a time, under static corruption, with ML-DSA brought in to account for the certificate. Secrecy is untouched: the roots are hashes of rows that the window protocol makes public anyway. A verifier follows the chain only at the points where the key changes, and if it misses a change, that each view has only one seed rests on secrecy as well. In the window protocol, two rules change. Windows fall due one term earlier, and a party produces them in order, subject to a cap on its undelivered windows. A window under the cap is delivered or else closes, which frees its place. On that basis we expect delivery to hold for the changed protocol too. This step is only outlined.

## Limitations

Checking 26-byte votes is possible only for a node that stores the term's rows. This store grows with the number of parties and with the length of the term. A node that stores nothing beyond the window nodes needs the 15 digests below the window node in each vote. A verifier limited to the roots needs the whole path in each vote.

Shares are frozen for at most two terms, the term that prepares the rows and the term that uses them. Any $`f + 1`$ of the stored shares can still be combined into the key.

All windows of a term are open simultaneously. In the echo test, the party whose window is under test replies to the testers with private values, which are exact equations in the key. Suppose a party kept answering for all open windows. Then $`f`$ corrupt parties who had in addition stolen the keys to one honest party's links with the others could gather enough equations, in one session over such a link, to solve for the key. Against this, a party keeps the number of undelivered windows under the cap, by a count that it reads from disk so that a restart does not clear it. It answers only for windows within this count, and stops answering for a delivered window. A backlog, as at the start of a key, still passes in a short time, so a party guards its link keys with the same care as its share.

The certificate may come late. With $`f`$ parties silent, $`T`$ signatures can be reached only if all honest parties sign. One slow honest party then either holds up the certificate or finds its own root missing from the list. Three cases fall back on checks against window rows: votes of a missing party, views beyond those that an epoch planned, and a new key. A verifier that has roots but no rows cannot perform those checks.

The gap to BLS is not closed. A vote checked against the roots carries a path of $`\log_2 V + 2`$ digests, and more than that if the seed is to be opened, compared with 48 bytes for BLS. In effect, a vote in this design is [the proof of a verifiable function](checked-vote-vuf.md). A [published bound on hash computations](../../proofs/lower-bounds/checked-votes.md#a-term-of-v-views) suggests that a path of order $`\log V`$ digests is necessary in any design where hashes are the only binding on the rows. That bound does not extend to a row signed at setup, an algebraic commitment or a stateful verifier.

## Alternatives that do not work

- *Sums announced by the sender.* The party could announce the random combination of its rows that the test reads, and checkers would then skip the rows. This is unsound, since an announced sum is not bound to the committed rows.
- *A succinct proof for each term*, replacing the committee's test, brings back public keys and proofs over hashes for a small saving.
- *Paths sent only on disagreement* give no saving if $`f`$ parties are silent. Exactly $`T`$ votes then arrive, none of them is left over to expose a false vote, and the verifier has to request every path.
- *Hash chains, or votes with only the changed part of the path,* make the result of a check depend on the history of the receiver.
- *A single tree for all parties* benefits no client except one that opens certificates itself.

## Related work

Among single-party constructions, the nearest is the indexed VRF of [Esgin, Ersoy et al., 2022](https://eprint.iacr.org/2022/993), a VRF for a fixed number of inputs. It consists of a Merkle root, committed in advance, over a secret hash chain for every round of an epoch. A vote here is a little longer than its proof, carrying the same digests and one value per leaf. Added to it here is the committee's echo test, through which the $`N`$ trees become shares of one seed. [Varve](varve.md) uses the same means to certify the root of its table.
