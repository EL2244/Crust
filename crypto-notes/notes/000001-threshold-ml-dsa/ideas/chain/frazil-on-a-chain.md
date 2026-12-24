# Robust Frazil on a chain

On a chain whose blocks are signed with threshold BLS, a client holds one public key for life and verifies every final block under it. This page explains how to give a client the same with ML-DSA-65 signatures that an unmodified FIPS 204 verifier accepts: one long-term key signs every block even as the committees that hold it change over time. It builds on [robust Frazil](../test-hidden/frazil-robust.md) and [Frazil for large groups](../across/large-groups.md).

The chain is organised in *terms*, each a fixed run of blocks. During a term, the key is held by a committee of $`N = 3f + 1`$ validators, which does the signing. Up to $`f`$ of them are corrupt, and the corrupt set is chosen before their keys are drawn. Each signature has a *coordinator* to collect the validators' messages and answer them. The coordinator rotates with the block height and may lie.

## Robust Frazil

The committee signs with robust Frazil, a variant of Frazil that identifies cheaters and does not abort where other variants do. Three of its features are relevant here.

- A secret value is shared as a polynomial of degree $`f`$. Each party's *share* is the polynomial's value at an evaluation point assigned to that party. Any $`f + 1`$ shares fix the value, and any $`f`$ are independent of it.
- Nonces are derived from seeds. Each *seed* is a short random string known to one set of parties, who expand it into masks and shares. Robust Frazil keeps a seed for every set of $`f`$ parties, known to all parties outside that set, so the cheaters never know the seed of their own set. With these seeds nonces are produced without any large joint computation.
- Nonces and the material for the rejection test come from circuits of AND gates evaluated on shared bits. At each gate the parties send a message to the coordinator, which replies.

Where answers disagree, robust Frazil uses decoding to identify the cheater. If eight of 25 parties are corrupt, the 17 correct answers are points of one polynomial of degree 8, and they determine it in spite of the eight false ones.

## Costs on a chain

A chain brings to light three costs that a one-off signature does not.

1. Replies. Every party gets the coordinator's whole reply, and every validator takes a turn as coordinator. We instead answer each party with its point ([Replies as shares](#replies-as-shares)).
2. Seeds. One seed for every set of $`f`$ parties adds up to a great many seeds, and the seeds dictate the work. We keep fewer seeds and identify cheaters by other means ([Identifying cheaters from seeds](#identifying-cheaters-from-seeds)).
3. Committees. The validators change term by term, but the key stays with its original holders. We move the key ([Moving the key between committees](#moving-the-key-between-committees)).

## Replies as shares

Signatures are prepared batch by batch. Inside a batch, a party's message to the coordinator is only a fraction of a bit per gate, thanks to the redundancy in the sharing: a polynomial of degree 8 needs 9 parties, 25 hold it, and that surplus allows one message to carry many gates. The reply enjoys no such redundancy. It is public, each party receives a whole bit per gate, and the bulk of the traffic is replies.

Yet no party needs all of the reply. Its share of each new value will do. The replies for many gates can be packed into one polynomial of low degree, after which the coordinator sends each party only its point on that polynomial. For 25 parties of whom eight are corrupt, a polynomial of degree eight has room for nine values, one at each of nine evaluation points called the *slots*. Since parties and slots need 34 points, each value is an element of $`\mathrm{GF}(64)`$. It encodes three bits through [an embedding](../test-opened/gyre-helped-adders.md) under which one multiplication in the field computes three ANDs. Nine of them together let one six-bit point answer $`9 \cdot 3 = 27`$ gates.

A lying coordinator could then distribute points that fit no polynomial. Two measures prevent this. Masks expanded from the seeds keep every message uniform regardless. Before any step uses the key, each party tests its own point for consistency with one public polynomial, a linear combination of all the reply polynomials with hashed coefficients.

Frazil multiplies nonce and key in the ring of integers modulo a power of two, so some shared bits must be converted from the binary field into that ring. For each of these bits the coordinator returns one value, constrained by an equation. Knowing every value in that equation already, the coordinator proves it in the clear.

## Identifying cheaters from seeds

A *covering design* is a family of sets that is smaller than the family of all sets of $`f`$ and can be used in its place with many fewer seeds. Adopting one moves the sharing from degree 8 to degree 9 or 10, and decoding stops working. Degree 8 lets 17 correct points outvote eight false ones. At degree 9, a false polynomial can go through the eight false points and nine correct ones, and the correct polynomial passes through the same number.

A different way of identifying cheaters is needed. A party's share is the sum of *pieces*, one coming from every seed that the party holds, and two parties both hold each seed whose set leaves them both out. When no polynomial agrees with the answers given in a dispute, the coordinator breaks the sum into parts and traces an inconsistent part down to one seed over which two holders disagree. Opening that seed does no harm, since one of its two holders is corrupt and the cheaters know it already. Each of the two holders signed a hash tree over the seeds they have in common, and the tree singles out the correct seed and thereby the holder who lied.

Because the search can manage with $`d + 1`$ honest answers at degree $`d`$, the method also works among $`2f + 1`$ holders. No information leaks from the pieces that surface during the search, for all seeds but one are regarded as known, and the piece of the hidden seed is masked or else follows from the answer under test. Before signing a disputed value, a holder computes it once more and signs only if the result matches what it sent, which keeps a lone fault from opening any seed. Safety breaks down in one case. If an honest holder answers wrongly time after time, the search can open a seed that no cheater knew, and by adding that seed to what they hold, $`f`$ cheaters learn the key.

## Moving the key between committees

[The move of the key](../test-hidden/seed-key-moves.md) conveys the key to the next committee in three steps and does not bring the key together with the seeds before the last of them.

1. Resharing. The transfer follows [majority Moulin for changing committees](moulin-majority-ahead.md), with each share a *row* of a symmetric bivariate polynomial. The old holders wait until the new committee has voted and $`N - f`$ of its members have claimed their shares, and only then erase theirs.
2. Setup. The new committee creates its seeds, each needing about one message. A failing run is opened completely. That is harmless, because the key and these seeds have not yet been combined.
3. Load. The new holders open the difference between the key and a mask derived from their seeds. From this point the seeds hold the key.

A committee may load its key either onto all sets of $`f`$ or onto a covering design. Loading onto all sets succeeds in spite of $`f`$ cheaters. A covering design makes the load much cheaper, yet one cheater can make it fail without exposing itself, and by doing so pin the committee to the costly family.

## Chain rules

A party approves a header only after its own node holds that header as final. By this rule, showing two blocks wins a leader nothing from the signer, and a skipped view wins nothing either. Four other rules are in force.

- Coordinators do not share pools. Validator $`i`$ coordinates the heights congruent to $`i`$ modulo $`N`$. It draws on a pool of *attempts* reserved for it, an attempt being one nonce used with one challenge, and each attempt bears the coordinator's number for life. A corrupt coordinator can use up its own attempts and no others. The heights it coordinates then go unsigned, and parent digests bring them under the next signature.
- Attempt rates are capped. A party has a counter of attempts for every coordinator. The counter goes up by a fixed amount at every height of that coordinator and is drawn down as the party joins that coordinator's batches, in the manner of a token bucket. The counter has a cap, and a party joins a batch only if the counter covers it. A coordinator's spending of attempts cannot outpace the arrival of its heights.
- Keys go through registration. Each committee takes new keys. Every validator holds an *owner key*, a long-term key that never sits on its signing machine. With each new key, the validator posts a hash signed under the owner key and announces the key only after the hash is final, to keep others from copying it first. Hash and signature also name the chain, the term and the validator, the owner signs one post for each term, and a listed owner key is never replaced. Otherwise a key from a machine broken into earlier can be posted again for a later committee. A validator that posts nothing leaves its position vacant, and that vacant position is counted among the $`f`$.
- Committees are picked a term early. The *turn*, the final block of a term, names the committee after the next one. The term in between is when resharing, setup, load and the first pools take place. A party acts on a turn only after its node has crossed it on [the full quorum of attestations](committees-and-clients.md#attestations-after-finality), and takes the lists of both committees only if they hash to the values in the header of the turn. Otherwise a false turn or list names cheaters as the next committee, and resharing hands them the key.

A nonce paired with two challenges discloses the key, so a fork must not create such a pairing. Signers note which attempt goes with which height, and no block shows it. Attempts and these records are held in memory only, so a restart spends them. If a party could rejoin from files, [one clone would expose the key](every-block-keys.md#restarts-and-clones). Any two signer sets share an honest party, and that party never answers an attempt twice. This falls short on a covering design. Cheaters on such a design can stand in for up to $`d - f`$ honest parties using the seeds they hold, with $`d`$ the degree of the sharing, and two signer sets must accordingly have more than $`d`$ parties in common. A fork within a term therefore leaves two signed headers behind, but not the key.

## Security

In the signing game of robust Frazil, the adversary already controls every coordinator. The chain's rules only refuse, delay or keep states apart. For one committee on all sets of $`f`$ with public replies, the argument proceeds as for robust Frazil. Its extension to replies as shares, on which the savings of [Replies as shares](#replies-as-shares) depend, is open. The argument is a sketch. By it, a client accepts a header that is not final with probability at most that of a failure of the lists of votes that mark blocks final, plus robust Frazil's bound over all committees. That bound bottoms out in a key-only forgery of ML-DSA-65, for static corruption and classical queries. Its hypotheses are one authentic genesis, old shares that are truly erased, owner keys that do not leak, a dealer (if any) that is not read before it erases, and caps on attempts, on batches and on the ML-KEM ciphertexts sent to each key.

Liveness has an informal argument but no full proof. An *event* occurs when a coordinator identifies a party or counts it as late. Any event can cost a batch. Independence of the pools means that, while honest parties answer in time, no cheater causes more than one event at any honest coordinator. That said, events and slow answers can exhaust many pools simultaneously, and the delay is not proved to be bounded. One restart, with $`f`$ parties silent, voids all pools.

A signature can also be ready sooner after finality. If the leader announces its header in advance, [only the last message has to wait for finality](../test-hidden/one-round-on-seeds.md#late-approval-of-an-announced-message), and a skipped view uses up its list of attempts. It is not known how that variant combines with the robust variants and with a moving key.

## Comparison with the robust variant for large groups

[The robust variant for large groups](../across/large-robust.md) does without seeds and without load. It sends more but computes a great deal less, and it supports up to 128 validators. Robust Frazil on a chain sends fewer bytes among 25 validators but calls for more cores. Each validator keeps many cores busy, and one cheater can wipe out the savings of a covering design by making its load fail.

## Limits

- Any $`f + 1`$ places of one committee can reconstruct the key until they erase. With BLS, by contrast, it takes $`2f + 1`$ shares. A *place* is one party in one committee and the keys generated for it. The key also falls to one cloned or reset signer process acting with $`f`$ cheaters.
- One break-in reaches several places. One read of a machine exposes three places, and a stolen owner key compromises every later place of its validator.
- One late registration and $`f`$ cheaters suffice to stop the key for good.
- A fork at a turn can pass the key to cheaters unless committees are checked independently of the chain. A late move leaves gaps during which no one signs.
- Corrupt coordinators can inflate bytes and work without lying, and a header can carry more than one signature.

## Credits

Resharing by rows is based on [majority Moulin for changing committees](moulin-majority-ahead.md), replies as shares on [Frazil for large groups](../across/large-groups.md#packed-dealing-over-pairwise-keys), and the rate limit is the usual token bucket, counting attempts.
