# Varve with enrolled pads

Varve has each party share its pad and mask at degree $`f`$. The variant given here raises that degree to $`T - 1`$, which is the degree of a quorum. The effect: an adversary who sees $`T - 1`$ party memories while an epoch is being prepared ends up knowing none of that epoch's seeds, assuming the board cannot fork. The argument for this is a sketch. The construction joins [Varve](varve.md) to [resharing by enrolled pads](../chain/enrolled-pads.md).

## Setting

Varve prepares, in one session, a *table* that assigns a seed to every view of an epoch. The committee numbers $`N = 3f + 1`$ parties, at most $`f`$ of them corrupt, and quorums have $`T = N - f`$ members. For each view, each party derives a short key from its long-term secret and hashes that key to a secret *pad* and a *mask*. A vote on a view shows the short key of that view and no other. A view's seed is defined by the view's polynomial, and the polynomial by the pads of $`T`$ parties.

A pad is bound by a *check value*, which is computed under a *coin*. The coin is random, and the parties open it only later. The mask is there so that the check value does not reveal the pad.

When preparing the table, each party shares its pad and mask with the others at degree $`f`$. At this degree false shares can be decoded away, and helpers can serve a party that is late. The same degree leaves the seeds exposed during preparation. By a party's memory we mean everything it holds. Corruption is adaptive, and parties erase at the close of the session. Until then, the memories of any $`f + 1`$ parties hold enough to reconstruct every pad and, through the pads, every seed of the epoch.

In a linear model, two premises make [this exposure unavoidable](../../proofs/seed-forms.md#session-memories). The first is that parties offline during the session have published only keys, and the second is that nothing binds what is sent to them. Enrolled pads do away with both premises. A party can then share at degree $`T - 1`$, and $`T - 1`$ memories fall one point short of reconstructing anything.

## Construction

Varve with enrolled pads differs from Varve in one respect. A party shares its own pad and mask, and its contribution to the coin, at degree $`T - 1`$, and in Varve that degree is $`f`$. The coin needs the higher degree too: at degree $`f`$, the memories of $`f + 1`$ parties would show it before the corrupt deals are fixed, and a corrupt party could deal a mask that fits a second key.

This cannot be done without a second kind of pad. The secrets that a party deals are the pad and mask it hashes from its short key. Their shares are carried by *enrolled pads*, one-time pads fixed before the epoch. Every party acts both as dealer and as receiver.

Each party enrols before the epoch by posting on a public *board*, for every dealer, an ML-KEM ciphertext and a commitment to one-time pads. These one-time pads are its enrolled pads for that dealer. They are derived under a label that names the kind of enrolment, the session, the receiver and the dealer, so a copied ciphertext gives unrelated pads. A dealer's next step is to choose a polynomial through its secret and the enrolled pads of $`T - 1`$ receivers, and for these receivers the share and the enrolled pad coincide. The dealer posts public offsets for the remaining $`f + 1`$ receivers, and the share of each such receiver is its enrolled pad plus its offset. The dealer tests each commitment against the pads that it decapsulates. Where they differ it takes the pad as zero, so that this receiver's share is public, and it refuses to deal if $`T`$ receivers are in this case. If such a receiver got nothing, one corrupt dealer could drop $`f + 1`$ honest receivers and leave fewer than $`T`$ parties that can open. As an example, at $`N = 7`$ and $`T = 5`$ a polynomial of degree 4 is fixed by the secret and four enrolled pads, and offsets go to three receivers. That all of this lies on polynomials of degree $`T - 1`$ is shown by a single hash-based proof.

Both of Varve's reasons for degree $`f`$ fall away. An opening at degree $`T - 1`$ has no points to spare for error correction, but a share has become a linear function of its owner's committed pads and of public offsets. Because of this, a party that opens proves its shares once, before any table is built, and false shares are rejected. A party offline during the session already holds its shares, which are its own enrolled pads plus the offsets on the board.

The steps of a session, in order:

1. Deals are due by a deadline.
2. The board decides which deals count once the deadline has passed, and it counts every valid deal posted by the deadline. If it took the first $`T`$ deals instead, the network could omit $`f`$ honest deals and reintroduce the exposure of Varve, in which $`f + 1`$ memories reveal the seeds.
3. Each party *echoes* that choice by signing one digest of it, and posts no share until it holds $`T`$ echoes on the same digest.
4. Any $`T`$ parties open first the coin, then the table. Each opening comes with a proof against the opener's committed pads, on the echoed choice of deals. A false share of the coin that passed would give two coins.
5. Each party erases the secrets of all its attempts, and does so before its first vote.

A table may need more than one attempt. Each has deadlines of its own and new ML-KEM keys, enrolments, pads and masks, derived under the name of its session, so that no mask meets two coins.

Helpers at degree $`f`$ serve a party whose deal misses the deadline, and Varve does the same. They work on fresh enrolled pads, and their posts are fixed and echoed before any share of the coin leaves, since a helper that posted after the coin could fit a false share to the check value. The parties that can open reshare their shares of the late party's point and mask at degree $`f`$ onto these pads, each with a proof. After the coin each helper proves the point that it posts, since $`2f + 1`$ points with $`f`$ errors cannot be decoded. Votes on a view face the same check as in Varve, which is one hash and one linear equation. A party served by helpers votes with $`f + 1`$ values, one for each helper whose share it uses.

## Security

The seed is hidden if all that the adversary sees is as consistent with one seed as with any other. Varve's shift argument, extended by one step, gives this. What follows is a sketch.

The argument shifts the view's polynomial by a polynomial $`g`$ that vanishes at each party whose pad the adversary can work out. These are the parties whose memories were read, the parties that have voted on the view, and the parties served by helpers. The pad of party $`i`$ moves by $`g(i)`$, which is zero for each such party, and its mask moves in a way that leaves its check value unchanged.

The added step concerns the sharings of pad and mask. These must follow the shift without altering any share held in a read memory. Each sharing moves by its secret's shift multiplied by a polynomial that is 1 at zero and vanishes at the read memories. A polynomial of this kind with degree $`T - 1`$ exists for any set of at most $`T - 1`$ read memories. The check values, offsets and opened shares are all left as they were, and the seed moves by an arbitrary amount.

This keeps a view's seed hidden while at most $`T - 1`$ memories have been read, with the count taken over all epochs. The bound goes down by one for each honest vote on the view, as the shift must leave that voter's pad in place, and by one for each late honest party. A late honest party is one whose deal misses the deadline of the attempt that builds the table, so that helpers must serve it.

The argument takes corruption to be adaptive with erasure, in a model without signatures or restarts. It also treats the KEM and the proofs as ideal, and assumes that each honest party enrolled in time and that the board fixes one set of deals. The echo keeps the board's choice unique so long as at most $`f`$ parties are read, and this step is argued only in outline. Beyond $`f`$ read parties, a unique choice is a premise that cannot be dropped: the keys of $`f + 1`$ read parties can echo two choices, whereupon two coins are opened, and a mask used under two coins reveals its pad.

The construction uses ML-KEM, ML-DSA and a random oracle as its assumptions, which puts it on rung 1 of the [ladder of assumptions](../ground/assumptions.md), the rung of the standards themselves.

## Cost

The cost of sending and the cost of reading go opposite ways. In a committee of a few dozen parties or fewer, a party sends less than in Varve. Checking every proof means reading the proofs of $`N`$ deals and of $`2T`$ openings. This reading grows with the committee, and outside small committees it is more than Varve's. Longer epochs divide this cost among more views. The hash-based proofs also reach a lower soundness level than Varve's checks.

## Limitations

The gain hinges on a final choice of deals and on the deadline. If the read parties can fork the board with their own keys, the number of read memories tolerated stays at $`f`$. A network that holds back $`f`$ honest deals brings Varve's exposure back, and the same goes for an attempt that only some honest parties start, or that offline parties miss.

The arguments for uniqueness of the seed and for progress are outlines. A view has at most one seed if $`f`$ parties are corrupt while the table is made, and also if $`T - 1`$ are, provided neither the board nor the block that names the table can fork. For progress, $`T`$ deals must be counted and $`T`$ parties must open, which means that each honest party that is offline or late takes one off the number $`f`$ of corrupt parties that may stay silent.

The exposure requires more memories than in Varve but lasts longer, as enrolled pads are kept in memory from their enrolment in the epoch before.

A deal is for one session, and a party makes each of its proofs once. A mask used under two coins makes its pad known. The blinding of a commitment covers only the three openings that a session may need (the deal, one table proof and a reshare). A fourth opening, say a second table proof, is not covered and can show later views. This is why a party's record of what it dealt and proved must never roll back.

The results all concern classical adversaries.
