# Stateless signing by 25 parties on checked seeds

The method on this page lets 25 parties, eight of them corrupt, sign with no state and with one signature per message. The known approach needs more than a million seeds and this one needs 283, but signing may end in an abort. The design is presented as a sketch. For background on stateless signers, see [signers that keep no state](stateless.md).

Nothing survives from one request to the next in a stateless signer. Because every secret value is derived from seeds held by sets of parties, a repeated request recomputes the same values and arrives at the same signature. During a single request, though, the parties hold their work in memory across its rounds.

The seed count is the chief cost. The number of corrupt parties is $`f`$, eight of 25 here. If signing is to proceed even when all $`f`$ of them stay silent, each seed must be held by $`2f + 1 = 17`$ parties, leaving exactly eight parties without it. Some seed must stay out of the corrupt parties' hands, yet a set of eight corrupt parties is missing no seed but the one withheld from exactly that set. It follows that each set of eight needs a separate seed, and there are $`\binom{25}{8}`$ such sets, more than a million.

Allowing an abort brings the number of holders a seed needs down to $`f + 1 = 9`$, on the assumption that all 25 parties take part. Since one of the nine holders is honest, a false share conflicts with that holder's share and is caught. The design that results we refer to as the *stateless signer on checked seeds*.

## Seeds from a covering

Nine parties receive each seed, and the remaining 16 do not. Since some seed must escape the eight corrupt parties, each set of 8 parties must be contained in one of the withheld sets of 16. Families of sets with this property are coverings, and the minimum size of a covering is the covering number. A [known covering](https://ljcr.dmgordon.org/cover/table.html) manages this with 283 sets, and so with 283 seeds. Every party holds about 102 of the seeds.

Each seed is built into the shares through a polynomial that is zero at the 16 parties not holding it. As a result the shares have degree 16. A polynomial of that degree is fixed by 17 points, and the 17 honest points fix it by themselves. When all 25 parties are present, eight of the points are redundant and cannot change the polynomial. Neither a false point nor a false value announced by the coordinator matches the polynomial, and a check finds the mismatch. It is in this sense that the seeds are called checked.

## Protocol

All three steps of the protocol take place after the message is known.

1. **Degree reduction.** Values derived from the seeds are of degree 16, which is too high for multiplication. To bring the degree down, the parties deal a fresh mask shared at degree 8, with every party contributing a random polynomial. They open the difference between the value and the mask, then add the opened difference to their shares of the mask, and now hold the value at degree 8.
2. **Multiplication.** Multiplying two shares of degree 8 gives a product of degree 16 once more. The opening of the product relies on the same eight redundant points, so a false opening is caught in the same way. Parties prove nothing about the messages they send.
3. **Check.** For every phase of the circuit, a single random linear combination tests all of that phase's openings, before any value is opened unmasked. The combination must equal zero. It is opened at all 25 points, under a fresh sharing of zero. Each party tests the points with its own point, which it computes itself and never takes from the coordinator, because the other 16 honest points plus the value zero would fit any false opening.

The circuit being evaluated is [Gyre's circuit](wrapped-response.md), and it computes the signature. Every value is labelled with the message and the attempt (an attempt pairs one nonce with one challenge). For masks the label also covers everything the coordinator has returned so far. The signature comes from the first attempt to pass.

## Restrictions on dealing and ordering

A corrupt coordinator can rewind the protocol to an earlier point. Honest dealings are derived from the history and come out the same on the replay. A corrupt party need not repeat itself: it can deal afresh, offsetting the dealt value by a $`\delta`$ it knows.

Under an additive mask such a shift reveals nothing. A dealt value $`a`$ that is opened as a square is another matter: two runs open $`a^2`$ and $`(a + \delta)^2`$, from which $`a`$ can be computed. The circuit is built to rule this out. Every one of its random inputs is taken from seeds, and additive masks are all that is ever dealt. The rule, and what it costs to manage without seeds, is set out in [what a stateless signer may deal](stateless-dealing.md).

Ordering is restricted as follows:

- a check's challenge comes before the dealing of the zero-sharing that masks the check;
- dealings are tested before being multiplied, as otherwise a corrupt party's polynomial could escape detection;
- a check comes before each unmasked opening, as otherwise a false announcement and a replay show two values under one secret mask;
- the rules specify which group of parties opens each value, and the pads that mask a party's part are a function of the history and the group, or else two groups for one opening would expose individual shares;
- no attempt is declared a failure before a check.

Six variants, each breaking one of these rules, are insecure. Five of them let the adversary learn the key or part of it, and the sixth admits a second signature. [The proof](../../proofs/stateless-seeded.md#attacks-the-rules-answer) describes the attack on each.

## Security

Some seed is unknown to the corrupt parties, and the honest execution path is the only one on which checks pass. An unmasked opening comes out identical on every branch of a rewind, so the branches, pooled, show one run of the circuit per attempt. From there, the [proof sketch](../../proofs/stateless-seeded.md#why-it-is-secure) mirrors Gyre's reduction to the standard ML-DSA signer (FIPS 204 as published). Its ingredients are the strong unforgeability of that signer, with the full $`\mathbf{t}`$ given, the hash not programmed and a premise on $`\mathsf{ExpandA}`$; MLWE, for the masks; and a PRF, keys shared by each pair of parties, and a second hash modelled as a random oracle.

## Smaller signing quorums

In another setting, any $`T`$ live parties may sign, seeds are drawn independently of all other keys, and only a seed's holders check it. If a seed has at most $`f`$ live holders, every one of them may be corrupt, and they can replace the seed without detection. A seed thus needs $`f + 1`$ holders in every live set, which leaves at most $`T - f - 1`$ parties without it. The withheld sets must cover all sets of size $`f`$, and any withheld set contains at most $`\binom{T-f-1}{f}`$ of them. There must be at least as many seeds as the covering number, and the covering number is in turn at least $`\binom{N}{f}/\binom{T-f-1}{f}`$.

For $`N = 25`$ and $`f = 8`$, the lower bounds on the covering number in [the La Jolla Covering Repository](https://ljcr.dmgordon.org/cover/table.html) are a million at $`T = 17`$, 2,900 at 21 and 141 at 25, where the count above gives a million, 2,185 and 85 ([table](../../code/calc/variants/stateless_seeded_costs.out)). A quorum below 25 also takes away the protocol's redundant points. Signing with a smaller quorum on fewer seeds remains an open problem.

## Cost and limitations

Compared with [majority Gyre](gyre.md), the design keeps no state between requests, and a repeated request yields the same signature. Each party sends somewhat more bytes, and all parties need [many more rounds](../../proofs/stateless-seeded.md#what-it-costs), all after the message. [Stateless Frazil](../test-hidden/frazil-stateless.md) holds all million seeds and so tolerates eight silent parties. [Seeded Graupel](../test-hidden/graupel-seeded.md) works under encryption and is robust and far shorter, but tolerates a corrupt third only up to ten parties.

The design's drawbacks, most severe first:

- If one party goes silent, no signature can complete, and a failed check does not say which party cheated.
- The checks reach [a lower security level](../../proofs/stateless-seeded.md#limits) than a standard key, and an even lower one against a quantum search. If a check accepts a false opening, the key can become known. A wider field raises both levels at a modest cost in bytes.
- From the stored states of any nine parties the key can be computed, and a party that miscomputes even once is treated as corrupt.
- The sketch takes key generation to be ideal and the corrupt parties to be chosen at the start.
- A party that remembers nothing, not even from one round of a request to the next, must be sent substantially more in each attempt.

## Related work

Seeds held by sets of parties are due to [Cramer, Damgård and Ishai, 2005](../../references.md#pw-prss), coverings of the sets of corrupt parties to [Micali and Sidney, 1995](../../references.md#ms95) and [Benhamouda et al., 2021](../../references.md#gprss), and the reduction from degree 16 to degree 8 to [Damgård and Nielsen, 2007](../../references.md#dn07). Deriving masks from the history is the technique of [resettable protocols](../../references.md#cggm00). The general compiler of [Goyal and Sahai, 2009](../../references.md#gs09) could in principle turn out such a signer, though with no concrete cost attached. [Arctic](../../references.md#arctic) applies the same approach to Schnorr signing at a signing quorum of $`T = 2f + 1`$, and checks alongside $`2f + 1`$ honest parties are modelled on [Furukawa and Lindell, 2019](https://eprint.iacr.org/2019/658). Other sources and related designs appear in [the proof](../../proofs/stateless-seeded.md#neighbours).

For the rule on dealing, see [what a stateless signer may deal](stateless-dealing.md). [The proof](../../proofs/stateless-seeded.md) contains the protocol, the attacks, the proof sketch and the bound.
