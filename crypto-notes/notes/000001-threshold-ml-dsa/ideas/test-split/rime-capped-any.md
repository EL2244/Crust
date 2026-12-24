# Two counts for any signer set

Here [Rime under two counts](rime-capped.md) is extended from one fixed signer set to any $`T`$ of $`N`$ parties. A signer tests a short vector derived from its key pieces (its rest), responds with undivided pieces, and hides its response under pairwise masks, leaving just the sum of the responses visible. Each holder of the hidden piece, a term defined below, keeps counts independently of the others. The security argument loses a factor of $`N - T + 1`$ in the counts of each party. For small groups in which every signer but one is corrupt, the design never sends more than Rime under a cap and sends less at most sizes. With Gaussian pieces, Glaze and Graupel with tokens pull ahead of it as groups grow. The reader is expected to know [Rime under two counts](rime-capped.md) and [estimates held by groups](rime-wider.md#group-estimates).

## Background

A signer's response is a nonce plus the challenge times its secret. The second term is the shift, which a response must keep hidden. In Rime each signer runs its own rejection test before it answers. The test accepts with a probability that takes the shift out of the response's distribution.

Rime under two counts equips Rime with a key of bounded lifetime. A party has two caps, one on the responses it sends and one on the attempts it makes. It keeps both counts itself, either on a disk that never rolls back or with a clock, and without any shared log. A party that has used up its caps stops signing. That design is built for one fixed set of signers with one key part each, and with the set fixed, its argument can follow one honest signer and that signer's counts.

If the signers may be any $`T`$ of $`N`$ parties, the key is a sum of replicated pieces. Every set of $`T - 1`$ parties has a piece, and the parties outside that set hold it. For 3 of 5 this gives ten pieces, of which each party holds six. No corrupt party holds the piece that belongs to the corrupt set, and that piece is the hidden piece. Its holders number $`N - T + 1`$, three for 3 of 5, and two or more of them may sign together.

## Test and response

Every signer derives two vectors from its pieces. One goes into the test, the other into the response.

To build the first, the signer divides each piece equally among the holders of that piece who are in the signer set and sums the parts allotted to the signer. It subtracts from this sum a public combination of estimates. An estimate is a noisy sum of pieces that a group of parties derives from the seeds its members share. The difference is the signer's rest. The test cancels either the full product of the challenge and the rest or a fixed part of that product, and a short rest keeps the test cheap.

For the response, each piece is rounded to integers and placed undivided in the response of one signer that holds it, the lowest-numbered, which makes every response an integer vector.

The tests and the responses match only once summed. Over the honest signers, the rests add up to the hidden piece plus values the proof reveals, and the undivided pieces carried by those signers add up to the same. At an individual signer, though, the two differ, and a test cancels just the shift it reads. If two holders of the hidden piece sign together and test the full shift, then, estimates aside, each tests half of that piece and one of them puts all of it into its response. That signer's response is biased toward the half its test did not cover, and the other signer's response is biased away from that half by an equal amount. Neither response may be shown individually: the two biases cancel only in the sum.

## Masks and a common view

Every pair of parties holds a pair key, and from it the two derive masks that cancel when the responses are added. Each response is hidden by the masks, while the sum stays visible. The masks are computed modulo $`2^{20}`$. This is enough, since a valid $`\mathbf{z}`$ lies within $`\pm 2^{19}`$.

Commitment is unchanged from the fixed set. A signer commits in two stages, a grid point followed by a refinement, and its top bits stay closed until the message is bound. A variable signer set, however, lets a coordinator present two honest signers with different views of the session, with different offsets, sums or messages. For this reason, when a signer opens its top bits it also sends every other signer a tag. The tag is a hash of the signer's entire view of the session, keyed with the pair key the two share. A signer runs its test only once all tags match. As a result, the accept bits depend on a single view common to all honest signers, and the last honest signer to open its top bits keeps the challenge fresh. Because the masks are keyed on that view and on the hash $`\tilde{c}`$ from which the challenge is drawn, they cancel only between signers that derived the same hash.

Of [the six steps of a session](../../specs/rime-capped.md#9-a-session), four change: Open names the signer set, Reveal adds the tags, Sign checks them and tests the rest, and Respond adds the masks.

## Security argument

The argument mirrors the one for the fixed set. It takes key generation from [the ramp](rime-wider.md#a-ramp-key-under-an-honest-majority) and handles all holders of the hidden piece jointly. It is for static corruption and classical queries, and covers neither the strong form nor bound sessions.

- The simulator first draws the sum of the honest responses and performs a single rounding for that sum.
- The release of an attempt is its last honest response, which makes the sum visible. If the tests cancel only a fixed part of the shift, each release amounts to one hint, that is, a noisy view of the hidden piece. One slot serves this hint, reserved in the budget of precision of the honest signer that passed Open last. The budgets of all $`N - T + 1`$ holders add up, and the widths of the key must leave room for their sum.
- A party holds a separate rest per signer set it belongs to. During key generation, the key check tests every one of these rests on the same sample of challenges. If a test fails, the run ends, because the pieces are shared and no single party can redraw. Anyone can force new runs, and each doubling of their number costs a bit.

The argument's overhead lies in the counts. Each release uses up one response at every honest signer. Parties count independently. The corrupt parties can sign with one holder of the hidden piece after another, and two signer sets need not have any honest party in common. Hence the argument pays $`N - T + 1`$ times the counts of one party, of responses and of attempts. At 5 of 9 this factor is 5, just over two doublings of the cap.

Flooded keys, [Whiteout](../test-skipped/flooding.md)'s for instance, do without a test and drown the shift in noise. For them [such a division is forced](../walls/leaks-and-counts.md#a-budget-shared-by-all-quorums). Here that bound offers guidance only for the part of the shift left untested.

## Comparison with other designs

The natural baseline is Rime under a cap, meaning Rime with [accept bits sent first](rime-shorter.md#accept-bits-before-responses) and its constants resized for the cap. Two further techniques are available to it. A [shaped nonce](rime-shorter.md#further-optimisations) adds a small random multiple of the share, which widens the nonce where the shifts lie. A [centred row](../test-hidden/fewer-attempts.md#centring-one-row-of-the-commitment) steers one polynomial of $`\mathbf{w}`$ to the centres of its cells by means of a reduced basis. At those centres it needs few of the signature's hints.

Only small groups are considered here: all signers but one are corrupt, no helper is present, and signing uses hashes as its only machinery. Measured in bytes sent by each signer, this design lies at or below Rime under a cap in [a cost model](../../code/calc/variants/rime_capped_any.py), at each size and cap for which the model has a price. With Rime using both techniques, that holds for caps up to $`2^{30}`$, and at 3 of 5 on stock pieces the two come out even. No theorem exists for Rime under a cap at these constants. The model withholds from Rime the masks, schedule and widths of this design, and these could close the small gap at 3 and 4 signers, and at 5 of 7 on stock pieces.

Which assumption the core relies on depends on the pieces. With Gaussian pieces it sits at [rung 3](../ground/assumptions.md), MLWE at widths that differ from ML-DSA-65's. Stock pieces retain the instance of ML-DSA-65 itself, which is rung 2.

The advantage disappears as groups grow, and on Gaussian pieces two designs pull ahead.

- [Glaze](../test-hidden/glaze.md) replaces the local tests with one joint test, and its machinery sits on rung 4a. With a cap of $`2^{24}`$, it [sends less](../../code/calc/variants/rime_capped_any.py) once there are nine or more signers.
- [Graupel with tokens](../test-hidden/graupel-turns.md) has no cap and has its machinery on rung 4b. For caps of $`2^{18}`$ or more, it [sends less](../../code/calc/variants/rime_capped_any.py) from seven signers upward.

With the unmodified ML-DSA-65 verifier, this design cannot reach large groups.

## Limits

- The counts must never roll back at any party, and they must not be kept by more than one process at a time, since processes running in parallel could spend one count twice and go past the cap. The [limits of the fixed set](rime-capped.md#limits) on restores, clocks, cloned sessions and steps without approval are in force here too. [Section 9 of the specification](../../specs/rime-capped-any.md#9-what-the-caller-must-ensure) enumerates what the caller is responsible for. Access to a party suffices to spend its count of attempts with no approval, and $`N - T + 1`$ spent parties bring the key to an end. A party that loses its counts drops out, and the others go on while $`T`$ remain.
- Approval by one honest party is enough for a message to count as approved, and within a session one approval can lead to up to four signatures. When $`f`$ parties are corrupt, demanding $`T - f`$ honest approvals multiplies [the bound](../../proofs/rime-capped-any.md#2-model-and-theorem) by $`\binom{N-f}{T-1-f}`$.
- Each party stores its signer's records of key generation on disk permanently, even if a clock does the counting. A cloned or reset run of key generation that lacks these records, or runs on a second disk, starts the same key over with new counts. If every honest run is hit this way, [one corrupt party can plant a key](../../specs/rime-capped-any.md#7-counts).
- Secrecy reaches further than in the fixed set. The masks, the pair keys and any response stripped of its masks must never be disclosed. A party loading its stored seeds authenticates them with a mac: altered seeds would have its groups draw new noises on one and the same hidden piece, and averaging these over many loads narrows that piece. Nothing of this kind guards the party's lasting seed, its counts or its records, so nobody else may write them or read the seed. All parties must derive the same values from the same seeds and views: no step tests that a group draws one noise, and a second noise narrows the hidden piece in the same way. It takes only one fault skipping a nonce for the co-signers, who know their masks, to recover from one response the share with which a signer answers. No step looks for faults in a pair key of signing or in a response, so a bit flipped where a pair key is read can go undetected and, at $`T = 3`$, leave a response unmasked. A bit flipped inside a step of key generation can leave $`T - 1`$ cheaters holding the whole key.
- No party is identified. A false contribution to key generation ruins the key or grants its sender [a veto](../../specs/rime-wider.md#9-limits). A false response ruins the session.
- Against adaptive corruption, security drops by $`\log_2\binom{N}{T-1}`$ bits, which is 3.3 at 3 of 5 and 7.7 at 7 of 10. This covers forgeries on a message for which fewer than $`T`$ parties approved or are corrupt by the end. The finer notion that counts single attempts as released takes [the same factor](../../proofs/rime-earned-properties.md#3-adaptive-corruption), on rows with a test and if a party that breaks a premise on its counts, state or bytes is taken as corrupt.
- A spare session is tied to one signer set. Steps after the first, Commit, wait until the set is known.
- The seeds and the key check scale with $`\binom{N-1}{T-1}`$ (84 at 7 of 10, 924 at 7 of 13). Running time bounds the sample of challenges the check runs on, and as groups grow, a smaller sample means more bytes.

## Credit

The replicated short pieces come from [del Pino et al., 2025](https://eprint.iacr.org/2025/871), since withdrawn in favour of its successor [Hermine](https://eprint.iacr.org/2026/419). The authors attribute an earlier use, in decryption, to [Bendlin and Damgård](../../references.md#bd10). Local tests on such pieces come from the paper [Finally!](https://eprint.iacr.org/2025/872), and those for the stock verifier from [*Mithril*](https://eprint.iacr.org/2026/013).

Both the pairwise masks that cancel in the sum and the tags with which signers confirm one view come from [threshold Raccoon](https://eprint.iacr.org/2024/184) (section 2). [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496) and [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033) key the masks on the session's content.

The precisions of estimates and hints (their inverse variances) add up the way they do in [Kim et al., 2023](https://eprint.iacr.org/2023/623) (Lemma 7), and through a matrix the way they do in [Espitau, Niot and Prest, 2024](https://eprint.iacr.org/2024/959) (Lemma 1). Estimates and key generation are taken over from [local rejection for larger groups](rime-wider.md). Masked responses use the short modulus $`2^{20}`$ of [helped Whiteout](../test-skipped/whiteout-helped.md). For the remaining sources, see [the page on the fixed set](rime-capped.md#credit).

Related pages: [the fixed set](rime-capped.md), [local rejection for larger groups](rime-wider.md), [further levers](rime-capped-levers.md), [caps for other signers](../across/longer-caps.md).
