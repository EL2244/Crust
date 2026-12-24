# Earned responses for small groups, all-sign groups and ramps

Earned responses and masked sums, two techniques developed for Rime at 17 of 25, are applied to three other settings: small groups, groups in which all parties sign, and ramps. The page builds on [earned responses](rime-earned.md) and [earned responses on a menu](rime-earned-nearer.md).

A *local test* has each signer check its own part of the response before revealing it. A signer's *piece* is a short part of the key that is private to it. A signer responds with a nonce plus the *shift*, defined as the challenge multiplied by its piece, and its test rejects any response that could reveal the shift. An *attempt* pairs a nonce with a challenge. A signature requires an attempt that all signers pass, which makes the number of attempts needed grow exponentially with the number of signers. [Rime](rime.md) works in this setting.

Our designs at 17 of 25 keep this growth down with two techniques.

- **Earned responses.** A *release* is the revealing of a response. A signer may release a response only against *credit* that its attempts have earned. The tie between releases and attempts lets the proof cover $`2^{44}`$ attempts of each party although no party keeps a count. A long shift is also charged at its mean over challenges rather than at the worst challenge.
- **Masked sums.** Masks that sum to zero over the signers hide the individual honest responses and leave only the sum visible. If two or more signers are honest, each of them has only part of the key to hide, and the tests can be looser.

Neither technique is tied to the size of the group. We apply both in three other settings, each a cell of [the map](../../map.md#testing-locally). A setting is given by who signs and how many parties may be corrupt. All three leave ML-DSA-65's verifier unchanged.

1. **Small groups.** Any $`T`$ of $`N`$ sign, and $`T - 1`$ may be corrupt.
2. **All sign.** All $`N`$ parties sign, and $`T - 1`$ may be corrupt.
3. **Ramps.** Any $`T`$ of $`N`$ sign, and at most $`f \le T - 2`$ are corrupt.

Each form here, like earned responses at 17 of 25, is sized for $`2^{44}`$ attempts of each party, which falls short of the $`2^{60}`$ attempts or more of a long-term key. Unless stated otherwise, corruption is static in all three settings, a session aborts on any deviation, and no cheater is identified.

## Small groups: joined answers

Earned responses split a signer's answer into two steps. For each attempt the signer first sends an *accept bit* saying whether its own test passed, and it sends responses later. The proof counts an accept bit as a release from the moment it is sent, whether or not a response follows, so an announced attempt counts as signed. The resulting security notion is weaker than [Rime's](rime.md#security), under which an attempt is counted only after it has been answered.

When the group is small, most accepted attempts get an answer anyway, leaving little to gain from separating the two steps, and we send the bit and the response in one reply. Within a session the coordinator lists some attempts. The signer answers each listed attempt with either a zero bit or a set bit accompanied by its response, and, no matter which bit it sent, erases the attempt in the very act of replying. Any later list in the session is held to the challenges fixed at the first, as one nonce tested under two challenges could disclose the signer's piece. We refer to such replies as *joined answers*. Each test gets its random coin from a fresh secret of the signer's session and from the attempt's number, never from where the attempt stands in the list. A coin shared between attempts would show in the proportion of set bits, and weighting the responses by that proportion would uncover the piece. A public coin uncovers it too. An attempt now leads to one response at most, which makes the number of attempts a cap on the number of responses, and no credit or count is tracked.

In this form a forgery is a signature at any challenge input left unanswered. When there are $`T - 1`$ cheaters, this coincides with Rime's *released* notion. Under MSIS it becomes Rime's *strong* notion, which also counts two signatures on one input as a forgery.

Counting by answers does without a guess in the SelfTargetMSIS bound, given that the accept bit of an attempt that never appeared on a list goes unseen, as in Rime. In that bound the two-step form of earned responses gives up [around 40 bits](../../proofs/rime-earned-properties.md#2-the-strong-form), unless each signer holds back a few responses at random.

The notion has these further properties.

- With fewer than $`T - 1`$ cheaters and $`N \gt T`$, the bound sums over the several sets of $`T - 1`$ parties that could contain them, at a small loss.
- With fewer than $`T - 1`$ cheaters and $`N = T`$, the sum is over the honest parties instead, and the strong notion is left open.
- Adaptive corruption costs a guess of the final set of cheaters, as [in the base design](../../proofs/rime-earned-properties.md#3-adaptive-corruption).
- A signer's consent to sign a message is an *approval*. In any session that uses it, one approval can result in as many signatures on its message as the session has attempts.

[The specification for two counts](../../specs/rime-capped-any.md#3-parameters), a capped form of Rime, gives four parameter sets in integers for $`2^{44}`$ attempts. The two at 3 of 5, rows 16 and 17, work without any count, and joined answers take all their values but the counts and the length of a session. Its sets for $`2^{20}`$ to $`2^{30}`$ signatures keep their counts. A key serves joined answers alone, and every other form refuses it. One of the two sets uses stock pieces, drawn as in unmodified FIPS 204, and its security is based on the same lattice problems as ML-DSA-65 (rung 2 on our ladder of assumptions, which runs from the standards themselves at rung 1 to problems with no known reduction at rung 4b). The second has *grid pieces*, Gaussian on a fine grid, and is based on MLWE at a different distribution (rung 3).

The form is sized for $`2^{44}`$ attempts, and Rime is proved for $`2^{64}`$ sessions. Part of the gain over Rime is due to the lifetime and not to joined answers, for a shorter lifetime loosens a local test in any form. The form also has three rounds before the message, compared with Rime's one, and a key check lasting minutes at set-up. At 3 of 5, a group larger than the threshold brings no gain.

## All parties sign

In this setting every one of the $`N`$ parties signs and no more than $`T - 1`$ are corrupt. That leaves at least $`N - T + 1`$ honest parties, or nine for 17 of 25. Every party holds a single short part of the key, and its test covers that part and nothing else. Taken together, the honest parts hide the key. Since the masks expose nothing beyond the sum of the honest responses, the individual tests can be loose.

On a dealt key, [the all-live signer](all-live.md) already works this way, yet it charges the shift at the worst challenge. The all-live signer with earned responses instead charges it at the mean over challenges. Its key check covers a party's single part rather than one vector for each signer set, and its key generation does without a dealer.

There are three ways to produce the parts.

- *Own parts* (rung 3). Each party samples its part from an individual seed.
- *Dealt parts* (rung 3). The parts are made shorter by a dealer, who builds them around [a common vector](correlated-parts.md).
- *Stock pairs* (rung 2, for $`N = 2T - 1`$). For every polynomial of the key, the parties are split into pairs plus a single triangle. A stock polynomial is held by each pair and by each side of the triangle, and its two holders each test one half of it.

Five parties form one triangle and one pair, and three of them are honest. Two honest parties then sit either in the triangle, where they share a side, or in the pair. Whichever happens, some stock polynomial has only honest holders, and the cheaters do not know it.

Since this form retains the two steps and the credit, the weaker notion applies, under which an accept bit counts as a release.

The other option is [the all-live signer](all-live.md) on matched tables and [correlated parts](correlated-parts.md). It requires a dealer. A proof that charges only for the releases of honest signing also requires a count of those releases. With own parts, the present form requires neither. *Joint tests*, where the group applies one test to the full response, perform better as the group grows.

- [Pingo](../test-hidden/pingo.md), a joint test checked on shares, has lower outgoing traffic. It requires an honest majority and a preprocessing mechanism, however, and every signer receives more.
- [Glaze on a menu](../test-hidden/glaze-menu.md) is a joint test with proof-checked inputs and a single key carrying a parameter set for each possible size of signer set. At 17 of 25 its traffic is lower in both directions. No dealer is needed, and its key can be used by any 17 parties. On the other hand, it depends on machinery on rung 3 or 4a, a set-up of tens of megabytes, a large store for the engine key, and signer records on disk.
- Stock pairs, which presuppose an honest majority anyway, match Pingo only at 3 of 5.

## Ramps

In this case any $`T`$ of the $`N`$ parties may sign, with no more than $`f \le T - 2`$ corrupt. This guarantees that every signer set includes at least $`T - f`$ honest signers (nine when 17 of 25 sign and eight cheat), and a signature has as many honest approvals behind it. A set with more honest signers has a masked sum that hides more, which permits looser tests for each signer.

On a ramp, earned responses are built on [the ramp key on small groups](../test-hidden/glaze-ramp-groups.md), a key that requires no dealer and only a small number of seeds. A signer's *rest* is the part of the key that its test has to hide. With this key, each rest is a weighted sum of *copies*, that is, of wide random vectors derived from seeds held jointly by groups of parties. Any copy the cheaters do not have is held by many honest signers, and because their masked sum hides it, each rest remains short.

Because the argument needs no honest majority, a key can be tuned to a single signer-set size with half or more of the parties corrupt. Any 21 of 25 with sixteen cheaters is one example. Like the all-sign case, this one retains the credit and counts an accept bit as a release.

Operating the ramp carries two ongoing costs. First, each signature requires a search by the coordinator, and that search grows expensive at 21 and 23 signers. Second, the post-message rounds assume sessions set up beforehand for that signer set. A new set lacks them and needs many more rounds. [Eager answers](corner-rounds.md#local-tests-with-eager-responses), in which some attempts are answered at once, spend bytes to save rounds.

Against [Rime on a ramp](rime-wider.md), which lacks earned responses, this form gains from charging a shift at its mean and from its shorter life. If more machinery is acceptable, Pingo and [Frazil](../test-hidden/frazil.md), whose nonces come from a preprocessing mechanism, send fewer bytes.

Under ML-DSA-65's verifier, any 17 of 25 with sixteen cheaters is still beyond what local tests achieve. A *menu* of local tests is one key holding a parameter set per signer-set size. It costs a great deal at exactly 17 signers, and it becomes cheaper only when more attendance is guaranteed, as with any 21, any 23 or all 25. Two other designs serve this case, each on a key of its own: [Glaze on a menu](../test-hidden/glaze-menu.md), and [unaided Moulin](../test-hidden/moulin-unaided.md), a single circuit run only by the signers.

This agrees with [a lower bound for this approach](../../proofs/lower-bounds/reject-earned.md#3-figures-open-steps-and-credit). The bound covers key-free proofs, in which the simulation never uses the secret key. It is much lower than the menu's cost but points the same way.

## Matched tables instead of a key check

Up to this point each signer has applied the *plain test*. A key check at set-up, which is a long computation at every party, lets that test be relaxed. The aim of matched tables is to make the check unnecessary.

Because the plain test rejects only deep in a tail, the accepted responses deviate slightly from the target distribution. Viewed through moments, this difference has its high-order moments damped well by the masks, while its low-order ones survive. A [moment-matched table](stretching-local-rejection.md) chooses the acceptance probability so that the low-order moments cancel, which moves the difference into high orders that the masks suppress.

The test gives each response a score relative to its shift. A table of this kind requires that score to have a fixed variance. Because shifts differ in length, each one is extended to a public length by a secret pad. Earned responses with matched tables hold [one table per length](rime-capped-term.md), two or three of them at a single acceptance rate. Almost every shift falls under the first table, and the argument takes the others into account according to their share.

The tables gain most where many signers are honest, since the masks then suppress more of what a table leaves, and least where most signers cheat.

The tables are limited in the following ways.

- Each table is tied to a single parameter set.
- Open questions remain for stock pairs and for sets with fewer than seven honest signers. The masks carry more of the test than under the plain test: a set sized for nine honest signers loses many bits of security if only seven are honest.
- Because length, score and pad are secret, an implementation must not leak them through its timing.

## Which counts can be replaced by credit

Rime's *capped forms* bound the signatures a key may produce, and they keep counts at every signer. Earned responses eliminated two of these counts. Whether the other forms can drop theirs depends on how the count enters the proof, and it can enter in three ways.

- *A bound on work*, for instance on attempts or batches, translates into a count within the security game that no party keeps.
- *A bound on responses relative to attempts* becomes a credit.
- *A bound on a sum of leaks* comes up when a test leaves part of the shift unhidden. The running total is tracked by a [ledger](rime-capped.md#testing-part-of-the-shift). Credit yields this bound only when that part is too small to matter.

An attack underpins the last case. If the test of a single honest signer leaves a fixed part of the shift unhidden, [a least-squares fit](../../proofs/rime-earned.md#9-the-other-forms-under-counts) recovers that part from ideal releases, regardless of the ratio of responses to attempts that the signer maintains. For this reason credit cannot cover a leak of this kind. Keys that depend on a ledger continue to expire, and the same holds for keys hidden by heavy noise flooding.

Two more capped forms can drop their counts, each by a sketch.

- [A term of signs](rime-capped-term.md), on parameter sets with no ledger and on the premises of that form. The credit bounds the responses. The tests on the attempts of one term stay, and the test of the credit and the charge join that act. Batches become a count inside the game, and since they need no approval, the program that hosts a party rations them.
- [A basis and a third stage](rime-capped-levers.md), on parameter sets with no ledger. Both change only steps before the message, so the credit rises and falls as in the base design. The third stage keeps its open premise.

## Limitations

- *Lifetime.* The argument covers up to $`2^{44}`$ attempts by each party, but signing is not cut off there. Signatures can involve many attempts, so $`2^{44}`$ attempts cover fewer signatures, and far fewer in larger groups. Past these sizes the loss grows fast. Any attempt can be opened without approval, so the program that hosts a party must ration openings.
- *Dependence on masks.* Where several signers are honest, the tests are loose only because the sum alone shows, [as on a menu](../../proofs/rime-earned-nearer.md#more-signers-than-the-threshold). There is no proof for a response revealed without its masks. Pairwise keys, masks and unmasked responses must stay secret for good, which leaves cheaters unidentified. [Forced draws](rime-forced.md), a version of the base design that identifies cheaters on ML-DSA-87's verifier, is stated for the key of the base design only.
- *Participation.* In the all-sign case, signing under the key stops if even one party is absent or deviates, and a smaller set has no slower path to fall back on. A ramp has exactly $`T`$ signers, and coverage ends at $`f`$ cheaters.
- *Security margin.* The parameter sets match the security level of a stock key or fall marginally short of it. Honest runs sometimes fail a key check, and one bit is lost with each doubling of the number of key-generation runs.
- *Key generation.* One party can come out of key generation holding a veto. Any dealer is a trusted party, and its check cannot be reproduced.
- *Inherited limits.* A cloned or reset session gives a key part away, security against quantum queries has not been settled, and [the limits of the base design](rime-earned.md#limits) apply unchanged.

## Related work

[Finally!](../../references.md#finally) introduced local tests on short pieces. [Borin, Celi, del Pino, Espitau, Niot and Prest](../../references.md#tsr25) adapted them to ML-DSA, in work later continued as [Mithril](../../references.md#mithril), and Rime follows Mithril's structure. Rime's masks are those of [Threshold Raccoon](../../references.md#raccoon-t). Small groups, ramps and the all-sign case use zero-sum masks from section 3.1 of [Katsumata, Reichle and Takemure (2024)](https://eprint.iacr.org/2024/1033). [Small groups](../across/small-groups.md) collects the designs with the fewest rounds under an honest majority. Sizes of other forms for fewer sessions are in [longer caps](../across/longer-caps.md).

More detail is in [earned responses](rime-earned.md), [the other forms under counts](../../proofs/rime-earned.md#9-the-other-forms-under-counts) and [the lower bound for this approach](../../proofs/lower-bounds/reject-earned.md#3-figures-open-steps-and-credit).
