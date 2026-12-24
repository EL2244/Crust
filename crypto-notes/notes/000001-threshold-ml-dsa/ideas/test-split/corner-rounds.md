# Fewer signing rounds against 16 of 25 corruptions

A group in which 17 of 25 sign, with 16 corrupt parties and no helpers, can trade bandwidth for rounds, and the sections below show how. They also give lower bounds on the rounds that designs of this kind require. The material follows on from [the bound on rounds](../walls/rounds.md), [Rime with earned responses](rime-earned.md) and [Glaze with commitments by one sample](../test-hidden/glaze-lasting-samples.md).

After its commitments go out before the message, FROST completes signing in one round. ML-DSA signers [need two](../walls/rounds.md), as one round leaves room for corrupt signers to run a birthday search on the hash that outputs the challenge. There is no way for a design to get past that bound except by [paying in another form](../walls/rounds.md#ways-around-the-bound). The choices are another 155 bits of binding on ML-DSA-65 (157 with [a hashed factor as the sole selector among commitments known in advance](../../proofs/lower-bounds/rounds-factor.md#1-a-free-field)), 123 (126) on ML-DSA-87's verifier held to ML-DSA-65's level, a hash computed in secret, or a salt supplied by an honest client.

Among designs that avoid FHE, the two that come closest to [the target of kilobytes and milliseconds under one key](../across/open.md#cheap-signing-with-a-dishonest-majority) both run to well over two rounds. A *local test*, as used in Rime with earned responses, is one where each signer applies the rejection test to the nonce share it holds. Glaze with commitments by one sample has the signers run one *joint test* between them. With a signer set prepared before the message, the constructions here get by with two or three rounds. Local tests manage two or three as well when the signer set is named at the same time as the message. For the joint test the figure is then seven to nine in the form with hashed projections, and eight to ten in the other form.

## Approach

In these designs, most rounds go to waiting until it is known which attempt will sign, or which signer set will sign it. An *attempt* pairs one nonce with one challenge. The constructions below spend bandwidth to save rounds. Each signer sends early anything that might be needed, and a good part of it goes unused.

Here is an example. An attempt passes with probability 1/7, and the attempt that passed is proved in the third of four rounds. If each signer proves eleven attempts before any verdict is public, the third round is called for only when all eleven fail, an event of probability $`(6/7)^{11} \approx 0.18`$. The mean number of rounds goes from four to 3.2 or so. For 17 signers, eleven is close to the minimum. With independent attempts, one proof for each and no sign before the scores of which attempts pass, a mean of 3.2 calls for [10.7 or more](../../proofs/lower-bounds/joint-rounds.md#2-eager-proofs) such attempts on average.

Rounds after the message get counted two ways. The *path* counts the rounds taken when the first attempt signs. The *mean* (3.2 in the example above) adds in the rounds spent on repeated attempts.

Signer sets come in two kinds:

- *prepared*: the set has its spare sessions, or its pool of coins, ready before the message;
- *new*: the set is named at the same time as the message, which rules out doing anything in advance that depends on who the signers are.

## Setting

The rest of the setting is inherited from the two designs the constructions start from. Corruption is static. The group's single key is sized for $`2^{44}`$ attempts by each party, below the $`2^{60}`$ or more of a long-term key, and nothing counts the attempts. That puts the constructions among the [variants limited in attempts](../test-hidden/glaze-sized.md), and they fall short of the target itself, which calls for a long-term key. The technique for saving rounds is the part that transfers to a long-term key.

The constructions are built chiefly for ML-DSA-87's verifier and sign with [the narrower key](../test-hidden/glaze-narrower-key.md). That verifier accepts this key, even though estimates place its security at the level of ML-DSA-65, beneath category 5. The joint test can also be used with ML-DSA-65's verifier. With that verifier, the argument for local tests covers only keys on which any 21, any 23 or all 25 parties are promised to sign. Even then it covers them only in combination with the two-stage opening described below, using no list and no packed shares. With local tests on this verifier, an attempt is taken as signed as soon as the honest signers have all set their accept bits. This is the weaker notion of [accept bits first](rime-shorter.md#accept-bits-before-responses). Counting signed attempts by responses instead would leave security under ML-DSA-65's level unless every attempt is eager.

The arguments for local tests below are sketches. The forms of the joint test are proved for [four rounds](../../proofs/glaze-samples-checked.md), [three rounds](../../proofs/glaze-samples-eager.md) and [new sets](../../proofs/glaze-samples-short.md).

## Local tests with eager responses

The base is the session of [earned responses](rime-earned.md), taken from [Rime under two counts](rime-capped.md), where many attempts run in parallel.

In ML-DSA the challenge comes from hashing the high bits of the commitment. HighBits splits the range of a coefficient into 16 *cells*: the high bits identify the cell, and the low bits locate the coefficient inside it. When a group signs, its commitment is the sum of the signers' commitments. The signers each round their commitments to a grid at random, and the rounding error acts as noise that helps hide the key. The wider the noise, the better it hides the key. Near the edge of a cell, however, it costs hints.

A session proceeds in six steps:

1. The signers commit to their nonces.
2. After the signers open their low bits, the coordinator picks a public *offset*, a value that is added to the summed low bits and pushes the sum away from the edges of the cells.
3. The signers *refine* any coefficient still near an edge, rounding it once more onto a finer grid with narrower noise.
4. A signer opens its high bits only after its application has approved the message for this key, and it forms $`\mu`$ itself. The high bits fix the challenges.
5. For each attempt, a signer sends one accept bit.
6. On an attempt accepted by all signers, all of them respond.

Steps 2 and 3 make up the two stages of the opening, a stage for each width of noise. Since a prepared set gets through steps 1 to 3 before the message, a session that signs spends three rounds once the message is in.

**Signing in two rounds.** Some attempts are labelled *eager* by a public rule that is fixed in advance. Each signer applies the rule itself, once for a session and before it reads any coin of its tests, and no request names the eager attempts or their number. For an eager attempt, steps 5 and 6 become one: a signer that accepts it sends its response with its accept bit. When an eager attempt passes at all signers and the summed response stays within the verifier's bounds, two rounds suffice. If not, the signers fall back on the other attempts.

Unanimous acceptance of the same eager attempt is rare. If each signer [accepts about three attempts in four](../../proofs/rime-earned.md#6-rows-and-prices), all 17 accept the same one with chance about $`0.75^{17}`$, near one in a hundred. The upshot is that a session needs hundreds of eager attempts, each with [a response from every signer that accepts it](#lower-bounds-on-rounds).

**Security.** When responses are earned, the coordinator decides which attempts to request. What it can collect is limited by a [*credit*](rime-earned.md#replacing-the-counts-by-a-credit): every response is drawn from this credit, which goes up with each opened attempt and down with each response. Eager responses leave the credit untouched. Exempting them is safe because:

- eager responses stay hidden under pairwise masks until all honest signers have answered the same attempt;
- the rule that picks eager attempts never reads a secret coin that decides a test, so it cannot favour accepted attempts.

In outline, a proof then pays for an eager attempt only with the probability that all honest signers accept it.

The rules of the base stay. Before a signer forms a challenge, it tests the seeds of the others against the commitments that it kept, and a tag from each other signer on its own view. It keeps these seeds, tests each attempt once, and in the same act erases each attempt that it answers or rejects. It sends no response if the stream for a mask runs short. [Without these rules](../../proofs/rime-earned.md#7-what-dropped-rules-give-away-and-measured-costs) a nonce can be tested twice, or a response can leak the signer's share.

Exactly 17 signers is the hard case. Of these, 16 may be corrupt, leaving one honest signer alone, and that signer accepts most attempts. Its test is tightened to keep the proof's loss on eager attempts small, and more attempts are needed in exchange.

**Variants.**

- *Packed shares.* Once there are more than 17 signers, at least two are honest, and the set can then send the low part of the summed response as packed shares. That low part is the residue of the response modulo a prime near $`2^{14}`$. Each value a signer sends packs two to seven coefficients, and never more than the least number of honest signers in the set. The shares need nothing beyond pairwise keys, but they take a key made for this form, and a set that is fixed when the signers commit. A nonce is drawn on a residue class that is formed from pieces under the pair keys and one secret piece of the signer. Each piece is derived from the signer's state and the attempt, since two signatures on nonces of one class give the key.
- *A message announced in advance*, as with a proposal before a vote. The high bits are opened and the accept bits sent at the announcement, and one round comes after the approval.
  - Eager attempts are excluded here, because an eager response would go out before the approval.
  - A signer responds only once its application has approved, for this key, the message that its state kept from the announcement. The parameter set of the state fixes whether a session may run on an announcement, and no request changes it. If one of these rules is dropped, a lying coordinator obtains a signature on a message that nobody approved.
  - Step 4 runs with no approval here, so the accept bits are sent without one, and the proof loses a factor close to the total number of answered attempts. A key that permits announced messages at all incurs this factor across all of its sessions. The term hit by the factor is the one for SelfTargetMSIS. [The estimated margins](../../security/margins.md#variants) place this term more than 54 bits above ML-DSA-65's level for earned responses on the narrower key, which leaves room for a count in the region of $`2^{44}`$. On ML-DSA-65's verifier, by contrast, the term is [within 7.7 bits](../../security/margins.md#signing-under-a-hidden-standard-secret) of the level, so ML-DSA-65 has no room to absorb the loss.
  - So that the one round usually yields a signature, the coordinator gathers two accepted attempts.
- *Direct links.* Where signers can reach one another directly, steps 4 to 6 span four [network delays](../walls/rounds.md#commit-then-open-and-network-delays), equal to two rounds through a coordinator, and an eager attempt spans three. These counts hold for two-stage variants that keep no credit and rely on capping the number of responses in a session.

## Local tests for a signer set named with the message

Even for a new set, the first messages can be prepared in advance if they read nothing about the set. Packed shares and [a shaped nonce](rime-earned-nearer.md) do read it. The coordinator withholds the first messages until the set is named. The obstacle lies in steps 2 and 3. The offset and the refinements are chosen on the basis of the sum over the signers, and that sum is unknown before the set is named. Let the nonce shares, the accept bits and the response be as in [the bound on local tests in two rounds](#lower-bounds-on-rounds), and add four conditions: no signer runs on the coordinator's machine, no value is opened before the set is named, no refinement is fixed before it is sent, and a response reads the input of the hash only through the challenge. In that setting, and at sizes where the birthday searches cost less than the security level, the path stretches to five rounds, or four if every attempt that may sign is answered at once ([Corollary K7](../../proofs/lower-bounds/local-rounds.md#5-which-steps-merge)).

Three variants cut the path to three rounds, or to two when an attempt is eager. They all dispense with step 3 and work in a *single stage*, whose noise has one width. They differ in when the low bits are opened. In each, a signer tests that the named set has the size of its parameter set, distinct members and itself among them, and takes it only on its application's approval of the set, before it forms anything from its key for that set. It opens its high bits only on an approved message, as in step 4.

**Everything opened with the message.** Each signer opens all of its commitment, both low and high bits, alongside the message. A coordinator that picked the offset at that stage would be picking among challenges. The rule for the offset is therefore public, and each signer applies it.

Having one stage forces narrower noise, and with it more attempts. The upside is a key check that costs little. A *key check* is a one-time verification that the key suits the design. It bounds how frequently the challenge times a signer's *remainder* (a short vector the signer derives from its seeds) is long relative to the noise. Two stages make the noise depend on which coefficients were refined, while one stage gives it a constant width. A constant width lets [Rime's key check](rime.md) be used. That check bounds moments of the length and never draws a challenge. The moment check takes in all $`\binom{24}{16} = 735{,}471`$ sets of 17 that contain a given party.

**With a list.** The parties on a list open their own low bits in advance. Later a large set is named from within the list. The coordinator sums the low bits of that set and chooses the offset, and the nonces of list parties outside the set expire.

The proof lets just one set answer a given attempt. A party keeps the list on which it opened, refuses a list that is too long for the overlap below, and takes one set for a session, which must lie inside the kept list. The proof then requires any two sets that might answer to have an honest party in common, and when 16 parties are corrupt the overlap needs 17 parties. Two sets of 21 drawn from 25 overlap in at least $`21 + 21 - 25 = 17`$ parties, which is enough for a list of 25 to work with any set of 21. The same argument lets a list of 21 work with any set of 19.

This variant makes the simulator's task harder. Because the simulator forms its commitment from the challenge $`c`$ it will program, it has to settle on $`c`$ at the opening of the low bits, before the set is known. It *plants* $`c`$ on one honest party, and that party's share bears all of the term $`c\mathbf{t}`$ that ties commitment to response. In this term $`\mathbf{t}`$ denotes the honest parties' portion of the public key. Such a plant works for any set that includes the party. Of the 25 parties on a list, nine are honest, and in the worst case a set of 21 contains $`21 - 16 = 5`$ of them. If the honest party is picked at random, the plant is good for such a set with probability 5/9. The simulator's readiness has to match the rate at which these five all accept. Some plants are also lost to its own rejection step, which corrects the centre of the response for the set. Against that loss, 5/9 is a narrow margin.

The second kind of plant gives each of the nine honest parties one fifth of $`c\mathbf{t}`$, modulo $`q`$. When a set has exactly five honest parties, their five fifths sum to the term in full. One plant goes with each attempt, and its kind is chosen at random. In outline, the simulation goes through provided the probabilities that the plants require for their sets sum to at most one.

**Without a list.** Here the first message carries the low bits, and no link exists between one party's message and another's. Each honest party therefore draws its plant at random, independently of the others. A plant is usable only when no other honest signer of the set holds one. The simulator may then serve fewer attempts than the signers would accept. A common coin closes the gap by cancelling a fixed share of the attempts, which covers those that the simulator cannot serve. Each signer forms it as a hash of its view, of the committed seeds of all signers and of the attempt, so nobody knows it before the last seed opens, and a cancelled attempt is not tested.

## The joint test with preprocessed coins and early proofs

In [Glaze](../test-hidden/glaze.md#the-joint-rejection-test), a signer's *score* is the log-ratio of Gaussian rejection for its response, and the group runs one test on the sum of the scores. A *coin* is attached to each attempt: a secret random value taken from a pool that the signers fill by MPC.

The signers open the coin plus the sum of their scores, and the coordinator *selects* an attempt whose sum is above a threshold, the *level* $`\Lambda`$. A corrupt party might claim a very large score, and to stop this, each score is proved before any response is released. After the message, the path has five rounds:

1. opening the commitments;
2. opening the scores;
3. proving the selected attempt;
4. checking its coin (the *late check*);
5. responses from all signers.

**Four rounds.** The coins are computed from squares and products of shared values, and corrupt parties may cheat in the openings. The late check of a coin gives way to a check, before the message, of the pool as a whole: its squares and products all go into one polynomial, and that polynomial is tested at one hashed point. A false product is visible at that point with all but small probability. The check runs once for a pool, [a refusal ends the pool](../../proofs/glaze-samples-checked.md#2-inputs), and a signer proves the selected attempt and responds only on a pool whose check it has accepted.

**Three rounds.** Before the selection, a signer proves its eager attempts with their scores, and of these proofs the coordinator forwards only those for the selected attempt.

The proofs of Glaze work with $`\kappa`$, a bound on how large the signer's secret key is. With challenges from the coordinator, a signer's refusals could betray $`\kappa`$. Each signer instead derives all of its eager challenges from sums and from seeds, its own seed among them. These have to match a digest that the signer committed to prior to the opening of the commitments. For [parameter sets that allow a score a wider range](../../proofs/glaze-samples-eager.md#4-sent-challenges), the coordinator sends the challenges with its request for scores, and the sums and seeds come only with its request for the response. The signer then runs this check right before its response. Within a proof, each value is committed to by means of a sample. Samples call for fresh public randomness, and eager attempts do not share it.

**New sets.** A new set has no pool. Its coins are first generated in a *session*: a run of [the engine](../test-hidden/glaze-lasting-pool.md#shares-of-a-long-term-key-and-its-square), the MPC that holds a long-term key of its own. It checks its coins late: for a new set, folding would cost two more rounds. Counting from the message, a session followed by signing needs twelve rounds in the form with *hashed projections*, where proofs show shortness on projections derived from a hash, and thirteen in the other form. Both paths can be shortened by two changes.

- *Precomputed strings.* A session's identifier contains a fresh string contributed by each party. The string is not a signing nonce and is independent of the set, so it can be prepared early.
- *Mask products.* Computing a coin multiplies secret bits via masked openings. Normally no layer of products can begin before the layer beneath it has finished. With $`d`$, $`d'`$ opened and $`m`$, $`m'`$ secret masks, the product $`(d + m)(d' + m') = dd' + dm' + d'm + mm'`$ turns linear once $`mm'`$ has been shared. Since no opened value goes into $`mm'`$, it can be computed in parallel with the first products. Afterwards the masked values open in one round, not three. Openings still each need their own mask, and no mask may have its square opened. Otherwise [signs or coins become visible](../../proofs/glaze-samples-short.md#5-what-dropped-rules-give-away), and a known coin discloses the honest signer's score. For the parameters with 17 signers on ML-DSA-65, the chain of products is longer. There the rounds go down from four to two, which leaves each path through a session one round longer than with the shorter chains.

Together, these changes cut the path of twelve rounds to nine and the path of thirteen to ten. In the form with hashed projections, the nine rounds are:

- round 1: samples are sent, and their noise carries the signers' shares of random values;
- rounds 2 and 3: a check that this noise is short, since long noise from a corrupt party would reveal the engine's key;
- rounds 4 to 6: generation of the coins;
- rounds 7 and 8: the proof of the selected attempt and the check of its coin;
- round 9: the responses.

The steps on nonces, up to the scores, overlap with the first five rounds. [Two more changes](../../proofs/glaze-samples-short.md#2-the-steps) save one round each: the noise check can be done in one round, and the first round of the late check can run on each coin before the selection is made. The path of nine is then down to seven rounds, and the path of ten to eight.

**Without a session.** The other option is a pool of [*finished coins*](../test-hidden/glaze-lasting-pool.md#state-prepared-for-sets-named-later), generated in advance by all 25 parties, that any set can use. The pool is kept in memory. [A cloned or reset process loses the key](../../proofs/glaze-finished-coins.md#7-rules-limits-and-open-steps) because it can use the same coin twice. Two sets that might use the same coin need an honest party in common, which holds only with 21 parties online. Smaller sets sign after 21 parties have voted to allot coins to one request. Each pool is of [one of the two forms](../../proofs/glaze-finished-coins.md#1-setting), with or without votes. A key that accepts such pools accepts none of the pools for four or three rounds described above. This path also has seven rounds. Six come from the chain on nonces ([below](#lower-bounds-on-rounds)), which a new set still goes through, and one proves the selected attempt.

## Costs

Saving a round adds bytes, and the added bytes climb steeply as the mean approaches the shortest path, because [ever more attempts](../../proofs/lower-bounds/local-rounds.md#2-attempts-against-rounds) have to be eager. Scripts give the bytes as a function of rounds for [local tests in one stage](../../code/calc/variants/corner_one_stage_costs.py) and for [the joint test](../../code/calc/variants/corner_eager_proofs_prices.py). Here is how the two approaches compare:

- *exactly 17 signers, prepared:* the joint test needs far fewer attempts but takes three rounds or more, and below three there is no choice but local tests;
- *exactly 17 signers, new:* under seven rounds, local tests are the one option;
- *spare signers, new:* each added honest signer loosens the local tests. As the set grows, lists therefore improve relative to the joint test with a session. Their path is three rounds long, compared with seven or more for the joint test.

Their gain over the designs they start from is in rounds. Rime with earned responses and Glaze with commitments by one sample both need many more of them, above all for a new set. The changes to the joint test can also be combined with Glaze on a menu. The result is [Glaze on a menu in fewer rounds](../test-hidden/glaze-menu-rounds.md), which at exactly 17 [needs fewer attempts](../test-hidden/glaze-menu-rounds.md#cost) than the joint test here.

Under a long-term key, the one other construction that has a proof and gets below three rounds is [the whole signer under encryption](../walls/generic.md), which signs in one round. The parameters given for it are those of a faster scheme than the one proved. They are based on assumptions at *rung 4b*, the bottom rung of the map's ladder of assumptions, which holds problems not known to reduce to any studied problem. The proved scheme has no parameters. A large table lets [Graupel](../test-hidden/graupel.md) achieve short means with a long-term key, again at rung 4b.

## Lower bounds on rounds

Each bound is limited to the class of designs it names. They all count the messages that go through the coordinator.

- *In two rounds, [local tests](../../proofs/lower-bounds/local-rounds.md) send many responses.* Let the nonce shares be independent, let no string that two parties share fix a part of one, let the response be the sum of the shares, the key's term and a public offset, and let a signer send one message after the challenges. Let the accept bits be independent too, and let no public value, shared string, part of the key or state of the signer predict those of the others. A signer in round two is then in the dark about what the others accept, and it is obliged to send a response for every attempt that may sign. Barring some other route around the one-round bound, a third round is needed to send fewer bytes, or a fourth delay on direct links. If a signer is co-located with the coordinator, it skips this message and the others send somewhat less as a consequence, but the round count does not move.
- *The high bits come after the refinements.* Let a response read the input of the hash only through the challenge. If corrupt parties could refine once the high bits were opened, they would get to pick among many hash inputs, and [the birthday search](../walls/rounds.md#the-collision-search) from the one-round bound would be back in play.
- *[The joint test](../../proofs/lower-bounds/joint-rounds.md) needs three rounds or more.* Assume that responses travel in the clear or under pairwise masks, that tests run in the clear, that no signer shares the coordinator's machine, and that the one-round bound can be got around only by a second round. The challenges are then known after round one, and round two is the earliest in which scores and proofs can be sent. A proof guards a response only if the signer reads it before responding, and three rounds are the fewest this allows, or four if the selected attempt is the only one proved.
- *Encryption of the response under a hash fails for proofs on samples.* Imagine a response that is sent in the round of the proof and encrypted under a hash of the values a valid proof should produce. Corrupt parties can then test the proof in private, with the consequence that no record is written against them, and they learn the secret digits that the party checking the proof uses, which are short enough to guess. [A run](../../code/calc/security/attacks-glaze-covered-call.py) with one prover and one verifier plays this attack.
- *The chain that a new set runs.* For Glaze, each signer's *latent* (the part of its nonce that enters the score) must be drawn honestly. The chain has six steps, and every step waits on the replies to the step before it: commit to the draws and $`\kappa`$, toss, commit, open, score with proofs, respond. As $`\kappa`$ varies with the set, a new set has to run all six. Omitting a step demands a higher level. [An estimate in a normal model](../../proofs/lower-bounds/joint-rounds.md#3-the-chain-of-forced-latents) indicates that at the level $`\Lambda`$ fixed for honest draws, removing one link discloses the key for most of the links. Suppose commitments are sent in the clear and no substitute for their one-time pad is used. Then a birthday search forges before the message. These estimates leave room for other ways to shorten the chain, for instance running the first two steps in advance for a listed family of sets ([a sketch](../../proofs/lower-bounds/joint-rounds.md#3-the-chain-of-forced-latents)). Let a session make each coin by the steps of the engine, on Glaze's chain of $`n`$ secret signs, from fewer than $`2^n - 1`$ shared values of bounded degree (2,047 for 17 signers on ML-DSA-87's verifier). A proof by these steps needs six or more rounds to reach the response, and seven or more with a two-round coin check. The seven-round path, in the variant with hashed projections, attains this bound. The count of rounds is [a sketch](../../proofs/lower-bounds/joint-rounds.md#4-the-chain-of-a-session).

## Limitations

- If a local-test state is cloned before its high bits are opened, each eager attempt that both copies accept gives two responses on one nonce at once, and requests for responses give further pairs, also in sessions with no eager attempt. With all the other signers corrupt, one such pair on different challenges is enough to compute the key.
- After a handful of the proofs it sends before the selection, a cloned joint-test process has revealed its secrets.
- A process that holds prepared strings must never be cloned or reset, not even while idle, for it would then repeat the first draws of a session, from which exact sums on a share can be learned.
- The joint test on samples keeps a lasting *record* of each partner whose message failed a test on its keys, and refuses that partner from then on. Records must never be rolled back: [twenty lost records](../../proofs/glaze-lasting-samples-state.md#4-from-lost-marks-to-the-keys) of a pair give the key when all other signers are corrupt. A pool for four or three rounds serves one set only.
- Eager responses stay hidden only under the pair keys, also where another honest signer rejected the attempt. A leaked key of two honest parties opens them in each session that has no third honest signer.
- The arguments and proofs take classical queries, and the means count runs with honest signers.
- A given approval can lead to several signatures on its message.
- One corrupt party is enough to block any set that includes it, and it can bring a pool to an end while remaining unidentified.
- No count is kept of the $`2^{44}`$ attempts, so the hosts that run the signers, and their callers, must ration them. In local tests, an attempt already counts once its low bits have been sent, including when it expires or its party does not sign. On a list, and in the form without a list, where they are the first message, the low bits leave with no approval. No approval is needed for proofs sent in advance either, so the hosts ration these too.
- A restart discards prepared sessions and pools, which are held in memory.

## Open problem

There is no known two-round protocol with a joint test.

## Prior work

Parallel attempts answered together are due to [Damgård et al.](../../references.md#dott) and [Mithril](../../references.md#mithril). It was [FROST's](../../references.md#frost) idea to prepare first messages in advance, and [ROAST's](../../references.md#roast) to use sessions for several signer sets.

In the lattice setting, [Katsumata, Reichle and Takemure](../../references.md#krt24-static) give a commitment that depends neither on the signer set nor on the message, and [Espitau, Katsumata and Takemure](../../references.md#tanuki) give first messages prepared in advance for any set. Both bring their own verifiers.

Eager attempts backed by further attempts are borrowed from [Pingo in three rounds](../test-hidden/pingo-three-rounds.md). The bound on two sets that share a coin is the one from [finished coins](../../proofs/glaze-finished-coins.md). Planting one challenge for several possible sets is the technique of [second listings](packed-responses.md). Squares and products are folded in the manner of [Ben-Sasson, Fehr and Ostrovsky](../../references.md#bfo12).
