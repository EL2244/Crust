# One-round signing with one open session

This page explains how signers can answer in one round after the message if each of them keeps at most one commitment open at a time. The rule is applied here to [Nilas](../test-skipped/nilas.md) and to [Rime](rime.md). The argument sketched below rewinds a classical adversary and preserves at most about half the bits of security of the problems behind ML-DSA. The page extends [keys that answer one request](../test-skipped/one-request-keys.md) and [the bound on rounds](../walls/rounds.md).

## Background

Signers in a one-round protocol publish their commitments before any signing request has arrived. A reduction without the key has no means of computing an honest response to such a commitment later. It gets around this by building the commitment on a challenge drawn in advance, guessing which of the adversary's hashed requests will actually be sent, and programming the hash to return that challenge on the guessed request.

If the reduction runs the adversary in one pass with no rewinding, it must guess right at every message, with the success probabilities multiplying. Say each commitment leaves $`k`$ possible outcomes (one of $`k-1`$ hashed requests is sent, or none is). Over $`m`$ messages the reduction then succeeds with probability $`(1/k)^m`$. This loss limits a key with such a proof to answering one request, which is the situation of [keys that answer one request](../test-skipped/one-request-keys.md).

## One open session

The one-open-session rule forbids a signer to reveal its next commitment except together with its response to the current request, or after it has erased the nonce of the open one, which is then never answered. From the adversary's side, the next commitment does not exist before then. This lets the reduction respond to a wrong guess by rewinding to the moment the current commitment was revealed and retrying with a fresh one. Each guess now inflates the running time by a factor and no longer shrinks the success probability by a factor raised to the number of messages.

[Micali, Ohta and Reyzin, 2001](https://www.cs.bu.edu/~reyzin/papers/multisig.pdf) (section 3.2, appendix D) introduced the rule and the simulator in the setting of Schnorr multisignatures. In [Gennaro, Jarecki, Krawczyk and Rabin, 2007](https://doi.org/10.1007/s00145-006-0347-3) (Theorem 2), such a simulator is used to prove threshold Schnorr secure. We transfer both to Nilas, whose short-lived key is made for exactly $`T`$ signers, and to Rime, whose signers each test the piece they hold under one long-term key.

## Rewinding

Here is a small example with three signers, two of them corrupt, and an adversary hashing four requests for each commitment. The simulator draws a challenge $`c`$ and a response $`\bar{\mathbf{z}}`$ and publishes $`\bar{\mathbf{A}}\bar{\mathbf{z}} - c\mathbf{t}^{(h)}`$ as the honest commitment, with $`\mathbf{t}^{(h)}`$ denoting the honest party's public share. The guess ranges over five outcomes, in which one of the four requests is sent or none is. The hash is programmed to return $`c`$ at the guessed request. For three messages, the honest party reveals three commitments one after another, each calling for a correct guess, and a simulator that never rewinds succeeds with probability $`(1/5)^3 = 1/125`$.

The one-open-session rule keeps the intervals from a commitment to its response from overlapping, which limits what a wrong guess invalidates to the current interval. The simulator winds the adversary back to the start of that interval and guesses again on a new commitment. In the example, five tries are needed on average. Overall the simulation slows down by a factor of about $`Q'`$, the number of requests the adversary hashes, no matter how many messages the key signs. A commitment never receives two responses.

Lattices introduce a complication. The adversary's view must not depend on the guess, because the simulator keeps only the runs where it guessed correctly. With Schnorr the condition holds, as the commitment is uniform no matter which challenge it was built on. In Nilas the simulator lacks the honest share. It answers from one noisy copy of that share and records in a ledger how much its answers have leaked. That copy stays fixed across rewinds. Unless the commitment hides its noise, the runs the simulator keeps are biased. The fresh noise the simulator adds can shrink to zero as the ledger fills. A signer guards against this by refusing to answer slightly before its ledger is full.

## The protocol

Each signer sends its commitment, in the form of one rounded commitment in the clear, and with it its response to the previous request. A request carries the message, a salt and the sum of the commitments, and the sum is never checked. A signer keeps its open nonce in one place, where the nonce of a new commitment replaces it before that commitment leaves. It refuses any request that is not on its open commitment, or whose message and context its application has not approved. Before it responds it takes, in one atomic act, the nonce that these tests read: two calls that race on one nonce would give two responses, and so the share.

Requests are subject to grinding: the digest of a request must begin with $`w`$ zero bits. Each signer forms this digest itself, over the key and all fields of the request, takes $`w`$ from the description of its key and never from the request, and refuses a request without these bits. A request of this kind costs about $`2^w`$ hash calls to find. For a given amount of work, the adversary can offer $`2^w`$ times fewer requests, and the reduction has $`2^w`$ times fewer candidates to guess from. The same grinding appears in ethSTARK ([Ben-Sasson, 2021](https://eprint.iacr.org/2021/582), section 3.11.3).

The same digest determines a short public vector, and the sum of the commitments is shifted by that vector's image under $`\mathbf{A}`$. [SPRINT](https://eprint.iacr.org/2023/427) (section 2.3) does the same. Being public, the shift is something the adversary can exploit, a point taken up under concrete security below. Each signer forms the shift and the challenge itself, since a coordinator that supplied them could match challenges and forge.

A key serves this form only and takes no step of two-round signing. In Nilas the hash of the member list also covers the form (the parameter set, $`w`$ and the rule on open commitments), so that a forgery found under a weaker form does not pass at a verifier of another.

## Why only one commitment may be open

For the argument to hold, at most one commitment may be open among the holders of the hidden secret. Given three open commitments, a coalition can look for three challenges that [add up to the challenge of a new message](../../proofs/lower-bounds/open-sessions.md), sum the three responses, and end up with a signature on a message that was never approved. With ML-DSA-87's challenges, the attack on three open commitments runs to $`2^{108}`$ hash calls. Counted in gates this is 126 bits, or at most 138 when each request carries 12 zero bits; for the search on one commitment the figure is 153.5.<sup>[estimated](../../code/calc/bounds/open-sessions.py)</sup>

**Nilas.** There are exactly $`T`$ signers, at most 67. Their nonces are wide enough, and wider in the larger groups, that enough fresh noise survives to keep a commitment close to uniform. An adversary may adaptively corrupt $`T-1`$ of the signers as well as the coordinator. Nilas comes in two forms, matching [its two proofs](../test-skipped/nilas.md#security):

- With *one open commitment per key*, a party works for many keys at the same time, and each key has its own open commitment. The reduction has a second guess to make: which key is under attack.
- With *one open commitment per party*, a party has just one commitment open for all of its keys. Here the reduction has no key to guess; the number of keys goes into a wider MLWE instance (MLWE at a size the standard does not use), in a game where a leaking run corrupts the party that ran it. Under this form each party must run as one process. If that rule is violated, security drops back to that of the per-key form.

**Rime.** The open commitment holds all attempts of a session, each on a nonce of its own, and it names the signer set. A set becomes ready to sign when its members hold commitments open for it. Only one set may be ready at a time, and to enforce this, any two sets must have an honest party in common. Two sets of $`T`$ out of $`N`$ have at least $`2T - N`$ parties in common, whence the condition $`f \lt 2T - N`$ on the number $`f`$ of corrupt parties. The condition excludes both 2 of 3 and 3 of 5. In 3 of 5 with two corrupt parties, each of the three honest parties completes a signing set with them; three commitments are open, and the attack above applies. If $`N \gt T`$, the argument claims only that one honest party approved a signed message.

A Rime signer responds to a request only if the request names the set of the signer's commitment and lists that commitment. The signer draws new coins for its rejection test with each commitment. At 3 of 3, requests need not list commitments, and the same request can be sent again and again. Coins that repeated with the request would make the test always pass or always fail, and the mean of the responses would reveal the key.

## State

Nilas stores its identity key on disk, together with a secret that hedges against weak randomness, and holds its share, ledger and commitment in memory. Because Rime stores nothing and can be recovered from a seed in any number of processes, a party cannot itself enforce a single open commitment; the host has to run one process per party and key, and to end the earlier process before a party recovers. A process that has been copied or restored, or a Rime party whose fresh random bytes repeat, can respond twice on the same nonce and thereby expose its share. Since there is only one round, no later round exists in which a co-signer could stop this.

## Concrete security

The reduction is an algorithm that uses the attacker to solve MLWE or SelfTargetMSIS, the same lattice problems that underlie ML-DSA. The running time of this solver is $`Q'`$ times that of the attacker, and $`Q'`$, the number of hashed requests, itself grows with the attacker's work. Hence the attacker's work appears twice in the bound, leaving at most about half the security level in bits. Grinding helps, since each zero bit wins back half a bit.

The two problems differ here. For SelfTargetMSIS the loss is real, because the shift is public and the [birthday search](../walls/rounds.md) moves the single honest response to a message that no party approved. For MLWE no search of this kind is known to us.

In [gates](../../security/margins.md#five-cost-models), MLWE is rated at 204 bits for ML-DSA-65 and 267 for ML-DSA-87, and a hash call at 18. With $`w`$ zero bits the level is at most half the sum of these two figures and $`w`$. For a dozen zero bits this gives at most 117 bits in ML-DSA-65's format, below NIST's 143 for category 1, and 148.5 in ML-DSA-87's, well under the 207 of category 3. The bound leaves out three situations that lower the level further. The first arises when the reduction answers hash queries more slowly than the attacker issues them, because a factor on each query takes half its bits off the level. The remaining two apply to Rime, whose level assumes static corruption and a single key generation. They are adaptive corruption and additional key generations, and any party can force the latter by aborting after it sees the key. The same holds for the honest parties' work. Because each rewind repeats that work, it is multiplied by the solver's factor, and the level drops by half of that factor's bits.

## Comparison with two rounds

A single round needs two network delays, compared with four through a coordinator or [three on a mesh](../walls/rounds.md#commit-then-open-and-network-delays).

For a short-lived Nilas key, one open session saves a round while sending roughly as much as two-round Nilas in the same format. It pays for that round with about half of the level, which two-round Nilas does not lose.

For Rime the trade-off is worse. Because a commitment covers every attempt of a session, as the first message of two-round Rime does, and the argument has to allow for the worst challenge, a signer sends more than in two-round Rime. Achieving one round in a few kilobytes under one long-term key [is an open problem](one-round.md#smaller-tokens-and-open-problems). Provided the message is announced in advance, all parties preprocess and fewer than a third are corrupt, [Frazil with late approval](../test-hidden/one-round-on-seeds.md) signs soon after the message is approved.

## Limitations

- **The argument is classical.** The guess singles out one hash query by its index, and queries in superposition cannot be indexed.
- **A key answers only one request per round,** as does each party if it is limited to one open commitment. A Nilas request can bundle several messages. Two-round signers run concurrent sessions.
- **A single round works only if the matching commitment is open.** When each party holds one open commitment, switching keys adds a round, and in Rime a change of signer set or a restart does the same. In Nilas a restart retires the key, and the first signature under a fresh key needs at least two rounds.
- **No proof covers two open commitments,** and in ML-DSA-87's format [two challenges can sum to a third](../../proofs/lower-bounds/open-sessions.md#2-the-sum-of-sessions-is-a-signature). With a dozen zero bits, a naive search for such a sum is more expensive than the search on one commitment ($`2^{156}`$ steps versus $`2^{135.5}`$), but the zero bits do not slow it down, and a counting argument leaves open costs as low as $`2^{112.9}`$.<sup>[estimated](../../code/calc/bounds/open-sessions.py)</sup>
- **A secret second nonce hinders the search without raising the level that the argument gives,** as with [single-request keys](../test-skipped/one-request-keys.md#security-level).
- **A pair of Rime signers gains nothing** when one of them is co-located with the coordinator, because [the local signer can speak first](one-round.md#two-signers).

## Related work

Both source proofs, by Micali, Ohta and Reyzin and by Gennaro et al., fix the message before the commitment is sent. Gennaro et al. observe (section 5.2) that the nonce step can be precomputed too. SPRINT (appendices G.2 and G.3) guesses the request once and aborts if that guess is wrong, so its proof goes no further than one batch. [Shoup, 2023](https://eprint.iacr.org/2023/1019) (section 4.2) notes that SPRINT's theorem seems to extend to sequential batches, but offers no proof. [Nicolosi et al., 2003](https://www.ndss-symposium.org/ndss2003/proactive-two-party-signatures-user-authentication/) (section 3.4) and [Drijvers et al., 2019](https://eprint.iacr.org/2018/417) (section 6) work under the one-more discrete logarithm assumption and bound how many sessions can be open.

Turning to lattices, [Olingo](https://eprint.iacr.org/2025/1789) computes Raccoon signatures in one round after the message is given. Its authors state that the proof deals with sequential sessions and regards the message as known at the time the commitments are opened (Remark 1). [ML-DSaaS](https://eprint.iacr.org/2026/814) signs for ML-DSA's verifier in one online round, working from previously published commitments. Its proof makes no guess. A fresh salt, supplied by an honest client, or by the client and a relayer that forwards the request, one of the two being honest, takes the place of a guess.

The [gadget token](one-round.md#tokens), a commitment of another kind, allows many sessions to be open concurrently but uses more bytes.
