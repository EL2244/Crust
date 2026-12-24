# Security of the post-quantum peer links

We prove the post-quantum peer handshake secure against an adversary able to replay a dialer's first message to many listeners. The bounds hold in the presence of such replays, and the ones for key agreement and secrecy grow with how many listeners respond to one dial. The code for the handshake lives in the crates [chain-handshake](../commonware/handshake) and [chain-links](../commonware/links). [The file on records and weak sources](pq-links-records.md) grows out of this proof, and [the proof for late committees](adaptive-late-committees.md) takes its count of replays from here. The [handshake](../specs/pq-links.md) is modelled on the three-message ISO protocol ([Krawczyk, 2003](https://www.iacr.org/archive/crypto2003/27290399/27290399.pdf), Section 4). In it, each side signs both Diffie-Hellman values plus the peer's name, and the initiator signs last. Our version swaps out Diffie-Hellman for a KEM and has each side sign both fresh values and both names.

The results are two theorems and a proposition. In Theorem 1 (authentication), a clean session has exactly one partner, found at the party that the session names, and partners agree on the key. A session is clean when its peer is honest and was not corrupted before the session accepted, and when no intruder used the peer's key while the session was running. By Theorem 2 (secrecy), the key of a fresh session is indistinguishable from uniform. The adversary may be quantum. It has control of the network, and its access to the parties is classical. It can corrupt the owner of a session at any time, and the peer of that session after the session has accepted. The bounds are concrete and come from reductions to the EUF-CMA security of ML-DSA, the second-preimage resistance of cSHAKE256 on names, the IND-CPA security of the composite KEM (ML-KEM-1024 with ECDH on P-521), KMAC as a PRF and SHAKE256 as a generator. The term of the composite reduces to ML-KEM-1024 and to SHA3-256 as a PRF, and then each is a black-box assumption about a standard as specified (rung 1). The bounds also carry a term for the failure rate of ML-KEM-1024. In Theorems 1 and 2, replays matter only through the count $`J`$, an upper bound on the number of listener sessions that answer an accepting dialer session. Proposition 3 (confirmation) concerns a corrupt peer and what the confirmation in the last message adds in that case. What it adds is that a listener does not accept on the KEM key of an honest dialer session that is not its partner, while the state of neither session has been revealed. The proposition assumes IND-CCA security of the composite with one decapsulation query. The final sections go through the attacks that appear when rules are dropped, and where the Lean model differs.

## Model

There are $`N`$ honest parties with key pairs from KeyGen. Party $`i`$ has the name $`\mathsf{id}_i`$, and all names have one length. The adversary $`\mathcal{A}`$ is the network. It may be a quantum algorithm, with classical access to these oracles.

| Oracle | Effect |
|-|-|
| Dial(<i>i</i>, <i>ns</i>, <i>P</i>) | starts a dialer session of party $`i`$ toward any name $`P`$, and returns the Syn |
| Listen(<i>i</i>, <i>ns</i>, <i>P</i>, <i>ek</i>) | starts a listener session of $`i`$ on Hello(<i>P</i>) and Syn(<i>ek</i>), and returns the SynAck or the refusal |
| Send(<i>s</i>, <i>m</i>) | runs DialEnd or ListenEnd of session $`s`$, once, and returns the Ack, the acceptance or the refusal |
| Other(<i>i</i>, <i>ns</i>, <i>m</i>) | returns IdSign(<i>ns</i>, <i>m</i>) if $`ns`$ ends in none of the three labels |
| Use(<i>i</i>, <i>ns</i>, <i>m</i>) | returns IdSign(<i>ns</i>, <i>m</i>) for any $`ns`$, as for an intruder who drives a signing module |
| Corrupt(<i>i</i>) | returns the seed of the identity key and the hedge of $`i`$ |
| RevealKey(<i>s</i>) | returns the key of an accepted session |
| RevealState(<i>s</i>) | returns a dialer's $`dk`$, as its 162 expanded bytes, or a listener's 130 bytes of coins |
| Test(<i>s</i>) | once, on an accepted session: returns its key if $`b = 1`$, and 32 uniform bytes if $`b = 0`$ |

The *identifier* of a session is $`(ns, \mathsf{body})`$. A listener has it from its start, and a dialer once a SynAck has passed the signature check. Two sessions are *partners* if they have opposite roles and equal identifiers. The body holds both names in their roles, so partners agree on them. Identifiers are public.

An accepted session $`s`$ is *clean* if its peer is $`\mathsf{id}_j`$ for an honest $`j`$, no Corrupt(<i>j</i>) came before $`s`$ accepted, and no Use(<i>j</i>, ·) came between the start of $`s`$ and its acceptance. It is *fresh* if it is clean, and neither RevealKey nor RevealState is ever asked of $`s`$ or of a partner of $`s`$. So the model allows corruption of the session's owner at any time (key compromise impersonation), corruption of the peer after acceptance (forward secrecy), and use of the peer's key before the session began (healing, the weak compromise of [Cohn-Gordon, Cremers and Garratt, 2016](https://eprint.iacr.org/2016/221)).

Counts: $`n_D`$ dialer sessions, $`n_L`$ listener sessions, $`n = n_D + n_L`$, and $`Q_U`$ queries to Use. For a dialer session $`d`$ of the name $`D`$ toward $`L`$, an *answer* is a listener session of the party named $`L`$ on the same $`ns`$, on Hello(<i>D</i>) and on the Syn of $`d`$, which starts before Send(<i>d</i>, ·). Let $`J \le n_L`$ bound the answers to a dialer session that accepts. The adversary can replay a Syn, so $`J`$ may exceed 1. A Send after the deadline on a dial is refused, so the deadline times the listener's rate of handshakes bounds $`J`$.

[The duties of the caller](../specs/pq-links.md#duties-of-the-caller) are part of the model. Signing with an identity key goes only through IdSign. Outside the handshake such a key never signs under any of the three labels, and it signs for no classical handshake (duties 2 and 7). Steps are never repeated, each session draws its own uniform $`e`$, and a dial has a deadline (duty 3). The deadline and the limit on inbound handshakes (duty 6) are where $`J`$ comes from. Oracles never return $`e`$, a dialer's seed or $`ss`$, as each is erased at the end of its step (duty 5). Anything a session still holds is obtained through RevealState and RevealKey rather than through Corrupt. A party can dial its own name and such a session completes, so under duty 4 the caller refuses that name. Sources that [repeat in secret](pq-links-records.md#2-a-source-that-repeats-in-secret) or [are known](pq-links-records.md#3-a-source-that-is-known) are handled by separate theorems.

## Assumptions

| Term | Problem |
|-|-|
| $`\mathsf{Adv}^{\mathrm{euf}}`$ | EUF-CMA of deterministic ML-DSA, one key, at most $`n + Q_U + Q_O + 1`$ signing queries ($`Q_O`$ counts Other) |
| $`\mathsf{Adv}^{\mathrm{name}}`$ | given $`N`$ key pairs from KeyGen with their seeds, find another public key with the name of one of them (a second preimage of cSHAKE256 at 48 bytes); zero in [the whole-key form](../specs/pq-links.md#identities), where the name is the key |
| $`\mathsf{Adv}^{\mathrm{cpa}}`$, $`\mathsf{Adv}^{\mathrm{cca}}_1`$ | IND-CPA of the composite with independent uniform seeds for its halves, and IND-CCA with one decapsulation query, which may follow the challenge |
| $`\delta`$ | failure rate of ML-KEM-1024, $`2^{-174.8}`$ ([FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), Table 1, under its heuristic that hashes act as random functions) |
| $`\mathsf{Adv}^{\mathrm{prf}}_k`$ | KMACXOF256 under a uniform 32-byte key as a PRF on pairs of label and input, with $`k`$ queries |
| $`\mathsf{Adv}^{\mathrm{prg}}`$ | SHAKE256 from 32 to 162 bytes as a generator |

Each advantage is the difference of two acceptance probabilities, for a solver that runs $`\mathcal{A}`$ once and simulates all parties.

**Tested points.** The points of P-521 form a group of prime order $`\ell`$. A string passes [the test on points](../specs/pq-links.md#the-composite-kem) exactly if it encodes a point other than the identity, and each such point has one encoding and the order $`\ell`$. Scalars lie between 1 and $`\ell - 1`$. So the point of an honest party passes, the multiple of a tested point is never the identity, and both sides of an honest exchange compute the same point. The test reads public bytes alone, so each solver below computes a refusal by itself. The refusal after a failure of the library for DH does not occur in the model.

**The composite.** The composite has the combiner QSF of [Barbosa et al., 2024](https://eprint.iacr.org/2024/039), whose Theorems 1 and 2 hold for any nominal group. The second takes an IND-CCA secure KEM. The first takes a KEM under which no second ciphertext for a secret can be found, even with the decapsulation key, since the combiner does not hash this ciphertext. [Connolly et al., 2025](https://eprint.iacr.org/2025/1397) note that P-521 is such a group (Remark 21), and that Theorem 3 of Barbosa et al., on second ciphertexts of ML-KEM-768, holds at ML-KEM-1024 with the same proof and bound (Section 4.1). Below, the paper is that of Barbosa et al. If the adversary makes no decapsulation query, the proof of the paper's Theorem 2 has two hops. First the ML-KEM secret is replaced by a uniform value, and then the output of SHA3-256 keyed by it. These hops bound $`\mathsf{Adv}^{\mathrm{cpa}}`$ by the IND-CPA advantage against ML-KEM-1024 plus a one-query PRF advantage against SHA3-256, no matter what the solver knows about P-521. Its Theorem 1 bounds the same term a second way, against a classical adversary and with SHA3-256 as a random oracle. That bound is strong Diffie-Hellman on P-521 plus $`2\Delta`$, regardless of what the solver knows about ML-KEM's secret. The quantity $`\Delta`$ is the distance between a drawn scalar and one that is uniform from 1 to $`\ell - 1`$. The paper draws scalars uniformly from a set, and its first hop needs only this distance. The first $`\rho = 2^{521} - (\ell - 1)`$ scalars have two preimages and the others one, so $`\Delta \lt \rho/2^{521} \lt 2^{-262.4}`$. With the changes below, its Theorem 2 bounds $`\mathsf{Adv}^{\mathrm{cca}}_1`$ by two IND-CCA advantages against ML-KEM-1024, two PRF advantages against SHA3-256 on two inputs and $`2\delta`$. Its Theorems 1 and 3 give a classical bound with a term for second ciphertexts, where ML-KEM's hashes G and J are random oracles too. The composite differs from the paper's QSF in three more places.

1. The paper puts the label at the start of the hashed string, and the composite puts it at the end. The parts all have fixed lengths, so the change is a fixed reordering of the input. Nothing in the random-oracle proof changes, and the PRF term is interpreted for the composite's order.
2. The composite hashes the x-coordinate of the shared point and not the point. The solvers for the paper's Theorem 2 compute this value themselves. The solver for its Theorem 1 lifts a hashed coordinate to its two points $`\pm Z`$ and asks its oracle about both, which doubles its queries, and it outputs the point that the oracle confirms. A hashed string whose coordinate has no point, or is not below the prime of the field, or whose points fail the test, matches no decapsulation. A ciphertext with the negated point has the same coordinate, but the point itself is hashed too, so the input differs.
3. Decapsulation refuses a point that fails the test, where the paper takes membership in the group as given. The solvers give this refusal themselves.

**Lemma 1 (fresh values).** For 66 uniform bytes $`u`$ and any string $`P`$, the encoding of $`\mathrm{Scalar}(u) \cdot G`$ is $`P`$ with probability at most $`2^{-520}`$.

*Proof.* The number $`v`$ in the last 521 bits is uniform in $`[0, 2^{521})`$, and $`2^{521} \lt 2(\ell - 1)`$, so a scalar comes from at most two values of $`v`$. The base point has prime order $`\ell`$, so distinct scalars give distinct points, and these have distinct encodings. $`\square`$

Each $`ek`$ ends with such a point of its dialer, and each $`ct`$ with one of its listener. The lemma serves after hop 0 below, where the draws are uniform. A repeat of the 32 bytes behind a draw is paid in that hop.

## Statements

Let

```math
\varepsilon_0 = n\,\mathsf{Adv}^{\mathrm{prf}}_1 + n_D\,\mathsf{Adv}^{\mathrm{prg}},
\qquad
\varepsilon_1 = N\,\mathsf{Adv}^{\mathrm{euf}} + \mathsf{Adv}^{\mathrm{name}} + n\,(n + Q_U)\,2^{-520}.
```

**Theorem 1 (authentication).** Except with probability $`\varepsilon_0 + \varepsilon_1`$, each clean session has exactly one partner, which belongs to the party that it names as its peer. The partner of a clean listener session had accepted before it. Except with a further $`n_D J \delta`$, partners hold the same key.

**Theorem 2 (secrecy).** Let $`p_b`$ be the probability that $`\mathcal{A}`$ outputs 1 and the tested session is fresh. Then

```math
\lvert p_1 - p_0 \rvert \le 2\varepsilon_0 + 2\varepsilon_1 + 2\,n_D J\,\bigl(\delta + \mathsf{Adv}^{\mathrm{cpa}} + \mathsf{Adv}^{\mathrm{prf}}_1\bigr).
```

**Proposition 3 (confirmation).** Call a listener session $`l`$ *misled* if it accepts, its $`ek`$ is the Syn of an honest dialer session $`d`$ that is not its partner, and neither $`d`$ nor $`l`$ has had RevealState before. The peer of $`l`$ may be corrupt. Some session is misled with probability at most $`\varepsilon_0 + n_D n_L\,(\delta + \mathsf{Adv}^{\mathrm{cca}}_1 + \mathsf{Adv}^{\mathrm{prf}}_2 + 2^{-256})`$.

Plain unforgeability is enough, since identifiers and keys do not depend on signatures. IND-CPA is enough for Theorem 2, since a dialer decapsulates once, and only a ciphertext that its peer has signed.

## Proofs

**Hop 0.** Each session calls KMAC once under its own uniform $`e`$, which nothing else reads. Replace these $`n`$ outputs by uniform strings, one at a time, and then the $`n_D`$ expansions of a seed. RevealState returns only values after these steps. This costs $`\varepsilon_0`$, whatever hedge and time are. From here on the halves of each KEM key and all coins are uniform and independent. So are the last 32 bytes of each expansion and of each listener's coins, on which no message or key depends: a solver draws them itself, and the three bounds hold also if each session shows them. The code's library still needs them hidden from the peer, against effects outside this model.

**Theorem 1.** Stop the game at three events.

1. *Name.* A signature passes under an honest name with a carried key that is not the honest one. This costs $`\mathsf{Adv}^{\mathrm{name}}`$.
2. *Repeat.* A session draws a point that already stands in an earlier session's $`ek`$ or $`ct`$ at the same place, or at that place in a string signed through Use. By Lemma 1 this costs at most $`n(n + Q_U)2^{-520}`$.
3. *Forgery.* A clean session accepts a signature under the key of $`j`$ on a string that party $`j`$ has never signed. The solver guesses $`j`$, plants the challenge key, and answers all signing of $`j`$, the hedge included, from its oracle. It gives up at Corrupt(<i>j</i>). A clean acceptance comes before Corrupt(<i>j</i>), so the first such event gives a forgery if the guess is right. This costs $`N\,\mathsf{Adv}^{\mathrm{euf}}`$.

Outside these events, let $`s`$ be a clean dialer session with peer $`j`$. It verified a signature on $`\mathsf{frame}(ns \Vert \text{"pq-links/listener"}, \mathsf{body})`$, so party $`j`$ signed this string. The framing is injective, and none of the three labels is a suffix of another. So the string came neither from Other, nor from the hedge, nor from a dialer session. It did not come from Use during $`s`$, since $`s`$ is clean, nor before $`s`$, since it holds the point that $`s`$ drew. So a listener session of $`j`$ signed it, and this session has the identifier of $`s`$. A second partner would have drawn the same point in $`ct`$. For a clean listener session exchange the roles: the body holds its own fresh point, and a dialer session signs only in the step in which it accepts. A second partner would have drawn the same point in $`ek`$.

Partners $`d`$ and $`l`$ apply Keys to one body and namespace. If one of them is clean, $`l`$ is one of the $`J`$ answers to $`d`$. For fixed $`d`$ and a fixed place among its answers, key and coins are uniform and both sides compute the same point, so decapsulation fails with probability $`\delta`$. $`\square`$

**Theorem 2.** After hop 0, let the game output 0 at the three events above. Both changes are paid once for each $`b`$. Now a fresh tested session and its one partner are a dialer session $`d`$ and its $`k`$-th answer $`l`$, for some $`k \le J`$. Write $`p_b = \sum_{d,k} q_b(d, k)`$, where $`q_b(d,k)`$ is the probability of output 1 with this pair tested. Fix $`(d, k)`$. The game for $`q_b(d,k)`$ may output 0 as soon as one of these happens, since then $`(d,l)`$ is not a fresh tested pair: RevealState or RevealKey on $`d`$ or $`l`$; Send(<i>d</i>, ·) before $`l`$ exists; a SynAck for $`d`$ whose ciphertext is not the $`ct^\ast`$ of $`l`$; Test on another session.

1. Let $`d`$ take the secret $`ss^\ast`$ of $`l`$ in place of Dec(<i>dk</i>, <i>ct</i><sup>∗</sup>). The point of $`ct^\ast`$ passes the test, so this costs $`\delta`$, and $`dk`$ is no longer read.
2. Replace $`ss^\ast`$ by a uniform string. The solver plants the challenge key in $`d`$, and the challenge ciphertext and secret in $`l`$. It encapsulates by itself for every other session that receives this key. This costs $`\mathsf{Adv}^{\mathrm{cpa}}`$.
3. Replace Keys(<i>ss</i><sup>∗</sup>, <i>ns</i>, body) by 96 uniform bytes. Both sessions ask the same input. This costs $`\mathsf{Adv}^{\mathrm{prf}}_1`$.

Now the key is uniform and independent of all else, so both values of $`b`$ give the same game. A solver that draws $`(d,k)`$ uniformly gives the bound. $`\square`$

**Proposition 3.** After hop 0 fix the pair $`(d, l)`$, at a loss of $`n_D n_L`$, and stop at RevealState on either. Plant the challenge as above. If $`d`$ is sent $`ct^\ast`$ it takes $`ss^\ast`$, at cost $`\delta`$. On another ciphertext $`d`$ refuses if the point fails the test, and otherwise the solver spends its one decapsulation query. Then $`ss^\ast`$ turns uniform, and KMAC under it turns random, on at most two inputs. If $`d`$ asks the input of $`l`$ after a passed signature check, the two are partners, since the body has a fixed length. Otherwise $`c_D`$ of $`l`$ is uniform and shown nowhere, so the Ack holds it with probability $`2^{-256}`$. $`\square`$

## What the bounds give

In Theorems 1 and 2, replay shows up in $`J`$ and nowhere else. Theorem 1's authentication claims are independent of it and lose $`\log_2 N`$ bits in the reduction to ML-DSA. For key agreement the bound gains an additive term $`n_D J \delta`$. Secrecy loses $`\log_2(2N)`$ bits relative to ML-DSA, and $`\log_2(2 n_D J)`$ relative to ML-KEM-1024, since the reduction has to guess both the dial and the answer. The model describes how a dial's deadline bounds $`J`$. We know no attack that uses this loss.

## Why the dialer signs last

Healing leaves no choice in the order of the signatures. The corollary to [Theorem 5 on links that heal](chain-bounds.md#5-links-that-heal) takes parties whose one lasting secret is the signing key, held in a module with no clock or other state and used only by asking for signatures. It says that in an honest run of a handshake that heals, in three messages with both sides authenticated and up to the chances that the run is refused or that healing fails, the dialer signs after it has read the second message, and the listener signs between the first message and the second, while it has no fresh signature of the dialer yet. If the dialer signs its first message alone, an intruder with brief use of the dialer's key gets both names and a Syn it made itself signed for later. Afterwards it dials under the victim's name, and the listener accepts on a key in the intruder's hands. The handshake in the code does not let this through.<sup>measured: [test](../commonware/attacks/tests/handshake_order.rs), [outcomes](../commonware/attacks/variants/handshake-order.out)</sup>

Signing just the first message also raises the bar for the KEM. The ciphertext is then not part of the signed string, and the listener falls back on the confirmation. That confirmation must stay secret while an adversary holding the listener's key gets the dialer to decapsulate some other ciphertext, and for this the proof needs one decapsulation query.

The drawback of signing last is that a listener signs for strangers, which duty 6 holds in check. A fourth message gets around it. The listener opens with 32 fresh bytes, drawn apart from $`e`$. The dialer accepts no other length, and under a fourth label it signs these bytes with both names and $`ek`$. The listener signs only after this signature is found valid under the name in Hello, on its own name and the bytes that it drew for this run. The labels stay suffix-free, Other and duty 2 forbid this label too, and the Ack still carries its signature. If the namespace takes in these bytes and a key serves this form exclusively, then $`J = 1`$ also holds while the bytes do not repeat.<sup>sketch</sup>

## Other dropped rules

The body, which is both signed and hashed into the keys, carries the dialer's name. If the name is not in the body, an admitted peer places its own name in the Hello of another party's dial and its own signature beside that dialer's confirmation, and the listener accepts it under the dialer's key.<sup>measured: [test](../commonware/attacks/tests/links_peers.rs), [outcomes](../commonware/attacks/variants/links-no-dialer-name.out)</sup>

A [Tamarin model](../commonware/handshake/model/handshake.spthy) in which names are digests proves symbolic versions of Theorems 1 and 2 and of Proposition 3 for an unbounded number of sessions, with either half of the KEM broken. Under a known source its lemma `hedged_secrecy` keeps the key secret while neither identity key is read or used, no session state is read and one half of the KEM holds, and it fails with no hedge. There the hedge is one for each namespace, where the specification has one for each identity. The model has no points outside the group and hashes the shared point, so it says nothing of the test on points or of two points with one x-coordinate. The model's [controls](../commonware/handshake/model/expected.txt) each strip out or weaken one part of the protocol, and each turns up an attack on a small run.

| Change | Claim that fails |
|-|-|
| one label for both roles | authentication at the listener |
| no namespace in signed strings and keys | authentication at both sides; one key no longer fixes one session |
| other uses sign under the listener's label | authentication at the dialer |
| no dialer's name; no listener's name in the body | authentication at the dialer; at the listener |
| no test that the carried key hashes to the name | authentication at both sides |
| no test of the listener's signature; of the dialer's | authentication at the dialer; at the listener |
| the dialer signs its first message alone | authentication at the listener |
| a dialer's KEM key serves several dials | authentication at the dialer, and secrecy |
| one half of the composite left out | secrecy once the other half is broken; without ECDH also Proposition 3 |
| no test of confirmations | Proposition 3 |
| a dialer shows its shared secret when it refuses | Proposition 3 |

## Limits

- Copies of a running process are excluded by the model, in which every step runs once. If a session is restored between its steps, it accepts the recorded message once more with the same key regardless of the clock, and a restored link reuses its counter ([copied state](../security/randomness-other.md#the-peer-links)). A new run in which source, clock and the peer's bytes all repeat replays under its old keys too. On records of one block, from one known message plus a record the network withheld, an attacker then reads a secret record and gets a forged one accepted. For a new run, both are prevented if the clock, the randomness source or the answer is fresh ([attack](../commonware/attacks/tests/links_peers.rs)).
- Names are sent in the clear.
- Healing is unavailable for a key that was read rather than merely used, because the thief then possesses all that its owner possesses. The name must be removed from the peer set.
- Healing covers only new handshakes. An intruder's link remains open until it is closed, and a peer record the intruder signed for a later time stays valid.
- A party acting as peer in two sessions may attempt to make both end with the same key, which needs a collision on 32 bytes of KMAC output, roughly $`2^{128}`$ classical calls. Under duty 8 the key serves the record layer alone, which does not rely on keys being distinct across peers.
- Timing, faults and memory left unwiped are outside the model's scope.

## How the Lean model differs

| Claim | Theorems in [Lean](../lean/Channels/Main.lean), with concrete terms and written reductions |
|-|-|
| Theorem 1 | `authenticates`, `agrees`, `fewQueries` |
| Theorem 2 | `keepsSecret`, `oneCall` |
| Hop 0, and both theorems after it | `idealDraws`, `oneDraw`, `twoPartsSuffice`, `drawnAuthentication`, `drawnAgreement`, `drawnSecrecy` |
| The composite from an inner KEM and a combiner | `compositeSecret`, `compositeSpread`, `compositeFailure`, `compositePasses`, `overComposite` |
| Scalar, on [a reading by hand](../lean/Channels/Statement/Scalar.lean) of the code: its value and range, $`\Delta \le \rho/2^{521} \lt 2^{-262.4}`$, and the count in Lemma 1 | [`scalarReduces`](../lean/Channels/Scalar.lean#L5), `scalarConverts`, `scalarNearUniform`, `freshPoints` |
| The composite over [the exchange on P-521](../lean/Channels/Statement/P521.lean): Lemma 1 for keys and ciphertexts, failures, honest points, and a value of DH on each point that passes | [`overP521`](../lean/Channels/P521.lean#L6), `exchangeDefined` |
| The game runs the specified steps, and honest runs complete | `gameRunsSteps`, `honestRun`, `onStandards`, `honestRunOnStandards` |

The oracles of [the game in Lean](../lean/Channels/Statement/Game.lean) are those above, changed as follows. Sums over dials range over all $`n`$ sessions. Parties can join mid-run, and no name of the correct length is refused. For the standards, the secret key that Corrupt returns is the expanded key and not the seed. The adversary chooses the hedge and the time, and Other admits the label of the hedge. The name term is a collision with an honest key as its first input. The forger's signing queries are bounded by the number of the adversary's calls that may sign. $`J`$ appears as a condition on the pair under test. As in the unforgeability game, a signer that gives up is counted as one that has signed. The claims on the composite hold for any exchange and take three premises between them: Lemma 1, on all 98 bytes drawn for the curve, the agreement of both sides on the coordinate they compute, and drawn points that pass the test on points. `overP521` has none of them. It takes the curve, the encoding, partial validation and DH as [note 000014](../../000014-standards/README.md) defines them, with Scalar as read by hand, and its proof draws on that note's theorems on the group law, orders and primes. By `exchangeDefined` the strings that pass the test are the encodings of the points other than the identity. Neither speaks of the library that the code calls.

The Lean development does not cover the classical half of the composite, Proposition 3, failures of the library for DH, sessions that show the last 32 bytes of their draw, weak sources, the record layer or the game at ML-DSA-87. Two refinement proofs show that the crates respond the way the game's honest party does, within the premises listed for [chain-handshake](../lean/TIES.md#peer-links) and [chain-links](../lean/TIES.md#peer-links-on-commonwares-streams). The theorems on the standards hold whichever bounds are set on the loops of FIPS 204, for keys generated and signatures issued inside those bounds ([bounds](../lean/BOUNDS.md#s4)). They hold after any test on public keys. With the test for [blank](../specs/definitions.md#blank-keys) keys, the bounds of the crate `mldsa` and the deterministic signer, their suite is that of the crates ([`standards_apply`](../lean/ties/Refine/ChainLinks/Witness/Standards.lean)), and an honest run then needs two keys that are not blank.

## Credit

Structurally the protocol is the ISO protocol as analysed by Krawczyk (2003). Healing is modelled on the weak compromise of Cohn-Gordon, Cremers and Garratt (2016), and the reductions for the combiner are due to Barbosa et al. (2024), with their reach to ML-KEM-1024 and to groups of prime order noted by Connolly et al. (2025), after [Alwen et al., 2021](https://eprint.iacr.org/2020/1499). The step from the shared point to its x-coordinate is argued here. The draws follow the idea of [RFC 8937](https://www.rfc-editor.org/rfc/rfc8937): a secret that comes from a signature is mixed into the source.
