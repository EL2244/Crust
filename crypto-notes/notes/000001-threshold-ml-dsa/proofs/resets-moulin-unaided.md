# Unaided Moulin under copies, restarts and bad sources: proof

We prove that unaided Moulin, with its [specification](../specs/moulin-unaided.md) followed to the letter, stays secure when its processes are copied, its disks are restored and its random source is any source that cannot read a party's secrets. Above all, each session must keep a good signer. An honest signer is good on a session if its runs on that session never branch. It is also assumed that set-up is sound: hosts draw their ML-KEM keys and $`\mathsf{hk}_i`$ from a sound source, and each committee satisfies $`\lvert C\rvert \lt T`$ for all time. Compared with the static proof, the bound of Theorem 1 gains a few additional terms. We work in the model of the [static proof](moulin-unaided.md), with static corruption, a classical adversary, and key generation in which no dealer takes part. Like the static proof, this one stops at static Theorem A and the signing game. The result appears as Claim 2 in [the analysis of unaided Moulin and Graupel](../security/randomness-moulin-unaided-graupel.md#one-good-signer).

The proof uses the symbols, games and lemmas of the [static proof](moulin-unaided.md) and the [engine's proof](moulin-unaided-engine.md) of unaided Moulin, and gives them a new reading. The virtual party, Lemma 1 on vertex sums over the complete graph and Lemma 2 on the pool are imported from the [adaptive proof](adaptive-moulin-unaided.md). Here they support the argument about the pads and the pool. The static proof lets each party draw fresh coins and run each step once, and here neither is assumed. [The general model](../security/randomness.md) of bad randomness and copied state is described elsewhere.

When a party is copied, one of its runs becomes a tree of runs, and each branch may receive a different reply. The proof rests on one fact: a signer whose runs on a session form a single path sends each round once. From this, each pad cancels on at most one input per round, and each echo from the signers passes on one digest only. This sorts every message into one of three kinds: functions of the session identifier alone, which repeat byte for byte; messages sent under a pad, which look uniform off that one path; and messages that come after an echo which fixes all they read apart from public sums and known shifts.

For three steps of the static proof, a new reading is not enough. In one, the static proof hands the pads of the engine, of the nonce, of checks and of Reveal to the adversary; here those pads stay secret until they cancel (section 6). In another, the tosses and MAC checks were fresh at one named party; here they are fresh at a good party that cannot be named in advance, which forces a union bound (sections 7 and 8). In the third, one named party held the secret parts of the nonce and the response. Since a copy of that party can reveal them, a virtual party holds them here, as in the [adaptive proof](adaptive-moulin-unaided.md) (section 8).

Conventions: a lemma or game marked *static* comes from the static proof, one marked *engine* from the engine's proof, and one marked *adaptive* from the adaptive proof. An adaptively corrupted party is said to *fall*. A *host* holds one ML-KEM key and one secret $`\mathsf{hk}_i`$, and serves one committee, as in [the static proof](moulin-unaided.md#1-model).

## 1. Model

We keep section 1 of the static proof: hosts, committees, a static classical adversary, the sets $`C`$ with $`\lvert C\rvert \lt T`$, the act that names the first committees, $`\mathcal{H} = S \setminus C`$ and its least index $`i_0`$. Hosts draw their ML-KEM keys and the secrets $`\mathsf{hk}_i`$ on a sound source. We change runs, stores and the meaning of a win.

**Processes and moves.** A *process* holds the memory of one honest party in one session and an image of its host's disk. A batch with all its requests is one session, as is each key generation and each resharing. Each step runs in full on one task, request or reply, and the approval that C1 or C12 demands forms part of the step's input. Four moves are added for the adversary.

- *Supply.* It chooses the string $`\mathsf{st}_i`$ that a process draws at its start. No other step reads the source.
- *Copy.* Between two steps it makes a new process with the memory and image of any process.
- *Restart.* It starts a process on any image that is made of records (shares, marks, key files) that processes of this host have ever stored. An image holds at most one share under a name, but a host may have stored several, and we call them *versions*. No record is ever lost, and erasure counts for nothing. The hash that binds a host's keys to one committee stays on each image, since we keep the premise that these keys serve one committee.
- *Swap.* Between two steps it gives a process another such image. This covers a disk that is restored under a live process, and the marks, key files and shares that other sessions store meanwhile. A process keeps in memory the record that C1 read, as the specification asks and [the code](../code/moulin/unaided/src/batch.rs) does, so a swap changes only the tests on other records.

Code, secret keys and stored records stay private and unchanged. Faults and unequal builds are outside the model.

**Instances and traces.** An *instance* is a pair $`(i, \mathsf{sid})`$ of an honest party and a session identifier on which a process of $`i`$ has sent round 1. A process is *on* $`\mathsf{sid}`$ once it has sent round 1 there, and a copy inherits this. The *trace* of a process lists its string, its task, the record that C1 reads, and all its inputs so far but those that it refused with no change of state. Steps after the draw are deterministic. So two processes with one trace send the same messages, unless a test on other records ends one of them. A request that C12 refuses before its first message, for want of an approval or a mark, changes no state and stays out of the trace. With late approval, a step that lacks the consent for round 4 ends the request, so its input is in the trace.

A signer $`g \in \mathcal{H}`$ is *good* for $`\mathsf{sid}`$ while the traces of its processes on $`\mathsf{sid}`$ are prefixes of one another. Their union is the *path* of $`g`$. An honest party is *hit* on $`\mathsf{sid}`$ from the step at which its traces there first branch. A signer whose string serves no other run and whose state is never resumed twice is good. So is one whose snapshots never step, one that repeats a step on the same input, one whose string repeats under another task or another list of nonces, and one that never steps on $`\mathsf{sid}`$.

**Histories, budget and forgery.** The *history* of a key starts with an instance $`(i_0, \mathsf{sid})`$ of key generation. It grows by each instance $`(i_0, \mathsf{sid})`$ of a batch or resharing whose task names a share that was stored in it. The identifiers of these instances are its *sessions*. A history *keeps the budget* if each of its sessions has a good signer in $`S`$. New parties of a resharing do not count, and all of them may be hit.

A message $`M'`$ is *signed* if, in a batch of the history, each party of $`\mathcal{H}`$ has a process that sent round 1 on one request for $`M'`$ and one digest. The adversary *wins* with a signature that $`\mathsf{Verify\_internal}`$ accepts under a key that an honest process stored in a key generation, on a message that is not signed in that key's history, if that history keeps the budget to the end. It chooses at any time whom to hit, and hits in other histories are free.

**Table 1. Counts.** The adversary loses if it passes one. With no copy and no repeat an instance is a run, and the counts are those of static Table 1.

| Symbol | Counts | Cap |
|-|-|-|
| $`Q_{\mathrm{kg}}`$ | a bound on the sum of the named caps on instances $`(i_0, \mathsf{sid})`$ of key generation | |
| $`Q_{\mathrm{rs}}`$; $`Q_{\mathrm{ses}}`$ | sessions of resharing, and all sessions, of one history; $`Q_c = 1 + Q_{\mathrm{rs}}`$ | $`2^{22}`$; $`Q_{\mathrm{run}}`$ |
| $`Q_{\mathrm{run}}`$ | instances | $`2^{64}`$ |
| $`Q_p`$ | steps of all processes | $`2^{72}`$ |
| $`Q_s`$ | pairs of $`\mathsf{sid}`$ and attempt on which a process sends round 1 | $`2^{60}`$ |
| $`Q_{\mathrm{ct}}`$ | the sum of the hosts' caps on encapsulations, counted once for each instance and receiver | $`2^{38}`$ |
| $`Q_h`$ | oracle inputs read by anyone, all processes and the game included, and 32 more for each attempt | $`2^{180}`$ |

The assumptions are those of static section 2, with one change. $`\mathsf{PRF}^\ast`$ is the advantage against KMACXOF256 under up to $`255Q_p`$ keys of 32 bytes, or $`Q_{\mathrm{ct}} + 3Q_{\mathrm{run}}`$ of 64 bytes. The term $`Q_{\mathrm{ct}}`$ bounds the number of hosts, which count apart since a host may send nonces and start no instance.

## 2. The theorem

**Theorem 1.** In this model, for any order $`2 \le \alpha \le 2^{16}`$,

```math
\Pr[\text{win}] \le \mathsf{Chan}^\ast + Q_{\mathrm{kg}}\Bigl((Q_c + 1)\mathsf{Trap} + \Sigma_1 + e^{Q_{\mathrm{ses}}2^{-75.78}}\bigl(Q_{\mathrm{ses}}\mathsf{Eng} + \Sigma_2^\ast + \mathsf{Adv}^{\mathrm{sign}}\bigr)\Bigr),
```

where $`\mathsf{Trap}`$, $`\mathsf{Eng}`$, $`\Sigma_1 = Q_{\mathrm{run}}2^{-130.7} + 2^{-271}`$ and $`\mathsf{Adv}^{\mathrm{sign}}`$ are those of static Theorem 1, and

```math
\begin{aligned}
\mathsf{Chan}^\ast &= \mathsf{CR} + Q_{\mathrm{ct}}(\mathsf{KEM} + 2^{-174.8}) + 5\,\mathsf{PRF}^\ast + Q_h^22^{-513} + Q_hQ_p2^{-512} + Q_p(Q_{\mathrm{ct}} + 1)2^{-248} + 2^{-179}, \\
\Sigma_2^\ast &= (Q_s + Q_{\mathrm{run}} + Q_{\mathrm{ses}} + 128Q_c)P^{-3} .
\end{aligned}
```

The constants hold up to the caps of Table 1. Every reduction runs the adversary once and does the work of $`Q_p`$ steps. With [late approval](moulin-unaided.md#8-approval-at-the-last-round) the same holds with $`\mathsf{Adv}^{\mathrm{late}}`$, and with round 4 in place of round 1 in the meaning of *signed*.<sup>proof, from static Theorem A and the lemmas cited below</sup>

**Size of the terms.** The signing layer, ML-KEM and the lattice problems enter the bound with their old factors. In the static proof, the terms $`2^{-130.7}`$ and $`P^{-3}`$ arise only at $`i_0`$, which runs once in a session. In this proof, the first of them and the term $`P^{-3}`$ for a false MAC check are both counted at each honest signer. For a batch, beside $`P^{-3}`$ for each attempt, the statistical term per session goes from $`2^{-130.7} + 2P^{-3}`$ to $`\lvert\mathcal{H}\rvert 2^{-130.7} + (\lvert\mathcal{H}\rvert + 1)P^{-3}`$, with 0.8, 2.8 and 3.7 bits lost at 2, 9 and 17 honest signers. Since static Table 1 already counts all runs, the figure at the caps for one key is still $`2^{-65.6}`$.<sup>[computed](../code/calc/variants/block_lift_copies.py)</sup> The terms in $`Q_p`$ are about $`2^{-138}`$ and $`2^{-260}`$ at the caps. The work of $`2^{72}`$ steps adds a [plateau](../security/margins.md#the-work-of-the-reductions) to each hard term. In gates it is highest on $`5\,\mathsf{PRF}^\ast`$, where the search below leaves 199.7 of the 274 bits of a key, and next on the core, at 203.8 bits. The two stay under $`2^{-65.6}`$, the second for one key, while a step costs less than $`2^{62}`$ and $`2^{66}`$ gates. A whole batch of 32 takes a party [22 s](../benchmarks/designs/moulin-unaided.md#cpu-party-batch-t67-n100-f66-batch32-key-standard) at 67 of 100, under $`2^{37}`$ cycles.<sup>[estimated](../code/calc/terms/moulin_strong.py)</sup>

Two of the losses are real. In a false MAC check the adversary can hand each honest signer another list of commitments, see whose list sums to zero, and resume stored copies of the others on that list. This passes C6 with chance about $`\lvert\mathcal{H}\rvert P^{-3}`$. And ML-KEM ciphertexts are private parts of a reply, so $`M`$ copies can take $`M`$ ciphertexts on one digest and tag one input under $`M`$ keys. A search then tests $`M`$ keys at each evaluation, and a key that it finds gives the tags and pads of the good signer toward that copy. So a generic search gains a factor of up to $`Q_p`$ on $`\mathsf{PRF}^\ast`$, which leaves 184 of the 256 bits at the caps. At $`2^{180}`$ evaluations this prices $`5\,\mathsf{PRF}^\ast`$ at $`5 \cdot 2^{72 + 180 - 256} = 2^{-1.7}`$, beside the [2<sup>−1</sup> to 2<sup>−5.8</sup>](moulin-unaided-origins.md) that the same work reaches against one stock key. The term falls by one bit for each halving of $`M`$, and it lies under the $`2^{-38}`$ of a search on ML-KEM's seeds for $`M`$ below about $`2^{35.7}`$.<sup>[computed](../code/calc/terms/moulin_strong.py)</sup> With $`\mathsf{PRF}`$ as a random oracle, $`t`$ evaluations against $`M`$ clones win with chance at least $`0.63pMt2^{-256}`$ for $`Mt \le 2^{256}`$, beside $`T - 1`$ corrupt and two honest receivers, where $`p`$ is the chance that honest code passes its checks.<sup>[proof](moulin-unaided-origins.md#1-the-attack), Proposition 1</sup> The term $`(m_K + 1)Q_h2^{-256}`$ of [Theorem 2 of the lift](resets-lift-moulin-unaided.md#2-the-theorems) bounds this from above. On this oracle either of [two rules outside the specification](moulin-unaided-origins.md#2-two-rules), inputs that name their key or keys of 64 bytes, takes $`5\,\mathsf{PRF}^\ast`$ to at most $`2^{-73.6}`$ at the caps.<sup>[computed](../code/calc/security/moulin-unaided-origins.py)</sup> Then $`Q_{\mathrm{ct}}\mathsf{KEM}`$ leads the terms on channels, at $`2^{-38}`$ by a search alone, and at $`2^{-34.6}`$ (Core), $`2^{-23.8}`$ (Rough) and $`2^{-26.3}`$ (Gates) by [estimates of its lattice problem](../security/margins.md#five-cost-models).<sup>[proof](moulin-unaided-origins.md#1-the-attack); lattice prices estimated</sup> Equal keys on one input alone give $`\mathsf{PRF}^\ast`$ about $`Q_p^2/2^{257} = 2^{-113}`$ for each honest peer, and up to $`2^{-105}`$ over the 255 peers of a step.

**Table 2. The games**

| Game | Change from the static game | Cost | Where |
|-|-|-|-|
| 1, 2 | coins by instance; pairwise keys by origin, with many origins; no stream is handed out | $`\mathsf{win}_0 \le \mathsf{win}_3 + \mathsf{Chan}^\ast`$, with Game 3 | Lemmas 1, 2 |
| 3 | one uniform commitment for each instance, echo and input of its coins | $`Q_h^22^{-513} + Q_hQ_p2^{-512}`$, within $`\mathsf{Chan}^\ast`$ | Lemma 3 |
| 4 | the game ends where the target's budget breaks; the seed opening moves to the last honest piece | factor $`Q_{\mathrm{kg}}`$; $`(Q_c + 1)\mathsf{Trap} + 2^{-271}`$ | Lemma 4 |
| 4⁺ | padded messages are drawn lazily | exact | Lemma 5 |
| 5 | $`\mathcal{F}_{\mathrm{prep}}`$ with shifts; tosses fresh at each good signer | factor, $`Q_{\mathrm{run}}2^{-130.7} + Q_{\mathrm{ses}}\mathsf{Eng}`$ | Lemmas 6, 7, Theorem 2 |
| 5° | messages first, on sums; a pool with a virtual element | exact | Lemma 8 |
| 6 | public decisions on the digest where a round closes | $`\Sigma_2^\ast`$ | Lemmas 9, 10 |

## 3. Every message

Table 3 lists each message of an honest process. The *chain* of a session is the sequence of digests on the path of a good signer. Two good signers may come to hold different digests, but each sum in which the pads cancel and each echo from $`S`$ that passes lies on both paths (Lemma 2). A *second branch* is any other process of the same instance, which may hold another reply or another version of the stored share. It is a *side branch* once its digest has left the chain. A *shift* is a term that the game computes from messages and from streams shared with corrupt parties. Each echo also carries tags, which read only the pairwise key, the digest and the listed value. G, B and R mark key generation, batch and resharing, and $`\mathsf{dg}_\iota`$ is the digest after the reply to round $`\iota`$.

**Table 3. What each message reads, how it leaves, and what a second branch shows**

| Round | Message | A function of | Leaves under | A second branch shows |
|-|-|-|-|-|
| 0 | nonce | $`\mathsf{hk}_i`$, string, task | nothing | the same bytes; another list gives another $`\mathsf{sid}`$ and new coins |
| 1 | commitments to tosses, upload, ML-KEM ciphertexts | instance; the CRS seed of the named share | nothing | the same bytes |
| 2 | opening of toss 1 (empty from new parties), tags | instance; tags on $`\mathsf{dg}_1`$ | nothing | the piece, early; off the chain or under a false origin, tags that make no echo pass |
| 2 | key step $`\mathsf{Ko}^{(i)}`$ | instance, $`\mathsf{dg}_1`$ | pad prep, before the rounding | off the chain a uniform value; on one digest a shift, or a uniform term under a false origin |
| 2, G R | dealt values | instance | Encrypt, on $`\mathsf{sid}`$ | the same string, or a uniform one under a false origin; the same point to a corrupt receiver |
| 3, G R | opening of toss 4 | instance; tags on $`\mathsf{dg}_2`$ | after echo toss-1 | the same opening; in R the echo may pass on several digests, with one total |
| 3 | projections | instance, toss 1 | after echo toss-1 | the same bytes, one verdict of the own E2 |
| 3 | product shares | instance, $`\mathsf{dg}_1`$; at rank 0 also $`\mathsf{dp}_\pi`$ from the reply $`\mathsf{Ko}`$ | after echo toss-1 | the same bytes; at rank 0 other roundings of one value, at most $`\mathsf{pf}_\pi`$ whole |
| 4, G R | lists for C9 | received points, toss 4 | after echoes toss-1 and toss-4 | the same value plus a shift |
| 4 to last | sums of C9, openings | instance, digest, hidden slots | pad prep | off the chain uniform; on one digest a shift |
| last + 1 | opening of toss 2 | instance | nothing | the piece, early |
| last + 2 | Commit | instance, $`\mathsf{dg}_{\mathsf{last}}`$, toss 2 | after echo toss-2 | the same bytes, one verdict of E3 |
| last + 3 | opening of toss 3 | instance | nothing | the piece, early |
| last + 4 | Respond | instance, toss 3 | after echo toss-3 | the same bytes, one verdict of E4 and of the own E5 |
| last + 5 | final echo | digest; public verdicts E5 to E7 | nothing | tags only |
| G 23, R 11 | loading and conversion | instance, digest; in R also the stored share | pad load, after the final echo | one input only; a shift |
| B 17 | $`L_i\mathsf{sh}_i - \mathsf{M}^{(i)}`$ | instance, stored share | the same | a shift |
| B 17 | $`\mathsf{Lift}(\bar{\mathbf{x}}^{(i)}) - \mathsf{mw}^{(i)}`$ | instance, pad nonce-pad, dithers on the digest | the same | a function of the party's own $`\bar{\mathbf{x}}^{(i)}`$ and dithers |
| Reveal 1 | shares of $`\mathsf{sd}`$; of the bits, $`\Xi`$, $`\tilde{\mathbf{t}}`$ | instance, digest, hidden slots | pad reveal | off the chain uniform; on one digest a shift |
| Reveal 2, also in AssertZero | commitment to a check share | the same; coins on digest and value | pad check, inside the commitment | a new uniform pair, or the same pair |
| Reveal 3, also in AssertZero | opening | the commitment | after the echo of commitments | the same padded value plus a shift, on any list |
| G 27, R 17 | lists for C11 | received points, weights | after echo seed-open (G) or weights (R) | the same value plus a shift |
| R 15, R 18, end | echoes weights, crs-seed, stored | digest; the total of toss 2 | nothing | tags and a public value |
| online 1 to 3 | shares of $`\mathbf{W}`$, $`v`$, $`\delta - \phi`$ | instance, digest, hidden slots | pad online | off the chain uniform; on one digest a shift |
| online 4 | $`\mathbf{z}^{(i)} + \mathsf{cov}^{(i)}`$ | the same, $`\mathbf{y}^{(i)}`$ under pad nonce-pad, and $`\mathbf{s}_1^{(i)}`$ under pad share | pad online | off the chain uniform; on one digest a function of the party's own $`\mathbf{z}^{(i)}`$ |

Failed checks show in the clear, so we also list what they read. C1, its repeat at the store, C12 and the step that ends sessions on a key file read approvals, spent attempts and the public parts of records. The test of a share's own hash always passes (section 4). So does the test of the tag on a mark, which reads $`\mathsf{hk}_i`$ under a label of its own, since an image holds only marks that its host stored. C4 reads tags, and C8 reads forms. On private parts C3 reads only what the adversary handed over, and decapsulation shows no failure. The local outputs, the key and the mark, are public. C2, C3, C5 to C7, C9 to C11, E1, E6, E7, Pick and the forms of E2 and E5 on sums read public values. Only E3, E4 and the own forms of E2 and E5 read secrets, and each has one outcome per instance, since an echo has fixed all its inputs. No check reads $`b`$.

Two rows are new in kind. Private parts of replies do not enter the digest. So a copy of a receiver can be resumed after toss 4 and the weights are known, on dealt points that are shifted so that its lists for C9 and C11 stay equal. It passes on recorded replies and stores a second version under the same name. In a play of key generation with the engine and C6 ideal, such a version was stored in 3 runs of 3, with a chosen shift modulo $`P`$ and $`q`$.<sup>[measured](../code/calc/security/resets-lift-moulin-unaided-keygen.py)</sup> A copy that took other ciphertexts from corrupt peers may also store other keys to them. With a repeated string both versions send on the same pads in a later batch. Where a step is linear, the difference is a shift. $`\mathsf{Lift}`$ and the reduction of $`\mathbf{z}^{(i)}`$ to $`[0, q)`$ are not linear, and there the difference shows the party's own values (section 9).

## 4. Channels (Games 1 and 2)

The *origin* of a pairwise key is, as in the static proof, the pair of parties with $`\mathsf{ctx}`$, and a stored key is an origin of its own. In a key session the instance $`(i, \mathsf{sid})`$ makes one ciphertext for each peer, but for pairs inside $`S`$ in a resharing, which keep their stored keys. The *true origin* of two honest parties on $`\mathsf{sid}`$ holds the two ciphertexts of their instances, or is the key that the named share stores. Any other origin that a process holds for an honest peer is *false*.

**Game 1** gives each triple of host, string and task one uniform nonce, and each instance one set of uniform coins, by step, number and input. It lets a process that would decapsulate an honest ciphertext take the sender's secret. It aborts at two equal nonces of different triples, at two equal host keys, at two equal ciphertexts of different instances to one host, at an honest ciphertext that its host received before it was first made, and at a collision of $`\mathsf{Hash}`$ on inputs that honest processes hashed. As in the static proof, this game and all later ones leave out the hash that ends a stored share, and its test. **Game 2** is static Game 2. The static proof hands four kinds of stream to the adversary from this game on. No game of this file does so, and static Lemmas 3 and 4 do not use it.

**Lemma 1.** $`\mathsf{win}_0 \le \mathsf{win}_2 + \mathsf{CR} + Q_{\mathrm{ct}}(\mathsf{KEM} + 2^{-174.8}) + 5\mathsf{PRF}^\ast + Q_p(Q_{\mathrm{ct}} + 1)2^{-248} + 2^{-179}`$.<sup>proof</sup>

*Proof.* Follow static Lemma 1. The first use of $`\mathsf{PRF}`$ makes the function under each $`\mathsf{hk}_i`$ random, and supplied strings are inputs of the adversary's choice. Nonces and coin keys have distinct labels, so a published nonce says nothing on a key. A process on $`\mathsf{sid}`$ found its nonce in the list (C2), and off the abort the nonce fixes string and task. So all processes of an instance hold the same three coin keys, and keys of different instances have different inputs. The second use makes the streams under these keys random, and processes that read one input get the same bytes.

An ML-KEM seed is a function of instance and receiver, so copies repeat a ciphertext, and the hybrid runs over $`Q_{\mathrm{ct}}`$ distinct ones. Its reduction gives the challenge to all processes of the instance and answers the other decapsulations by its oracle. So $`\mathsf{KEM}`$ is taken at up to $`255Q_p \lt 2^{80}`$ decapsulations under one key, where the static proof needs $`255Q_{\mathrm{run}} \lt 2^{72}`$. The prices of $`\mathsf{KEM}`$ in section 2 do not read this count.

Let a process of $`i`$ derive a key for honest $`j`$. The term under the secret that the instance of $`i`$ drew has an input that holds the whole origin. It is read only by processes of $`i`$ and $`j`$ that hold this origin, and they all derive the same key. So keys of distinct origins are independent and uniform. A step derives at most 255 of them, which gives the count under $`\mathsf{PRF}^\ast`$. A step receives at most 255 ciphertexts and tests at most 255 tags. So an early copy of a ciphertext has chance $`255Q_pQ_{\mathrm{ct}}2^{-256}`$. In Game 2 a tag that no process made is unread, so each test would pass with chance $`2^{-256}`$, whatever failed before. For the keys that key sessions derive, start this rule before the fifth use of $`\mathsf{PRF}`$. Then versions of one name hold one key for each honest peer, as in Lemma 2(c), and the fifth reduction tests the budget without these keys. The rest is $`Q_{\mathrm{ct}}^22^{-256} + Q_p^22^{-513} + 2^{-290}`$ and cut draws, below $`2^{-179}`$. $`\square`$

**Lemma 2 (paths and the chain).** Call an input of a pad *closed* once each party of $`\mathcal{H}`$ has a process that sent on it. On every path of Games 2 to 6 and of the hybrids between them, up to an abort or end:<sup>proof</sup>

- (a) Processes with equal digests have the same task, nonces, common fields, requests and picks. Each input of the function of an origin names its purpose and one $`\mathsf{sid}`$. Under a false origin, an input is read by processes of only one party.
- (b) If a process of $`j`$ passes an echo, then each other honest sender $`i`$ has a process that holds the true origin for $`j`$ and the same digest, has passed all earlier checks, and sent the listed value.
- (c) Static Lemma 2(d) holds, with *a process of $`i_0`$ on this* $`\mathsf{sid}`$ for $`i_0`$. Versions of one name agree in all that it lists.
- (d) Let $`g`$ be good for $`\mathsf{sid}`$ now. Each input that has closed, and each digest on which a process has passed an echo that $`S`$ sends, lies on the path of $`g`$. So in each round at most one input of a pad closes, each such echo passes on at most one digest, and each online round of an attempt closes on at most one input. If an input closes, all earlier padded rounds have closed on its prefixes.
- (e) In the same case, and from Game 3 on, each of tosses 1 to 4 gives one total to all processes that pass its echo, the digest after the final check is the same at all that pass, and all lists for C11 read one set of weights.

*Proof.* (a) Unwind the chains of $`\mathsf{Hash}`$. Each input holds a label with $`\mathsf{sid}`$ or a digest. Let processes of $`i`$ and $`j`$ read one input under one origin. Both are on the $`\mathsf{sid}`$ that it names, and the origin holds the own ciphertext of each. So it is true. A false origin never turns true, since a ciphertext that was received before it was made aborts Game 1.

(b) By Game 2's rule a process made the tag on the same origin and input. The input puts the sender's index first and holds the digest, so the process is one of $`i`$ on this transcript, and by (a) the origin is true.

(c) The static proof uses (a), (b), C1 and the equality of common fields, and never that a party has one run. Two writers of one name passed echoes at toss 1 under true origins, so they store the same key for each honest pair. The tests on other records, in C1 and at the store, only end a process, and no step of the static proof uses them.

(d) A closing needs a message of $`g`$, and a pass needs its tag, by (b). On its path $`g`$ sends each round once. C12 gives an attempt one place in one request on that path. A process that holds a digest has sent the earlier rounds on its prefixes.

(e) All commitments to tosses stand in the common part of round 1's reply. A process opens toss 4, or passes any later echo, only after the echo of toss 1, which $`S`$ sends. So all hold one list. An honest entry opens to the piece of its instance by (b) and C2, and Extraction (Lemma 3) fixes the others. The last reply of the final check has no common content. A list for C11 follows the echo seed-open or weights, which $`S`$ sends on a digest that has taken in the weights. $`\square`$

## 5. Commitments, the target and trapdoors (Games 3 and 4)

**Game 3** is static Game 3 with a table. An honest commitment is named by its instance, its echo and the input of its stream of $`\mathsf{rnd}`$. The first process that makes it draws a uniform pair, and later ones repeat the pair. The first process that opens it writes $`G`$, and later ones repeat $`\mathsf{rnd}`$. The game aborts if that input was read or written before.

**Lemma 3.** $`\mathsf{win}_2 \le \mathsf{win}_3 + Q_h^22^{-513} + Q_hQ_p2^{-512}`$, and Hiding and Extraction hold as in static Lemma 3, where *the step that opens* is the first one in any process. For a check share Hiding holds from Game 4⁺ on, since until then the name reads the value.<sup>proof</sup>

*Proof.* The name of a commitment fixes its value. A piece of a toss is a function of the instance, and for a check share the value is part of the input of the stream. So distinct names have independent $`\mathsf{rnd}`$, and one $`\mathsf{pad}`$ never covers two values. The games agree unless someone else, another honest commitment included, reads $`G`$ at the input of an unopened commitment. A read names one session, index and echo, under which there are at most $`Q_p`$ of them. The rest is the static proof. $`\square`$

**Game 4** fixes the target as static Game 4 does, by the ordinal of an instance $`(i_0, \mathsf{sid})`$ of key generation at its committee. It ends with no win before a step that would leave a session of the target with no good signer. It can test this, since it sees all traces, and a win needs the budget. Some later games do not form the secret parts of a record. So from Game 4⁺ on the test compares two versions by their shifts (section 6) and their keys to corrupt peers, which are known. By Lemma 2(c) versions agree in all else. Before the first step of $`i_0`$ on an identifier, $`i_0`$ is good for it, so the test starts in time. The first write of trapdoors is unchanged. The *seed opening* of a key session is now the step at which the last party of $`\mathcal{H}`$ opens its piece of toss 2 for the first time.

**Lemma 4.** Static Lemma 4 holds for this game, with the same cost.<sup>proof</sup>

*Proof.* Fix the target and add the end first, which loses no win. A process opens toss 2 only after it has passed the echo of toss 1, so all openers hold one list of commitments (Lemma 2(e)). At the seed opening all other honest pieces are open, Extraction fixes the corrupt ones, and the last piece is unread (Hiding). So the total is uniform given the past, and the abort costs $`Q_h2^{-512}`$ for each of at most $`Q_c`$ key sessions. A pass of the echo of toss 2 needs an opening by each party of $`\mathcal{H}`$, so it comes after the seed opening and gives its total. A writer passed there, or passed the echo crs-seed, whose honest entries are that total. The hybrids and the induction are those of the static proof. $`\square`$

The static seed opening read the pieces of other honest parties early. This one reads none, which section 7 uses.

## 6. Lazy pads (Game 4⁺)

The static proof hands the streams labelled prep, nonce-pad, check and reveal to the adversary. Under copies this would show a party's values on many replies. We keep all streams between honest parties secret and draw each padded message when it is sent.

Fix any $`\mathsf{sid}`$, a label among prep, load, reveal, check and online, and an input of that label. A process $`p`$ of $`i \in \mathcal{H}`$ forms $`\mathsf{val}_p`$ in a finite abelian group and adds its zero-share. For the key step the group is $`\mathcal{O}/\mathsf{Q}_2`$, and the message is the rounding of the sum. For the label check, *to send* means to send a commitment to the sum. Let $`p_i`$ be the first process of $`i`$ that sends on the input. **Game 4⁺** forms the sums, less the streams shared with corrupt parties, as follows.

1. If the send of $`p_i`$ does not close the input, draw a uniform $`m_i`$. If it closes the input, set $`m_i`$ so that $`\sum_{j \in \mathcal{H}} m_j = \sum_{j \in \mathcal{H}}\mathsf{val}_{p_j}`$. Take the sum of $`p_i`$ under true origins to be $`m_i`$.
2. Any process $`p`$ of $`i`$ takes $`m_i + \mathsf{val}_p - \mathsf{val}_{p_i}`$.
3. For each false origin $`o`$ that $`p`$ holds, add a uniform term $`D_o`$, drawn once for $`o`$ and the input.

For the label check all $`m_j`$ are drawn at the closing, and a commitment is named by digest and offset from $`m_i`$ in place of digest and value. Also, an encryption to an honest party is a uniform string, drawn once for each origin. Under the true origin the stream is set to string less point.

**Lemma 5.** $`\mathsf{win}_4 = \mathsf{win}_{4^+}`$. On this input the view reads the values only through the sum at the closing and the differences in rule 2.<sup>proof</sup> An exact count on a toy with three honest parties and small groups, and no label check, encryption or rounding of the key step, gives distance 0 for three adversaries (versions, a side branch, a false origin), and 0.62 to 0.88 with one rule changed.<sup>[computed](../code/calc/security/resets-moulin-unaided-pool.py)</sup>

*Proof.* Index one random function by $`\mathsf{sid}`$ and each pair of $`\mathcal{H}`$, and let the true origin use it, also before both ciphertexts exist. At this input a false origin has an independent uniform value that only processes of $`i`$ read (Lemma 2(a)). Write it as the true value plus $`D_o`$, which is a bijection. On the complete graph on $`\mathcal{H}`$ uniform edges give vertex sums that are uniform among vectors of total zero, so any $`\lvert\mathcal{H}\rvert - 1`$ of them are independent and uniform, and the last follows (adaptive Lemma 1). No other step reads these edges. Use induction on the sends.

A committed sum is read only at an opening, which follows a pass of the echo of commitments and so the closing (Lemma 2(b)). On one digest distinct offsets give distinct values. For encryptions, the point is a function of the sender's instance. A receiver reads a stream only after the echo of toss 1, so under the true origin and after the string has left with the tag. $`\square`$

False origins between signers occur only in round 2 of key generation, since later steps follow the echo of toss 1. Lemma 5 needs no budget. In a session of the target an input off the chain never closes (Lemma 2(d)), so there the view reads only differences.

**References and shifts.** Each instance is given *reference values*. Its share of a slot of a ciphertext is the slot of its phase; its share of a hidden slot is minus the slot of $`\mathsf{hm}_\pi`$. Its reference value as a receiver is the sum of the points that honest dealers made for it. A process holds these values plus a shift. The shift consists of the hidden slots handed to the process and of its received sum less the reference. The second part is known, because it equals the change to honest strings plus corrupt strings less their streams. A version of a stored share is the reference point of its key session plus a shift, and it has keys to corrupt peers of its own. Each padded value in Table 3 is linear in the process's shares, with factors fixed by the input; the exceptions are $`\mathsf{Lift}`$ in loading and $`\mathbf{z}^{(i)}`$ in round 4. With these two exceptions, each difference in rule 2 is a shift.

## 7. The engine (Game 5)

The secrets that the engine's proof hides stay those of $`i_0`$, also if $`i_0`$ is hit. A *target instance* is an instance $`(i_0, \mathsf{sid})`$ of the target, and it takes the place of a target run. All other instances keep their real code in all games, so no notion of a served run is needed.

**Definition ($`\mathcal{F}_{\mathrm{prep}}^+`$).** Take $`\mathcal{F}_{\mathrm{prep}}`$ of static section 6 on reference values, with names given at the first honest pass of the session. Rule 2 speaks of the values opened on the digest of the passer. One rule is added: each process holds the reference values of its instance plus a shift on product shares and private outputs, which the adversary names when the process takes the reply, before or after the first pass. An honest announcement is true on what its process holds.

**Reading a session.** We amend engine Definition 1. By Lemma 2(d) the key step closes on at most one digest $`\mathsf{dg}_1`$, and a pass of the echo of toss 1 implies this closing, since tags leave with the key step. At the closing each party of $`\mathcal{H}`$ has passed C2 on that reply, and its round 1 is a function of its instance. So the reply is whole, and (X1) never occurs. Extracted pieces, the values marked $`\dagger`$ and *good* in the engine's sense, which we call *short* here, are read from this reply at the closing. Names use reference values, so the rest's total of a hidden slot is the slot of $`\mathsf{pv}_\pi`$. (X2) says that some process of $`i_0`$ passes E5 to E7 in a session that is not short, or after a false opened value. (X3) is Tail for the instance, and (X4) is tested at the first Commit of any process of $`i_0`$.

**One value for each step.** By Lemma 2(d) and (e) the steps of $`i_0`$ that read its secrets happen once for each target instance, in this sense.

- JointKey is evaluated at the closing of the key step, and each opening of the program at its closing (Lemma 5).
- Multiply follows the echo of toss 1. The projections and $`\mathsf{pf}^\circ_\pi`$, which is $`\mathsf{pf}_\pi`$ without $`\mathsf{dp}_\pi`$, read the instance, $`\mathsf{dg}_1`$ and toss 1. The first process forms them. Each process rounds $`\mathsf{pf}^\circ_\pi`$, after it has added at rank 0 the public $`\mathsf{dp}_\pi`$ of its own reply.
- Commit follows the echo of toss 2 and reads the instance, $`\mathsf{dg}_{\mathsf{last}}`$ and the total, and no hidden slot. Respond follows the echo of toss 3 and reads the instance and the challenge, which is the early one.
- Points to corrupt receivers are functions of the instance. An announcement for C9 is the value of $`\mathsf{fb}_\iota + \langle\mathsf{cv}_\iota, \mathsf{f}\rangle`$ at the receiver, on one toss 4, plus a shift.

With these readings the facts (F1) to (F5) of the engine's proof hold as follows. (F1) and (F2) are Lemma 2, (F3) is Lemma 4, Lemma 5 replaces (F4) and the remark that a pad is a fixed term, and (F5) is Lemma 3. Engine Lemmas 1 to 10 speak of programs, rings and distributions and do not change. In engine Lemma 11, part (a) holds with at most five keys for each target instance, (b) is part of Game 4⁺, (c) is void, and (d) holds at the closing. Parts (e) and (f) hold on reference values, and (h) holds as it stands. Part (g) holds since a pass needs the last echo of a process of $`i_0`$ on the passer's digest, and of a process of each honest receiver.

**Lemma 6 (losses).** In engine Game 4.0, $`\Pr[\mathrm{Lose}] \le Q_{\mathrm{run}}(\epsilon_{\mathrm{snd}} + 2^{-1017}) + Q_{\mathrm{ses}}2^{-161.8} + 129Q_h2^{-512} + 2^{-93000}`$, which is below $`Q_{\mathrm{run}}2^{-130.71}`$ at the caps.<sup>proof</sup>

*Proof.* A hit party may open its pieces early on a side branch, so a toss need not be fresh at the opening of $`i_0`$. When (X2) occurs, some $`h \in \mathcal{H}`$ is good, since the game has not ended. For each instance $`(h, \mathsf{sid})`$ in a session of the target let $`E_h`$ be the event that (X2) occurs while $`h`$ is good. We bound each $`E_h`$ and sum.

On $`E_h`$ the party $`h`$ has opened tosses 1 to 3 on its path, once each. Draw each piece of $`h`$ at its first opening in any process, which on $`E_h`$ is this one. Nothing reads it before: commitments hide, Game 4.0 reads no piece early, and the seed opening reads only open pieces and the one that opens. Take the step in which $`h`$ reads the reply to round 1. On $`E_h`$ each honest entry of that reply is the round 1 of its instance. If an instance sent its round 1 after this step, its uniform commitments met the listed ones, with chance at most $`127 \cdot 2^{-1024}`$. Otherwise each total is the piece of $`h`$ plus a term that is fixed before the opening. No process reads the streams of a toss before a pass of its echo, which needs the tag of $`h`$. So a total was read before with chance $`2^{-512}`$ for each total that was queried under $`(\mathsf{sid}, \iota)`$, and these terms sum to $`128Q_h2^{-512}`$ over all $`h`$.

Now run the proof of engine Lemma 12 on the view of $`h`$. It needs round 1's reply fixed before toss 1, the key, projections and opened values before toss 2, and claims and first moves before toss 3, and the path of $`h`$ has this order. The process of $`i_0`$ that passes E5 to E7 has passed all three echoes, so it holds the view of $`h`$ up to toss 3 and has passed E1 and E2 on it. Its own reply to Respond supplies the responses, and outcome (d) speaks of all responses. Steps 3 to 7 read only this view, the trapdoors, the honest entries and Tail. So $`E_h`$ has chance at most $`\epsilon_{\mathrm{snd}}`$ beside these terms, Tail and Ker.

Tail is bounded for each target instance as in engine Lemma 13. For (X4), each process opens toss 3 after its Commit, so at the first Commit of $`i_0`$ its piece is unread, and the list is the one of Lemma 2(e). The argument of engine Lemma 13 gives $`Q_h2^{-512}`$ and $`2^{-367}`$ for each target instance. $`\square`$

**Lemma 7 (hints, redraw and hops).** Engine Lemmas 14 to 18 hold with target instances for target runs and $`\mathcal{F}_{\mathrm{prep}}^+`$ for $`\mathcal{F}_{\mathrm{prep}}`$.<sup>proof</sup>

*Proof.* *Lemmas 8(c) and 14.* Each draw of $`i_0`$ is made once for its instance. Each row of engine Table 2 has one matrix, fixed at the closing of the key step, at the first Multiply or at the first Commit. So each hint is formed at most once, at a step that the past chooses, as engine Lemma 9 asks. The masks $`\mathsf{kd}, \mathsf{kd}'`$ are first read at the closing and may be drawn there.

*Lemma 15.* E3 and E4 are tested on one toss and one challenge, so engine Lemma 7 applies once. Forms (A) to (C) rewrite the values in the list above. Item 3 of form (C) gives $`\mathsf{pf}^\circ_\pi`$ whole from hints, samples, values marked $`\dagger`$ and $`\mathsf{pv}_\pi`$, with no term in the reply $`\mathsf{Ko}`$. So other roundings at rank 0 read nothing more.

*Lemma 16.* Before the first pass the shares of $`i_0`$ have the five readers of the engine's proof. Put the uniform draws of Game 4⁺ into $`\mathsf{oth}`$, in place of the pads. The openings of $`i_0`$ read its shares only at closings, as true values less fixed terms, and each closed input is a prefix of the passer's digest (Lemma 2(d)). Differences in rule 2 are shifts. Several announcements of one receiver differ by shifts, so they put one condition on the polynomial of $`i_0`$. So the set $`\mathcal{Y}`$ of engine Lemma 1(b) is the same.

After the pass a stored copy may still run a step of the engine. All padded rounds of the engine have closed by then, and no other input of these rounds closes. So the step repeats a value of the list above, adds a shift to a message $`m_i`$, or sends a uniform value. Points to corrupt receivers and announced values are kept by the redraw, since each honest receiver has announced on the passer's digest. (X2) cannot occur any more, since the session is short and its opened values are true. So no such step reads the shares of $`i_0`$.

*Lemma 17.* Before the closing of the key step the processes of $`i_0`$ read groups 1 to 3 only through the samples and, for points to corrupt receivers, through the noise modulo $`P`$. So Game 4.6 and the stages may test *short* at the closing, and a stage gives up there. If the key step never closes, no pass follows and the stage outputs 0. The hybrids run over target instances, and the guess among $`128Q_c`$ matrices is unchanged (Lemma 4). Two target instances have different identifiers, so each reads the other only through messages.

*Lemma 18.* The simulator runs the code of Game 4.7 for target instances and real code for all others, with the rules of Game 4⁺. It names each shift when a process takes its reply. It fails a process of $`i_0`$ at E7 for (X2), and each Commit at E3 for (X4) in an instance that is not accepting. It reads no stream between honest parties, since Game 4⁺ has none left in the engine. $`\square`$

**Theorem 2 (the engine under copies).** For each event $`W`$ as in Theorem C, which may also read the adversary's moves, $`\Pr_{4^+}[W] \le Q_{\mathrm{run}}2^{-130.7} + e^{Q_{\mathrm{ses}}2^{-75.78}}(\Pr_5[W] + Q_{\mathrm{ses}}\mathsf{Eng})`$.<sup>proof</sup> Chain Lemmas 6 and 7 as in the proof of Theorem C. Static Lemma 5 on free values holds for reference values, with the same proof, since truth is read on them and honest receivers hold one toss 4.

## 8. After the final check (Games 5° and 6)

We follow static section 7, with closings in place of the steps of $`i_0`$. *Known* keeps its meaning, and shifts are known. A *call* is one Reveal or AssertZero of a session, on the digest where its label check closes. The errors of its rows and the loading error $`\mathsf{er}`$ are those on this digest, and the loading has closed before. By Lemma 2(d) and (e) a session has one input for loading, at most two calls, and one chain of rounds for each attempt.

### 8.1 The pool

At the first pass of a batch each $`i \in \mathcal{H}`$ has an instance. Its *element* is $`e_i = (u_i, \zeta_i)`$. Here $`u_i`$ lists $`\bar{\mathbf{x}}^{(i)}`$ for each attempt that is not void and $`\mathbf{s}_1^{(i)}`$, as the path of $`i`$ forms them if $`i`$ is good at that time, and otherwise from the reference values and the streams between honest parties only. The part $`\zeta_i`$ lists the dithers, which are functions of the instance and the one digest after the final check. An element is *shown* to the game's known values at the first pass if its party is hit by then, and otherwise before the step at which the party is hit.

**Lemma 8 (pool).** It is exact to draw, at the first pass, a list of $`\lvert\mathcal{H}\rvert - 1`$ independent elements with uniform $`u`$, and a *virtual* element whose $`u`$ completes the sum to $`(\mathbf{x}, \mathbf{s}_1)`$ less a known term, and to show the next element of the list at each hit.<sup>proof</sup> On the same toy an exact count gives distance 0 with one or two hits. With all three hit, each simulator that reads the secret only at the closings is off by 2/9 or more.<sup>[computed](../code/calc/security/resets-moulin-unaided-pool.py)</sup>

*Proof.* The streams labelled nonce-pad and share between honest parties have one input each and enter only the $`u_i`$. So the $`u_i`$ are uniform given their sum, which is $`\mathbf{x}`$ less named shares and $`\sum_{\mathcal{H}}L_i\mathsf{sq}_i`$, up to shifts. The $`\zeta_i`$ are independent and alike.

By Lemma 5 the view reads elements in two ways. A nonzero difference in rule 2 needs two processes whose traces branch, so the party is hit and its element is shown. Each process of a hit party holds $`u_i`$ plus a shift, so its values are then known. The sums at the closings of loading and of round 4 hold $`\sum\mathsf{Pack}(\mathbf{w}^{(i)})`$ and $`\sum\mathbf{z}^{(i)}`$. A party that is not hit has one version, since its trace lists the record and a swap leaves it in memory. It enters only through its element, under the common $`\mathbf{A}`$, parameter set and $`c`$. So these sums are known terms plus symmetric functions of the elements not yet shown. This is the setting of adaptive Lemma 2, and the budget leaves one element unshown. $`\square`$

### 8.2 Messages first (Game 5°)

Identify $`\mathbf{s}`$, $`\pmb{\kappa}`$, $`\mathsf{sd}`$, $`\mathbf{x}`$, $`E`$, $`r`$ and the wide integers of $`i_0`$ with the secrets of $`\mathcal{F}_{\mathrm{sign}}`$, as in static section 7.1, and its dither with that of the virtual element. The wide integers can stay at $`i_0`$, since they enter only dealt points and a linear field of loading. By Lemmas 5 and 8 only the values of Table 4 need a rule. Each block of uniform values is a free value of static Lemma 5, and the closing or list in its row is its first reader: a send that closes nothing reads no value, and a difference reads only shifts and shown elements. Each row occurs once for its block, by Lemma 2(d) and (e). So the game may draw the value and solve for the block, as in the static proof.

**Table 4. Values after the final check**

| Value | Hidden by | How it is drawn |
|-|-|-|
| sum of loading on $`\mathsf{K}`$, $`\mathsf{mw}`$, $`\mathsf{mb}`$ | $`\mathsf{M}`$, $`\mathsf{mw}`$, $`\mathsf{mb}`$ | uniform; call it $`\mathsf{hs}`$ on $`\mathsf{K}`$ and $`\mathsf{hs}_w`$ on $`\mathsf{mw}`$ |
| sum of loading on $`\mathbf{s}_1`$ | nothing | $`\mathbf{d}_W + \mathsf{kn}`$ |
| sum in step 1 of Reveal | nothing | the true values of the rows at the factors of the closing digest, less known shares |
| lists for C11 | free coefficients of $`i_0`$ in $`\mathsf{fb}^q`$ | $`\mathsf{lp}_j(i) + \mathsf{kn}`$, with $`\mathsf{lp}`$ as in static Table 4, drawn at the first list |
| sum of the check shares of a call | the row keys of the call | known if no row has an error, else uniform |
| sums of online rounds 1 and 2 | nothing | the true $`\mathbf{W}`$ and the true $`v`$ at the pick of the closing digest, less known shares |
| sum of round 3 | $`\phi`$ | uniform |
| sum of round 4 | the keys of the cover rows | the virtual element's $`\mathbf{z}`$ plus $`\mathsf{kn}`$ if $`\phi + \tilde{\delta} = 0`$, else uniform |

*Stored shares.* The two sums of static section 7.1 hold for reference points. A version adds a shift, so they hold for whichever versions the first senders hold, and each loading error is known.

*Round 1.* Let $`\mathbf{x}^{\mathrm{kn}}`$ be $`\mathbf{x}`$ less the virtual element's part, which is known at the first pass. Solving for $`\mathsf{mw}`$ gives $`\mathsf{dw} + \mathsf{mw} = \mathsf{Pack}(\mathbf{w}^{\mathrm{virt}}) + \mathbf{W}^{\mathrm{kn}}`$. Here $`\mathbf{W}^{\mathrm{kn}}`$ adds $`\mathsf{dw} - \mathsf{hs}_w`$, the named shares of $`\mathsf{mw}`$ outside $`\mathcal{H}`$, and the packed values of the list, with the shifts of the first senders for elements that were shown when the loading closed. It does not depend on who gets an element later.

*Round 4.* The virtual $`\mathbf{z}`$ is $`(\mathbf{y}^{\mathrm{virt}} + c\mathbf{s}_1) + c(\mathbf{s}_1^{\mathrm{virt}} - \mathbf{s}_1)`$ in $`[0, q)`$, and the last factor is known. The arguments on check shares and on the cover are those of the static proof, on the sum over all shares.

### 8.3 Public decisions (Game 6)

An attempt is *clean* if round 4 closes on a digest whose $`\mathbf{W}'`$, $`v'`$ and $`\tilde{\delta}`$ are the true sums. **Game 6** makes the four changes of static section 7.2 on the sums of Table 4. Pre is tested at the closing of a call on key rows. Lucky, which no step tests, speaks of the loading error on the digest of this call. Bad is now the event that, in a false call, a process of a party that is good at that time passes the echo of commitments on a list whose values are well formed and sum to zero.

**Lemma 9.** Static Lemma 6 holds for every honest process, and $`\mathsf{win}_5 \le \mathsf{win}_6 + \Sigma_2^\ast`$.<sup>proof</sup>

*Proof.* Let a process pass C6. It passed the echo of openings, so a good $`g`$ opened on its digest, which holds the list (Lemma 2(b), (d)). Then $`g`$ passed the echo of commitments on that list, and was good at that time. Honest openings are those of their listed commitments and Extraction fixes the others, so C6 tests the sum in Bad. The rest of static Lemma 6, and the proof that the games agree until Bad, Bad⁺, Lucky or Pre, read only these facts.

*Lucky and Bad⁺.* The key $`\chi`$ and the row keys are independent of the whole run of Game 6, which includes the choice of the digest that closes. Static Lemma 7 gives $`P^{-3}`$ for each session with a loading and for each attempt.

*Bad.* A hit party can open on one list and take another afterwards, so this event is bounded only at good parties. The test for Bad reads committed values early. So drop it, and end the game where a process passes C6 in a false call, which reads only opened values. By the first paragraph this game agrees with Game 6 until Bad. Fix an instance $`(h, \mathsf{sid})`$ and a call. In a false call all $`m_j`$ are independent and uniform. While $`h`$ is good it passes the echo of commitments on one list, in the step that first opens its commitment, so $`m_h`$ is unread (Hiding). Its own entry holds $`m_h`$ plus a known term, other honest entries hold $`m_j`$ plus known terms, and Extraction reads the corrupt ones from the list. So the sum is zero with chance $`P^{-3}`$. An instance has one call in a batch and two in a key session, and the $`Q_c`$ key sessions have at most $`128Q_c`$ instances in $`S`$. $`\square`$

**Lemma 10.** There is an adversary $`\mathcal{B}`$ in the signing game, with at most $`Q_c`$ conversions, $`Q_s`$ openings and $`Q_h`$ oracle inputs, such that $`\mathsf{win}_6 \le \mathsf{Adv}^{\mathrm{sign}}(\mathcal{B})`$.<sup>proof</sup>

*Proof.* $`\mathcal{B}`$ runs Game 6 as in static section 7.4. It draws the lists of Lemma 8 itself, and it plays other histories on their real values, with their copies. These share with the target only $`\mathsf{hk}_i`$ and ML-KEM keys, which Games 1 and 2 have made ideal, and the images, where tests on other records read public parts. A task may name a share of the target on an identifier where $`i_0`$ has no instance. No process passes the echo of toss 1 there, so none reads $`\mathsf{sh}_i`$ or $`\mathsf{sq}_i`$. KeyGen, the first output of Convert and Block come at the first pass of their session. The seed comes when step 1 of its Reveal closes. The sums $`\Xi^\circ_j`$, the bits and $`\tilde{\mathbf{t}}`$ come at the first closing or list that reads them, whose senders have passed C6 on $`\mathsf{sd}`$ or the echo weights, which a good $`g`$ sends after that check.

Open comes when round 1 closes, so $`M'`$ is signed, and $`\mathbf{x}^{\mathrm{kn}}`$ and $`\mathbf{W}^{\mathrm{kn}}`$ are fixed by then. Test comes when round 2 closes, and Release when round 4 closes on a clean attempt. By Lemma 2(d) each comes once for an attempt and in this order. Picks on side branches read $`H`$ at points of the adversary's choice, and $`Q_h`$ counts them. The virtual element is never shown. A win of Game 6 is a forgery on a message that never went to Open, or Pre. $`\square`$

Lemmas 1, 3, 4, 5, Theorem 2, Lemmas 8 to 10 and Theorem A chain to Theorem 1. Each abort and end reads moves, messages, queries and known values, so every later reduction can test it. With late approval, Release comes only when round 4 closes, and static Corollary 2 carries over. $`\square`$

## 9. Attacks on hit parties and the role of each pad

**A hit party's pieces can show.** Take two versions of a stored share that differ by a chosen $`\pmb{\varepsilon}`$ in $`\mathsf{sq}_i`$, and one string for both. On one digest the two messages of round 4 have the same pad and the same cover. Their difference tells, for each coefficient, whether $`\mathbf{z}^{(i)} + cL_i\pmb{\varepsilon}`$ passes $`q`$. Bisection gives $`\mathbf{z}^{(i)}`$ in 23 restarts, each on a version that a resumed copy has stored after the last answer. This works on any digest, and two challenges give $`\mathbf{s}_1^{(i)}`$ and $`\mathbf{y}^{(i)}`$. A restart loses the consent, so each restart needs a new approval at the hit party. Under all pads, 47 restarts after the first run give 1,280 of the 1,280 coefficients of both: 46 on chosen versions and one on the stored share for the second digest, each with a new approval of one message.<sup>[measured](../code/calc/security/resets-moulin-unaided-pads.py)</sup> Table 5 shows the play on a model of round 4 at the true $`q`$, $`P`$ and sizes, and its first row also [runs on the Rust core](../code/experiments/resets). So a proof that keeps the secret parts at one named party fails here. On the toy one such simulator is off by 0.39, and once the pad on the elements is handed out each simulator is off by 17/108 or more.<sup>[computed](../code/calc/security/resets-moulin-unaided-pool.py)</sup> The key stands, since $`\mathbf{s}_1^{(i)} = L_i\mathsf{sq}_i + \mathsf{zs}_i(\texttt{share}, \cdot)`$ holds a stream with the good signer that serves only this batch. With the digest left out of this pad's input, pieces from two batches add up to the key (2 of 2 seeds). Under all pads the play gives no signature.<sup>[measured](../code/calc/security/resets-moulin-unaided-pads.py)</sup>

**Table 5. Two versions under one pad**, 47 restarts after the first run, 46 of them on chosen versions, three seeds each<sup>[measured](../code/calc/security/resets-moulin-unaided-versions.py)</sup>

| Setting | Coefficients of $`\mathbf{s}_1^{(i)}`$ found, of 1,280 | Coefficients of $`L_i\mathsf{sq}_i`$ found |
|-|-|-|
| as specified | 1,280 | 0 |
| without the pad labelled share | 1,280 | 1,280 |
| as specified, plain copies of one version | 0 | 0 |

**Table 6. The traps of the [general analysis](../security/randomness.md#4-compiler)**

| Trap | In unaided Moulin |
|-|-|
| fresh coins in later rounds | none: dithers read the one digest after the final check, and the coins of a commitment read digest and value |
| draws need labels | nonce and coin keys have labels of their own (Lemma 1) |
| an abort in the clear | four checks read secrets, each once for an instance (section 3); none reads $`b`$ |
| a disclosure needs the echo | check shares open only after an echo and under the pad check; no step shows a key |
| tags identify no cheater | the base form names nobody |
| a party that leaves early | pads run over all of $`S`$ up to round 4; after the last message of $`S`$ in a resharing, new parties send only tags |
| later corruption | [a further file](resets-lift-moulin-unaided.md) asks for a good signer that never falls |

**What each pad is for.** The pads share and online are needed against attacks. Without the pad share, at 3 of 4 with one corrupt party, bisect one honest signer in each of two batches beside a good signer. The weighted shares add up to $`\mathbf{s}_1`$, which signs. Without the pad online, let the good signer approve $`M`$ while the hit signer approves only another message. Its messages in rounds 2 and 3 are affine in $`c`$, in $`cc^\ast`$ and in $`\mathbf{W}'`$. So 392 copies under other $`\mathbf{W}'`$ give them for $`M`$, two copies give $`\mathbf{s}_1^{(i)}`$ in round 4, and $`M`$ is signed, in 1 and 2 attempts, without the approval of one honest signer. The pad of any one round stops this play.<sup>[measured](../code/calc/security/resets-moulin-unaided-pads.py), 2 of 2 seeds each</sup> The pad load is needed once the pad prep is dropped: a side branch then shows the masks $`\mathsf{M}^{(i)}`$ of a hit party, loading shows its share, and shares that fall in different batches add up. In a play with the upload and key step real at the engine's degree and moduli, and the rest ideal, a copy after round 1 takes $`\mathsf{Kb} + 2^{60}`$. Its key step shows $`\mathsf{sk}`$, which opens the upload and so $`\mathsf{M}^{(i)}`$, and loading shows $`L_i\mathsf{sh}_i`$. Two batches give the key with no approval (2 of 2 seeds). With either pad kept the play fails.<sup>[measured](../code/calc/security/resets-moulin-unaided-pads.py)</sup> The pads prep, nonce-pad, check and reveal let the proof work with no guess of the good signer. Without them we know no attack on the key. A proof would have to redraw the engine's output at the good signer, by one hybrid for each instance as in adaptive Lemmas 4 and 7.<sup>sketch</sup> [The proof for later corruption](resets-lift-moulin-unaided.md#5-proof-of-theorem-2) takes this route and hands the pad prep to the adversary.

## 10. Scope

- **The budget lasts the life of a session.** A repeat or a resumed snapshot counts no matter when it occurs, even long after a batch was spent. In a batch of three with two corrupt signers, a repeat at the third that comes after all attempts were spent lets the adversary obtain the key.<sup>[measured](../code/calc/security/randomness-moulin-unaided-engine.py)</sup> When $`\lvert S\rvert = T`$ and $`T - 1`$ signers are corrupt, no hit is tolerated, and [one gives the key](../security/randomness-moulin-unaided-graupel.md#unaided-moulin). A signer set needs $`e + 1`$ honest signers to tolerate $`e`$ hits. If both honest signers of one batch are hit, which exceeds the budget, bisection extracts the key under all pads (2 of 2 seeds).<sup>[measured](../code/calc/security/resets-moulin-unaided-pads.py)</sup>
- **Corruption is static here.** [A companion file](resets-lift-moulin-unaided.md) proves the theorem against adaptive corruption, for a good signer that never falls, with the factors of the adaptive proof. If the good signer does fall later, its long-lived pair keys remove the pads from recorded side branches, and [the key can be lost](resets-lift-moulin-unaided.md#6-the-corollaries-and-a-later-fall). For the compiled form, [link keys](../security/randomness.md#6-adaptive-corruption-and-link-keys) treat this case.
- **Restored disks undo erasure.** Erasure plays no part in the theorem, which demands $`\lvert C\rvert \lt T`$ of each committee for all time, also after it has handed the key on. After a restore, the [rule for old shares](adaptive-mobile.md) no longer holds. A restore from before a key was stored enables a committee to generate a second key that signs,<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup> and it counts in $`Q_{\mathrm{kg}}`$.
- **Set-up must be sound.** A host whose $`\mathsf{hk}_i`$ or ML-KEM key came from a weak source counts as corrupt from the outset. With one cheater at 2 of 3, a seed of 12 bits is enough to find the key.<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup>
- **Approval.** A signature is proof that each honest signer approved at some process, and that the good signer approved on its one path. A consent held by a copy can be spent once in each clone, so two requests sign on one consent.<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup>
- **No claim that the key is usable.** C9 and C11 have no role here, as in the static proof. Since versions with chosen shifts pass both, a hit receiver may hold a share that spoils signing. Under a shift modulo $`q`$ no attempt signs, and under one modulo $`P`$ each batch fails C6.<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup>
- **Outside the scope of this theorem:** faults and [unequal builds](../security/randomness-faults.md), timing, the variants with three rounds and with identifiable abort, and the lattice commitment. [The same companion file](resets-lift-moulin-unaided.md#2-the-theorems) lifts Theorem 1 to quantum queries and to the strong form. Faults with a sound signer are studied in [a file of their own](moulin-unaided-faults.md).
- **Lean** does not check this proof, in whole or in part. The two lemmas on pads and pools that we cite have versions in the library [Adaptive](../lean/Adaptive/Main.lean).
