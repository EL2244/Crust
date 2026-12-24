# Gyre on an untrusted log

The engine set out here lets [Gyre](gyre.md) sign with no coordinator. A shared log that no party trusts fixes the order of the engine's steps. Nothing the log does can endanger the key's secrecy. Signing moves forward while enough honest parties stay running and the log keeps serving them. Readers are assumed to know Gyre already.

## Setting

[Gyre](gyre.md) computes an ML-DSA-65 signature inside a multiparty computation. That computation is the *circuit*, and the protocol through which the parties evaluate it on their shares is the *engine*. In Gyre's engine everything goes through one coordinator. Progress hinges on that coordinator and secrecy does not. Signing stops if the coordinator stalls, or if some party is slower than a timeout.

No such party exists among the validators of a blockchain. They do share an ordered log, which is the chain itself. A log may fork or stall, and cheaters may write some of its entries. Network delays have no upper limit.

Of $`N \le 128`$ parties, $`T`$ sign. The adversary corrupts up to $`f`$ of them statically, where $`T \ge 2f + 1`$, and also controls the log and the network. The verifier runs FIPS 204 unmodified at ML-DSA-65, with one long-term key. The design tolerates $`f = 8`$ corrupt parties when 17 of 25 sign.

A *committee* is a set of parties that holds the key in shares, and a resharing hands the key on to a new committee. Work comes in *sessions*, and a session signs, reshares the key or generates it. A session's *members* are the parties it lists. Members send each other direct messages over private links. The links are built from ML-KEM-1024 and an authenticated cipher and authenticated with ML-DSA-87 identity keys, and the bulky direct messages are known as *frames*. Either a chain or a single *sequencer* keeps the log, and a session's steps follow the order of the log's entries. An honest party will not join a session unless it *approves* the task and the committees named in it, and will not act on a message unless it approves that message.

## Overview

The circuit stays Gyre's, and the log stands in for the coordinator. Three changes set the engine apart from Gyre's:

- a party acts on a decision of the log (a dealing that counts, the message or an acknowledgement) only once $`T`$ parties have confirmed that decision to each other;
- a dealer that cheats a party can be convicted and the cheated party repaired, a necessity on such a log, where a cheated party is indistinguishable from a slow one;
- a multiplication step that fails is repeated, this time with proofs.

The engine's guarantees concern safety and progress. Safety holds for any log and any delays, and however many copies of a process are started from disk. A party is *steady* if it is honest and runs a single process that keeps running. Progress calls for $`T`$ steady parties and a log that accepts their entries.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-async-session-dark.svg">
  <img src="../../figures/gyre-async-session.svg" width="640" alt="One session: join, deal, repair, multiply, and then sign or reshare. Three of the five log entries shown let the session go on only through a gate of T echoes.">
</picture>

**Figure 1.** A session that signs or reshares. The log sequences its opening (OPEN), the dealings that count (DEAL), the message (MSG), the acknowledgements of new shares (FIX) and the certified output (CERT). Repair is skipped unless a dealer cheats.

The sections that follow trace a session through these steps in the same order.

## Agreement on log entries

Finding a DEAL, MSG or FIX (the *decisions* of a session) in the log is not enough for a member to act on it. The member first *echoes* the entry, which means sending its hash to the other members once. It echoes only the first valid entry of each kind and index, and a MSG only if it approves the message. It holds off acting until $`T`$ members, itself among them, have echoed that same hash.

The number of faulty parties that progress tolerates is $`a = \min(f, N - T)`$, which comes out at $`a = 8`$ for 17 of 25. A session's list has at most $`T + a`$ members. Two sets of $`T`$ echoes must then share at least $`T - a \ge f + 1`$ members, of whom at least one is honest and echoed only one hash. For 17 of 25 the list has at most 25 members, and two sets of 17 echoes have at minimum 9 members in common, 9 being $`f + 1`$. The consequence is that two honest members never act on different decisions, however the log reads, and the protocol leans on the log only to make progress.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-async-fork-dark.svg">
  <img src="../../figures/gyre-async-fork.svg" width="640" alt="A log that forks into two messages after the dealing; six of seven members echo the first and three the second, so members act on the first alone.">
</picture>

**Figure 2.** A fork in the log after the dealing, with $`N = 7`$, $`f = 2`$ and $`T = 5`$. Members 6 and 7 are corrupt and echo both messages, yet the two branches cannot both reach $`T`$ echoes. A false log is able to stall a session but never to create two challenges for one nonce.

Copies of a process are kept apart by the same means. On starting, a process draws a fresh identifier, its *life*, and the list of a session pairs each member with one life. A different life means that a copy started from disk cannot act in any session of the original, and such a copy never holds a prepared nonce, since nonces are kept in memory only and no rule writes them to the disk. In [Majority Moulin](../test-hidden/moulin-majority.md) the order is identical: agreement on the message comes before the opening of the commitment.

## Dealing, complaints and repair

The circuit runs on random values known to no party. Members deal random polynomials, a step shared with Gyre, and each member is sent its *points* (the value of each polynomial at its own position), which are its shares. Consistency of the points is tested with one masked random linear combination of all the polynomials. When the test fails, Gyre throws the batch away. Here a member given bad points is indistinguishable from a slow one, so throwing the batch away is insufficient: the cheated member must be able to prove that it was cheated, and the others must then repair its points.

To make this possible, the dealer prepares for complaint and repair from the start. Two ingredients go into a member's points: a stream under a key that the dealer hands the member, and a list of corrections. Among all members, the dealer secret-shares the stream key of each member. Each member's corrections are encoded with an error-correcting code into *slices*, with one slice going to each member. Hashes of all this go into a header, and the members sign the header's hash.

A member that lacks points that pass the test rebuilds its stream key and corrections from the shares and slices that $`f + 1`$ members send it. If even these fail, it lodges a complaint by publishing the $`f + 1`$ shares of its stream key and one weighted sum of its corrections. The complaint is short, and any holder of the session's entries can test it against the header. The result is a public conviction of the dealer, and an honest dealer can never be convicted.

Repair is done in two hops. Think of the cheating dealer's dealing as a table whose rows are the members' points and whose columns are the slices, the victim's row being the bad one. In the first hop, each member that has convicted the dealer, and whose own points passed the test, hands every other member $`r`$ the slice of its row in column $`r`$. In a column, the correct values lie on polynomials of degree $`f`$; from $`f + 1`$ slices that pass a test against the header, $`r`$ obtains the victim's entry in that column. In the second hop $`r`$ passes that entry on to the victim, which decodes its row from the entries that reach it. When the log serves a session, each steady member is left holding correct points.

Given the time this takes, dealings can be pipelined: a second session deals while the first is signing.

## Multiplication with a fallback

Because the circuit multiplies secret values, the engine has to compute products of values held in shares by the members. One member is assigned to each product as its *king*. Members send their parts of the product to the king, each part masked by a pad. The king adds up the padded shares and returns the sum, mirroring Gyre's coordinator. A *step* is a set of products computed together.

Because a corrupt member could send a false part, a single weighted check covers all the products of a step and uses one point from each member. These points lie on a polynomial of degree $`2f`$. Any $`3f + 1`$ of them include $`2f + 1`$ honest ones, enough to determine the polynomial. In the 17-of-25 setting $`3f + 1`$ equals 25, which means every member must respond. The first DEAL settles the form of the check for the session: if it holds statements of at most $`3f`$ members, each member attaches a short proof to its point, and $`2f + 1`$ points whose proofs stand are enough.

When the check fails or the timer of any member expires, all members fall back to a second run of the step, and for every later step of products in the session they use this run only. In this run the members deal fresh sharings of zero, each member proves its shares of the products by a sumcheck that the committee verifies in shared form, and a king accepts nothing that fails. Proofs of this kind on secret-shared data were introduced by [Boneh et al., 2019](https://eprint.iacr.org/2019/188), and [Boyle et al., 2020](https://eprint.iacr.org/2020/1451) introduced their use for each party's shares of products.

Each of the two runs produces correct values. Corrupt parties can force the second run, which spends bandwidth and leaves correctness unaffected. Because a timer need only expire eventually, a session that the log serves requires no bound on delays.

## Resharing to late newcomers

To reshare, the old members compute each newcomer's share, along with a lattice commitment to that share, inside the computation. The session concludes with an *output*, which is certified on the log (CERT in Figure 1) and names the committee that generated it. The members give each newcomer its share in private. The newcomer encrypts it under a pad derived from a seed on its disk and from the names of the session and of both committees, and signs the result as its acknowledgement. The public output carries the encrypted share of every newcomer whose acknowledgement is on the log (FIX). Because the pad reads these names, the share opens only in an output that names this session and its two committees. Because the session cannot wait for every newcomer, the shares of up to $`a`$ newcomers are opened in the clear. Which newcomers these are can be decided by a single corrupt party or a single delay, even among those that acknowledged.

The stored shares allow for these openings, since they lie on polynomials of degree $`f + a`$, equal to 16 in the 17-of-25 setting. Consequently the $`f`$ points of the corrupt parties and the $`a`$ opened ones together reveal nothing about the key. A subsequent session deals each stored share anew at degree $`f`$ and attaches a proof that it matches its commitment. The need to count opened shares against secrecy is the overhead that the lower bound on [changing committees](../walls/handover.md) identifies.

## Security and liveness

The proof takes frames as private and authentic, and the step to the specified links is [proved apart](../../proofs/gyre-forms-steps.md#2-the-theorem), under three premises on links that the specification does not state in full. The proof models the engine's hash as a random oracle, and it assumes MLWE with a binary secret for the hiding of the commitments and the unforgeability of the ML-DSA-87 identity keys. It also assumes that each committee ever approved by an honest process, client or operator has at most $`f`$ corrupt positions, and that honest processes and operators keep the rules and duties of the [specification](../../specs/gyre-async.md#2-model). The time of local work, and each choice that the rules leave to an implementation, are taken to show nothing. The bound has terms for forgery of ML-DSA-87 identity signatures and for the hiding of the commitments to shares, which rests on MLWE with binary secrets. It is proved for classical queries to the hash, and [in a like form](../../proofs/gyre-async-quantum.md) for queries in superposition. Then, for any log, the engine realises the arithmetic black box of the circuit. Honest members obtain correct values, and the adversary's view is simulatable from the values that the box opens. The shares in outputs and in resharings are correct. Within the unforgeability game, a message is treated as signed as soon as $`T`$ members of a single session, whether corrupt or honest, have echoed it, and no echo can be withdrawn. The reduction guesses the key generation that produced a forgery's key, at a loss of one bit per doubling in the number of key generations.<sup>[proof](../../proofs/gyre-async.md)</sup> After that, the argument tracks [the circuit's reduction](gyre-reduction.md) to a standard signer.

Progress relies on the steady members. Provided that messages among them are eventually delivered, the following holds in any session that the log serves: every dealing completes, every step completes by way of its kings or of the second run, and every set of attempts ends in a signature or runs out. Whether the log keeps serving sessions hinges on the chain or the sequencer. A chain is *consistent* if every honest process reads the same sequence of final blocks from genesis and starts from the states that the rules compute on it. A consistent chain or an honest sequencer keeps serving sessions under further premises: among them, delays are bounded from some point in time onward, restarts are finite in number, epochs are long enough, and steady parties keep approving the task.<sup>[proof](../../proofs/gyre-async-lines.md#1-model-and-premises)</sup>

## Cost

Compared with Gyre, the engine gives a signer that makes progress without trusting any party, and that is what the validators of a chain need. In a dealing that counts, a cheated member recovers its points from pieces that others pass along, or else publicly convicts the dealer and is repaired. When a multiplication step fails, it is rerun with proofs, but no party is identified as responsible. [ROAST](https://eprint.iacr.org/2022/550) makes FROST robust by retrying after identifiable aborts. This engine instead corrects errors inside each session.

The cost comes from the echoes, the slices behind each dealing, and a second run whenever corrupt parties force one. The cheapest attack involves no misbehaviour that could be proved, and so gets no party convicted. Corrupt parties stay on the list, answer liveness checks, and send nothing in sessions. Dealings then last until their timers run out and deliver the fewest values, and each step must come with proofs. A committee that signs few messages also bears the cost of attempts it prepared but never used.

## Limits

- The memories of $`f + 1`$ members of one session give the key. So do any $`f + 1`$ disks of a committee that holds the key, since their holders can join a session as $`f + 1`$ members. A restored snapshot, or a random source that repeats at boot, counts as one more corrupt member among the echoes; at 17 of 25 with eight corrupt parties, the design has no margin for it.
- The previous committee remains approved while the output that it endorsed is in use, and $`f + 1`$ of its identity keys can endorse a false copy of that output, under which signing reveals the key. The next resharing, or a resharing of the committee to itself, replaces the output, after which operators drop the old committee. For a past committee, disks and opened shares count alike, so $`f + a + 1`$ points of one output give the key. A disk whose random source was known also gives its party's dealings, so a single old disk can suffice together with $`f`$ corrupt parties that kept records. Each committee therefore needs new identity keys, seeds and link keys, including for a party that remains, and the old disk is destroyed once an output of a later committee that its operator approves is [kept](../../specs/gyre-async.md#82-operators): operators of $`f + 1`$ of that committee's positions have stored it and tested their encrypted shares in it, and on a chain a final block has installed it.
- Operators number the committees and destroy old disks in that order. Two committees named under one number can exclude a member and lose the key. An approved committee with more than $`f`$ corrupt members can give another committee a false number, and an operator that approves the first then destroys a disk still in use or keeps an old one.
- One wrong challenge or matrix at a single honest member can give the key to the corrupt parties, and so can two implementations that interpret a rule differently.
- A false log, more than $`a`$ faulty parties, or copies of one process that keep taking turns can stall a session. None of these reveals the key as long as each committee that generated, holds or receives it has at most $`f`$ corrupt parties. However, at 17 of 25, eight corrupt parties, a false chain and one restart of one honest party can get two blocks signed at the same height; across two approved committees of one key, a false chain needs no restart for this as long as both keep their disks and approvals.
- The proof carries over to adaptive corruption for classical queries, under three premises on links that the specification does not state in full. Because the commitments are binding, it must guess the corrupted set in each session that opens commitments, key generation included, and each such session adds a term to the bound. The guess costs 18.7 bits for one resharing at 17 of 25 and 69.7 bits at 67 of 100, and one bit more for each doubling of the number of resharings.<sup>[proof](../../proofs/adaptive-gyre.md#3-gyre-on-an-untrusted-log), [computed](../../code/calc/security/adaptive-gyre-soundness.py)</sup> The commitment is parameterised an [estimated](../../code/calc/margins/quoted.py) 52 bits above the key in quantum gates and 56 in classical gates, which covers about $`2^{33}`$ resharings at 17 of 25 and none at 67 of 100.

## Related work

Among earlier designs, the closest is the asynchronous ECDSA service of [Groth and Shoup, 2022](https://eprint.iacr.org/2022/506). It deals in advance ([also 2023](https://eprint.iacr.org/2023/1175)), leaves the choice of dealings to consensus, and repairs a party that proves its complaint. But it trusts the order that consensus delivers, and here the echoes remove that trust. The echo comes from [Bracha, 1984](https://doi.org/10.1145/800222.806743) and [Reiter, 1994](https://reitermk.github.io/papers/1994/CCS.pdf). [ROTE](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/matetic) tells copies of a process apart by keys that are lost on a restart, as lives do here. The slices are those of [Yurek et al., 2022](https://eprint.iacr.org/2021/159), and [Dumbo-MPC](https://eprint.iacr.org/2024/1705) also falls back on proved products. The complaint and the repair make the dealing a verifiable secret sharing, as in [Feldman, 1987](https://doi.org/10.1109/SFCS.1987.4) in its non-interactive form. For signers who are the validators of a chain, [the log is the chain itself](../chain/group-key-on-a-chain.md).
