# A long-term key on every block

Threshold BLS gives every block a signature under one long-term key. The question is how a committee of validators can offer the same with ML-DSA by means of a threshold signer that runs in parallel with consensus and signs each header upon finality. Three designs follow, each with a counting argument that decides when it stops making progress (the chain continues to finalize blocks, but the signer is no longer able to sign them). The starting point is [a group key beside consensus](group-key-on-a-chain.md).

The hard part is not the signing step. An ML-DSA signing attempt consumes a fresh secret nonce, and here the parties must generate the nonces together by MPC, in advance. On the [lopsided key](../../terms.md#lopsided-key) that these designs use, an attempt passes the rejection test with probability 0.63, which puts the average at 1.6 attempts or a little more for a signature.<sup>[computed](../../code/calc/chain/early_sessions.py)</sup> With seven blocks arriving each second, the signer uses up at least eleven nonces in that time. The real problem is the upkeep of this pool of preprocessed nonces: who holds it, who may spend it, and what becomes of it when validators lag, fall silent, restart or cheat. The three designs, in brief:

- the *tied form* binds each pool of nonces to one fixed set of signers, and slow members break its liveness;
- the *robust form* lets any quorum spend a nonce, and cheaters who spoil batches take away its liveness, as do restarts;
- the form with *Gyre's preprocessing* has parties prove their products so that batches never fail, and cheaters who keep quiet stall it.

In each case the loss comes down to comparing how many parties hold a value with how many are needed to use it.

## Setting

Each epoch has a committee of $`N = 3f + 1 = 25`$ validators, of which up to $`f = 8`$ may be corrupt, and quorums have $`T = 2f + 1 = 17`$ members. Key shares pass to each new committee by resharing. Consensus proceeds view by view. In a view the leader proposes a block. Once $`T`$ notarize votes and then $`T`$ finalize votes are cast for it, the block is final. If instead $`T`$ validators vote to nullify the view, the view is skipped. Its block, if notarized, can still become final as the ancestor of a later final block.

All three designs sign the way [tracked Moulin](../test-hidden/moulin-tracked.md) does and evaluate ML-DSA's rejection test in MPC. Intermediate values are all Shamir-shared. Preprocessing is organized in batches. A batch sets up the 238 attempts of [one block of lines](../test-hidden/signs-on-lines.md#entries-from-lines-in-a-finite-grid) (one attempt being one nonce used with one challenge), and each of them consists of a secret nonce $`\mathbf{y}`$ that the parties generate together, and the masks for its test. Spending an attempt involves three successive openings, each of which reconstructs a value from shares:

1. the commitment $`\mathbf{w}`$;
2. one masked number, from which the parties compute the accept bit in secret;
3. the accept bit and, provided the attempt passed, the response $`\mathbf{z}`$, which together make up this third opening: in the tied form they open in one round, and in the other two the bit opens first and $`\mathbf{z}`$ after it.

No batch touches the key before its checks pass. If a check fails, the key is still untouched, and the parties can open all of the batch without giving up any secrecy. They recompute what each party contributed, and this pinpoints who deviated.

Two facts underlie the analysis.

One is that no nonce may be used with more than one challenge. Anyone who has both $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{z}' = \mathbf{y} + c'\mathbf{s}_1`$ can solve for $`\mathbf{s}_1`$, for the difference is short and holds over the integers. In short, [two such responses give the key](../../code/calc/security/attacks-signer-leaks.py).

The other is that a sharing of degree $`f`$ cannot be opened from fewer than $`f + 1`$ shares. The Shamir shares lie on polynomials of degree $`f = 8`$: any 8 shares say nothing about the value, and 9 are enough to recover it. This rules out spending a nonce while only 8 of its holders respond. If it could be spent, 8 cheaters taking their place would know what the nonce contributes to $`\mathbf{z}`$ and subtract it. With shares of degree 7, [one response gives the key](../../code/calc/security/attacks-chain-signer-supply.py),<sup>[Lean](../../lean/LowerBounds/Signer/Main.lean "holders, keyShort") for any set of parties that alone holds a nonce</sup> and with degree 8 none does.

## The tied form

In the tied form, a coordinator chooses a set of exactly 17 validators, prepares a pool of nonces together with that set, and spends the pool on final blocks. Any validator may act as coordinator. The preprocessing that comes with Tracked Moulin tolerates 16 corrupt members of a set but needs more bytes and more computation. Because no more than 8 are corrupt in this setting, the set works with Shamir shares of degree 8 instead. Since pools are kept [only in memory](../across/state.md), a restored disk holds no nonce, although a stolen disk still reveals a share of the key.

A pool is usable by the set that prepared it and by no other, and every step waits for all 17 members of that set. Consequently, two slow validators can stop all signing without deviating from the protocol. For example, the sets might be runs of 17 consecutive validators on a ring of 25, each excluding a run of 8. Any two members of a run of 8 lie at most 7 positions apart. It follows that two validators 8 or more positions apart are never excluded together, and every set contains at least one of them; [none of the 25 sets avoids both](../../code/calc/security/attacks-chain-signer-supply.py). Putting a timeout on every message does not solve this. A batch needs [20 rounds](../../specs/group-key.md#2-tied-pools) to prepare, and a member that replies just before each timeout expires delays all 20 of them without ever being blamed.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-ring-dark.svg">
  <img src="../../figures/chain-ring.svg" width="640" alt="Two rings of 25 validators. A set of 17 leaves out a run of 8. A slow pair 5 apart can be left out together, and a slow pair 9 apart cannot.">
</picture>

**Figure 1.** On a ring of 25, every set of 17 consecutive validators contains at least one of any two slow validators that are 8 or more positions apart.

An alternative is to drop the fixed ring. Each coordinator measures how much delay each member causes and chooses its next set from the quickest. Even so, eight colluding validators can halt signing for some time. They reply quickly until they make it into a set, after which they stall its pool one after another, and each stall forces a new batch.

There is no simple way to make a pool spendable by any 17 validators. Threshold BLS has two thresholds simultaneously. Because its key is shared at degree $`2f`$, its proofs for a dealt key and static corruption allow $`2f = 16`$ corrupt parties, and because any 17 partial signatures combine, the scheme can sign while $`f = 8`$ parties are silent. A preprocessed nonce [cannot have both](../walls/two-thresholds.md). If it is to stay spendable while 8 parties are silent, any 17 must be able to use it. Two sets of 17 among 25 may overlap in only $`17 + 17 - 25 = 9`$ parties. Should those 9 be corrupt, they spend the nonce once with each set, and the nonce ends up used with two challenges. [Nine cheaters recover the key this way, and eight do not](../../code/calc/security/attacks-chain-signer-supply.py).

## The robust form

With 8 corrupt parties rather than 16, the arithmetic is favourable. Two sets of 17 have 9 parties in common, at least one of whom is honest, and that party answers only once. The tied form tolerated no more than 8 corruptions anyway, and the robust form takes advantage of this.

All 25 validators deal random values beforehand, without any coordinator. Every choice on which the parties must agree is fixed by entries in blocks, namely which dealings count, whether a batch is kept, and which nonce is used at which height. Blocks of the Internet Computer carry its dealings similarly [[DFINITY, 2022](https://eprint.iacr.org/2022/087), sections 3.5 and 8.1]. Multiplying, opening and signing can then be done by any 17 parties, which means a slow member no longer holds up a pool. Because parties here sign what they send, the result of a recomputation is publicly verifiable, whereas in the tied form it convinces only the coordinator.

Cheaters can spoil $`f`$ rounds of batches. Batch preparation involves multiplying shared values. The product of two degree-8 values has degree 16 and requires 17 shares. No party can wait for more than 17 answers, and 17 shares leave no redundancy. If the batch gets a single check, on the first 17 answers, one false share among them is enough to spoil it. Opening and recomputing the batch then identifies the party that deviated, and that party is excluded thereafter. Until the next round of batches the remaining cheaters act honestly, and then one more of them deviates. In this way the cheaters spoil batches 8 times in a row, and every new committee, having no evidence at the start, goes through this again.<sup>[Lean](../../lean/LowerBounds/Signer/Statement/Spoiled.lean)</sup> [At <i>f</i> = 1, 4 and 8, with ideal checks and recomputation, cheaters spoil <i>f</i> rounds](../../code/calc/security/attacks-chain-signer-supply.py). Each epoch has to outlast these 8 rounds. Because an epoch begins without a pool, its first blocks wait, and its last blocks may be left unsigned.

### Forks

Through leaked vote keys (the keys validators use to sign their votes) or a fault, consensus may fail once and finalize two conflicting blocks at the same height. The chain that runs through the block that should not exist is referred to as a *false branch*. The damage from a fork should stop at two signed headers, one per block. How far it actually goes depends on what the signer takes from the chain, and three flaws can arise.

1. If final blocks assign nonces to messages, two branches pair one nonce with two challenges, and [this exposes the key](../../code/calc/security/attacks-chain-signer-supply.py) unless the echoes introduced below are in place.
2. If parties reshare the key to whichever committee a block names, a false branch delivers the key to cheaters: [it is enough for nine honest parties to read it](../../code/calc/security/attacks-chain-signer-supply.py), and no number is enough once committees are checked against the operators' lists described below.
3. If a new committee member takes the matrix $`\mathbf{A}`$ from the state it synchronizes, a false state leaves it with a different matrix. The member holds a share of the nonce $`\mathbf{y}`$. Computed with the false matrix, its share of $`\mathbf{w}`$ exposes that share under a second matrix. Taking the difference recovers $`\mathbf{y}`$, after which [a single response reveals the key](../../code/calc/security/attacks-chain-signer-supply.py).

The first flaw is countered by trusting the log [only for progress](../test-opened/gyre-async.md). The log may say when to move on, but not by itself what to sign. Each party *echoes* the hash of the block it read, once per height, and acts only when 17 echoes agree. Any two sets of 17 overlap in 9 parties, at least one of them honest, which means that within an epoch two branches cannot both collect their echoes. The mechanism adds one network delay. It also needs an echo record written to disk before each echo so that a node that restarts does not echo a conflicting block; [losing a single such record exposes the key](../../code/calc/security/attacks-chain-signer-supply.py).

A quorum of this size is needed. If $`g`$ parties suffice to open a value on one block and $`g'`$ on the conflicting block, the two sets share at least $`g + g' - N`$ parties, and for one of them to be honest this number must exceed $`f`$. Hence safety requires $`g + g' \gt N + f = 33`$. Without echoes, degree 8 lets 9 parties open a value, and $`9 + 9`$ falls short. Echoes require 17, and $`17 + 17`$ is enough.<sup>[Lean](../../lean/LowerBounds/Forks/Statement/Price.lean#L86 "LowerBounds.Forks.Price.Claim, LowerBounds.Forks.price")</sup>

Echoes protect nothing beyond what is derived from the echoed blocks. Signing a record of choices is no substitute for them, because a validator that restarts may sign two records, and [17 signatures can be gathered on each of two records](../../code/calc/security/attacks-chain-signer-supply.py). It follows that the blocks, and nothing else, must determine which nonces go with which heights. The second flaw is handled by approving committees independently of the chain, against a list that each validator's operator keeps. For the third, each old holder signs the public key and the commitments from which it reshares, and any 9 holders include an honest one. A [sketch](../../proofs/group-key.md#1-the-forms) argues that these fixes protect against forgery. They do not guarantee liveness. A fork can strand the new shares on a branch that is abandoned after the old shares were erased, and no rule moves them across.

### Restarts and clones

The main weakness of the robust form is that nonces are lost with the process that holds them. Consider a network that delays 8 honest validators from the start, so that the 8 cheaters and 9 honest validators prepare the pool without them. Next the cheaters go silent, and one of the 9 restarts, losing its shares and the messages it had sent that the network had not yet delivered. That leaves only 8 holders responding, one too few. A lost share cannot be recovered from disk, and any rule letting these 8 spend a nonce would let 8 cheaters in their place learn the key. No matter how fast the network becomes, the pool cannot be safely spent while the cheaters remain silent, so a new pool must be prepared.<sup>[Lean](../../lean/LowerBounds/Signer/Statement/Restart.lean)</sup> [After one restart with eight late and eight silent parties, no signature forms](../../code/calc/security/attacks-chain-signer-supply.py). Liveness in this case is open: after such a restart, cheaters can keep some heights from receiving new nonces until the entire pool is discarded.

Encrypted files would let the restarted party rejoin, once 17 shares of the key that protects them respond after a period of timely delivery; [in the schedule above the late parties hold none, and no signature forms](../../code/calc/security/attacks-chain-signer-supply.py). Shares that all parties keep under the pads of long-term keys would let it rejoin on any network. Yet a party that can rejoin from its disk can be cloned. One honest node is copied with its files, and the other 16 honest validators are split into two halves. The original signs block $`B`$ with the first 8 and the 8 cheaters; the clone signs a conflicting block $`B'`$ with the other 8 and the same cheaters. Each side counts 17 and sees a valid run, echoes included, and the result is one nonce used with two challenges: [with files this exposes the key, but with values held only in memory it does not](../../code/calc/security/attacks-chain-signer-supply.py). This applies to every design in which a party can rejoin and spend an older nonce while $`f`$ parties are silent at $`N = 3f + 1`$, provided that a restarted process reads only its files, fresh random bytes, clock, messages and blocks, and that the adversary can produce both schedules.<sup>[Lean](../../lean/LowerBounds/Forks/Statement/Clone.lean#L179 "LowerBounds.Forks.Clone.Rejoin, LowerBounds.Forks.rejoin")</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-counts-dark.svg">
  <img src="../../figures/chain-counts.svg" width="640" alt="Rows of 25 cells. After a restart 8 points are left where 9 are needed. With a clone, each branch of a fork counts 17 parties.">
</picture>

**Figure 2.** When values are held only in memory, one restart leaves 8 shares, one short of the 9 needed. When values are on file, a single clone lets each branch of a fork count 17 parties.

## The form with Gyre's preprocessing

The third design retains the circuit of the other two forms, together with their [nonce on lines](../test-hidden/signs-on-lines.md), and takes the arithmetic of its preprocessing from [Gyre](../test-opened/gyre-async.md), in which parties prove their products. With this change a false share is discarded without spoiling any batch.

This design also prevents a clone from obtaining the key. On starting, each process draws a fresh identifier. Each preprocessing session lists its members' identifiers, and nothing is written to disk. A copy launched from the same disk ends up with a different identifier and no share.

If committees are checked against the operators' lists, a false branch can move the key to listed committees only, but it can make parties run extra key generations. Both claims are [sketched](../../proofs/group-key.md#1-the-forms) (Theorem 3) for an adversary that reads no honest disk, under caps of $`2^{15}`$ key generations and $`2^{60}`$ attempts that no protocol step enforces, and both depend on an open premise about the preprocessing.

Restarts continue to halt signing, and the count is the same as before. Because a restarted process has a new identifier, it holds no share in any session that listed its old one. If 8 parties are silent, such a session is one share short and ends.

Liveness suffers further from quiet cheaters, which stay reachable and vote but send nothing in sessions. Since the fast path of every step waits for all 25 parties, each step falls back to its slower path with proofs. In the robust form, by contrast, correct answers from any 17 parties are enough to proceed.

## Latency after finality

In the tied form, a session that starts at finality adds its three openings to the delay. *Early sessions* carry out the first two openings, $`\mathbf{w}`$ and the masked number, on the proposal while it is not yet final, and withhold the last one, the accept bit with $`\mathbf{z}`$, until finality. Attempts fail the test with probability 0.37, and to make up for this three of them run in parallel on every block; 5% of blocks are missed even so.<sup>[computed](../../benchmarks/group-key-on-a-chain.md#signing-sessions-started-before-finality)</sup> Missed blocks go unsigned and are covered, through parent digests, by a later signature. The extra attempts take up bandwidth.

The proof is delicate here. Blocks that may never become final now have $`\mathbf{w}`$ opened on them, and a signature on one of them must count as a forgery. The simulator programs the hash at the points of accepted attempts, and a forgery at a programmed point is of no use. For an unreleased attempt, however, the accept bit was never revealed. With probability about a third it was a rejection, in which case the hash was not programmed. That is the probability with which the forgery is useful, and it is at least 0.351, since the test accepts with probability at most 0.649. In [the sketch](../../proofs/group-key.md#1-the-forms) the SelfTargetMSIS term therefore acquires a factor of 2.85.<sup>[computed](../../code/calc/chain/early_sessions.py)</sup>

The time from finality to the signature is the *lag*. In any setting where the signer leaves consensus unchanged (it reads from votes only who voted for what, so that a copy of its code runs on any such list, and it delays or rejects none), timeouts last three delays, and at least $`f \ge 2`$ validators may be corrupt, the lag cannot always be held below one network delay. Suppose a validator held the signature sooner. It could only have read messages sent before finality, so those messages already determine the signature. In a run where at most two honest validators vote to finalize, cheaters can produce the same messages, compute the signature themselves, and let the view be nullified, after which a later leader builds on the block's parent. At that point they hold a signature on a block that never becomes final.<sup>[Lean](../../lean/LowerBounds/Signer/Statement/Lag.lean)</sup>

Longer lags are possible. For an attempt with $`r`$ openings, where the first depends on the block and each requires a share that another honest party produces after the previous opening, cheaters with fast links can arrange that honest parties first see a block just before its finality, which stretches the lag to $`r`$ delays, less four hops on the fast links.<sup>[Lean](../../lean/LowerBounds/Signer/Statement/Lag.lean)</sup>

[Xiang et al. (2025)](https://arxiv.org/abs/2407.12172) work through two cases of the same tension (Theorem 1 and section 4). In the first, where the threshold that keeps the key secret is distinct from the one that releases a signature, some run ends after finality. In the second, where the threshold equals the quorum that finalizes, their shares piggyback on the last votes and, in runs where all parties are honest, arrive at finality. Our bound fills in the remaining case, in which a vote is valid without containing a share of the signer, as it must be for a signer running alongside an unchanged consensus protocol.

[Frazil on the votes](frazil-votes.md) sketches both cases for a long-term key, among up to 25 validators of whom fewer than a third are corrupt. In an honest run, the leader typically has the signature one delay after finality, or at finality if the finalize vote carries the release of $`\mathbf{z}`$.

## Comparison

| | Who may spend a nonce | Loses liveness to | The key is lost to |
|-|-|-|-|
| tied form | the one set of 17 that prepared it | slow members | [9 memories](../../code/calc/security/attacks-chain-signer-supply.py) or disks; no theorem covers a fork |
| robust form | any 17 | cheaters who spoil 8 rounds of batches; restarts | [9 memories](../../code/calc/security/attacks-chain-signer-supply.py) or disks; 8 cheaters with a cloned node, or with an echo record that is lost or restored during a fork |
| Gyre's preprocessing | any 17 listed in a session | cheaters who stay quiet in sessions; restarts | 9 memories, or 9 disks of one committee, present or past |

A disk counts because it holds the identity key under which its holder helps prepare batches. Setting identity keys aside, it takes 17 disks of stored signing-key shares to lose the key, or 9 before the first resharing (tied and robust forms) or once the shares of absent parties have been revealed.

The arguments for the three designs program the challenge hash and work under SelfTargetMSIS and MLWE at a key distribution particular to them, in a model with classical queries and static corruption. The commitments to shares call on MLWE and MSIS at yet other sizes, and identities take the form of ML-DSA-87 keys. This places both the distribution of signatures and the mechanism that computes it on rung 3 of [our classification](../ground/assumptions.md): MLWE at distributions or sizes other than ML-DSA-65's. The three arguments are [sketches](../../proofs/group-key.md#1-the-forms), and they take over the open steps and premises of [tracked Moulin](../../proofs/moulin-tracked.md), one of which is an assumed proof system. The argument for the tied form posits that all honest nodes hold one chain of final blocks, and the arguments for the tied and robust forms posit that no honest node is cloned, or loses or restores what it stored, other than the files used to rejoin.

When every party plays fair, all three designs keep up with the chain, but each rule added for fault tolerance creates a new reason for signing to wait. Most cheaper designs have no pool of nonces to maintain. Either they [sign few blocks](group-key-on-a-chain.md#three-families-of-signers), so that a handful of attempts prepared in advance is adequate, or they sign under short-lived keys that have no use for an MPC nonce. [Robust Frazil on a chain](frazil-on-a-chain.md) does maintain the pool, filling it from seeds. It is a paper design. Its safety argument is a sketch for the form with public replies on the seeds and is open for replies as shares, and its liveness argument is informal.

Putting dealings on record in blocks is borrowed from the Internet Computer [[DFINITY, 2022](https://eprint.iacr.org/2022/087)], and our bound on the lag complements the one in [Xiang et al. (2025)](https://arxiv.org/abs/2407.12172).

## Related pages

- [Proofs](../../proofs/group-key.md) for the forms and bounds
- [Tracked Moulin](../test-hidden/moulin-tracked.md)
- [Gyre on an untrusted log](../test-opened/gyre-async.md)
- [A late honest party looks like a cheater](../walls/handover.md)
