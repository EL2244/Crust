# Robust threshold signing without a clock

We study what a threshold signer must forgo to terminate while up to $`f`$ parties deviate, when no party can distinguish a silent party from a slow one. We then propose a preprocessing pipeline that forgoes little. It builds on [the identification of cheaters](cheaters.md) and on [Gyre](../test-opened/gyre.md).

A signer is robust if nothing its $`f`$ corrupt parties do prevents it from terminating. After the message is known, robustness comes almost for free to designs on Shamir shares among $`3f + 1`$ parties. Each opened value is a point on a polynomial of degree $`f`$, so $`2f + 1`$ agreeing points determine it and a few wrong points can be corrected.

Before the message is known, robustness is harder. The products that preprocessing forms from shared values have degree $`2f`$. There is no redundancy in the $`2f + 1`$ shares of such a product: one silent party stalls the round, and one corrupt party spoils it.

A clock lets the coordinator exclude any party that misses a deadline. Without a clock this is impossible, because a silent party may be honest and merely slow. Later sections show that the usual approach, ROAST, does not extend to long preprocessing sessions, and give a pipeline that does.

## ROAST and sessions of several rounds

ROAST ([Ruffing, Ronge, Jin, Schneider-Bensch and Schröder, 2022](https://eprint.iacr.org/2022/550)) makes FROST robust without a clock. A *free* party is one that owes no answer. Whenever enough parties are free, ROAST opens a new session on them, and for a message at most $`N - T + 1`$ sessions open. The bound is a consequence of ROAST sessions having one round: a session that no party delays ends immediately.

In a session of several rounds, a different party can delay each round. An example has seven parties, two of them corrupt, and sessions of four rounds, each needing all five parties of a fixed list. Even the corrupt parties follow the protocol, and the network merely delays messages, two parties at a time. That leaves five free parties, and each time a pair is delayed a new session opens on them. The pairs the network delays are all 15 pairs among parties 1 to 6, in this order:

> 56 · 46, 45 · 36, 35, 34 · 26, 25, 24, 23 · 16, 15, 14, 13, 12

The session that opens while 5 and 6 are delayed is typical. Its first round waits for party 4, who belongs to both of the next pairs. When 4 finally answers, the second round waits for party 3, the third for 2 and the fourth for 1. The sessions after it do no better: the one that opens at 35 waits for 4, then for 2, then for 1. All 15 open and none finishes.

For any $`f`$, at $`N = 3f + 1`$ with $`R \le 2f + 1`$ rounds per session, this walk opens $`\binom{f + R}{R}`$ sessions before the first one ends, and a counting argument in [the proofs for short-lived keys](../../proofs/nilas.md#8-correctness-identifiable-abort-progress-and-what-lies-outside) rules out more. For 25 parties this is 125,970 at 12 rounds and, from 17 rounds on, one session for each set of 17: over a million. In ROAST the signers each owe a first message when signing starts, and the walk's first move is to delay $`f`$ of these. A coordinator that already has all of them (ROAST, section 4.5) and opens its first session on 17 parties saves [under a thousandth of the sessions](../../proofs/lower-bounds/robust.md#3-roasts-rule-on-long-sessions). The lesson is that a session must not fix its list of parties for all of its rounds.

## A pipeline of one-round tasks over shared blocks

The pipeline retains Gyre's structure but alters its preprocessing, letting each round choose which parties take part.

Preprocessing is grouped into *blocks*, each holding the random values and products that four signing attempts need. The parties deal one another ML-KEM-encrypted shares of random values. Every pair of parties derives keys for two tools borrowed from Gyre. A *mask* conceals a value that is opened later; a *pad* conceals one party's message so that nothing beyond the sum over a group is revealed. The *reserve* consists of blocks prepared in advance.

Three rules allow any round to proceed with whichever parties are free.

1. Every value is held by every party. A dealer sends a share of each value to all parties, and the coordinator keeps the encrypted shares of slow parties until they collect them. Hence any $`2f + 1`$ free parties can run the next round of any block.
2. The protocol keeps $`f + 1`$ blocks open. Since no party owes more than one answer, distinct stalled blocks wait on distinct parties. When $`2f + 1`$ parties are free, no more than $`f`$ parties owe answers, which caps the stalled blocks at $`f`$ and leaves one block that can always proceed. A round is never sent a second time.
3. Each party can be replayed separately. The keys that a party shares with each peer form the leaves of a hash tree, whose root the sender signed and the receiver checked when the two set up their channel.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/robust-no-clock-pipeline-dark.svg">
  <img src="../../figures/robust-no-clock-pipeline.svg" width="640" alt="Three open blocks at seven parties with two corrupt. Two slow parties each hold one block, and the five free parties answer the next round of the third. When a slow party answers, its block moves again.">
</picture>

Figure 1: The pipeline with 7 parties, 2 of them corrupt. Because each stalled block is waiting for a different party, one of the three blocks is always able to proceed.

## Checking blocks and identifying cheaters

A party serves a block only if it has $`2f + 1`$ or more distinct dealers and a signed header from each, and $`m`$ dealings give $`m - f`$ random values by a Vandermonde matrix. With fewer honest dealings than values, the cheaters know relations among masks, which give the key. Each dealing is tested as it arrives. The dealer signs a header with the block's name, the hash of every share it sends and a blinded weighted sum of its polynomials, sent at degree $`f`$, on weights hashed from these hashes. A party tests the hash of its share first and then its point of the sum. If the sum misses, the party proves the dealer false and answers nothing more in the block until it has recovered its point from the others. A coordinator and a dealer that escape this test learn values of a block that goes on to lock.

When a block ends, all of its products are tested by one random check.

If the check passes, every party *locks* the block, keeping its shares of the outputs and revealing no more of the block's keys. The only keys that may still be opened are those of a dealer proved to have dealt incorrectly.

A block whose check fails is *dead*. The *name* of a block is a hash of its coordinator, its number, its task, its dealers with their roots, and the running process of each party that it serves. A party takes a name, or a later list with the roots of further parties, only if the roots given as its own are those that it signed and the roots toward it are those that it checked, and a listed root never changes. On $`2f + 1`$ signed votes, each party opens its leaves for the block: those of its own dealings, and those that it shares with a peer only on that peer's signature on the same name. Without this signature, a coordinator could name the block differently to the two ends and have one of them open keys that still protect a living block at the other, which gives the key. The leaves that authenticate echoes are never opened. Unaided by any other party, the coordinator recomputes what every party should have sent. The coordinator uses this to identify a cheater when the cheater answers, though the identification is for the coordinator only. While the cheater stays silent the coordinator excludes it, unless the cheater fakes a restart before the opening falls due.

The *view* that a party has of a block is a hash covering the block's name and the dealers' headers, the party lists and the replies that it received in the block. A party takes one list, of $`2f + 1`$ or more parties, and one reply for each round, in order. Once the last round is over, each party echoes its view, once. A party signs its shares of the check's final values only on $`2f + 1`$ echoes of its own view, since final values shown under two sets of coins reveal secrets. It locks on $`2f + 1`$ signed shares that lie on one polynomial and pass the check. Having locked, a party never votes on the block or opens it, and having voted to open it, a party never locks. A block may be used only with $`2f + 1`$ echoes from locked parties, while a dead block may be opened only with $`2f + 1`$ votes from parties that have not locked. Such sets would have an honest party in common, which rules out a block being both used and opened.

From there, signing follows Gyre, with error correction, and uses the Gyre circuit or the cheaper [single-scalar test](../test-hidden/one-scalar-test.md). A party echoes only a message that it has approved, spends the attempt in the same act, and sends its first shares only on $`2f + 1`$ echoes of that attempt and message. An attempt that met two messages would give the key. If the adversary chooses block numbers and restarts, the masks in the circuit lose [an estimated 66 bits](../../security/margins.md) on ML-DSA-65's lattice problem. In this estimate, a single cap of $`2^{64}`$ is assumed on the blocks that the adversary opens and the ranges of numbers on which it requests channels, each counted once per coordinator and list of lives.

## Security

This section is a sketch. Safety puts no trust in the coordinator or in the network, and three facts underpin it.

- Every key shared by two honest parties, and every mask, is tied to one named block and stays secret unless that block is dead.
- Pads depend on the view, and on the round, the kind of sum and the place of the value, so that no pad serves twice on one view. A party gives one answer to each round, so if honest parties answer a round on different views, at most one view reveals any sum; the others reveal only noise.
- The effect of a false reply is limited to an offset, and that offset is fixed before the check's random coins are drawn. For that reason the check catches it, and the products in a used block are correct. The single-scalar test also rounds its masks, and this check does not reach those roundings. Half of the roundings are audited. A salt picks them and enters the view before anything audited is shown, and an audited rounding serves no attempt; without either rule the key is lost. A false rounding that the audit misses at worst spoils its attempt, and errors within the audit's bound go untraced.

The sketch takes key generation as ideal, and the hashes of the preprocessing as random oracles that receive only classical queries. A signature then implies that $`f + 1`$ honest parties approved. Progress is made only if all $`2f + 1`$ honest parties keep running and approve, and only if no process hits its limits on stored state. A message that fewer of them approve uses up its attempts. A process holds on to its records of every block number above a block that a silent party still has, so these limits constrain the number of blocks that one coordinator can run.

The argument is stated in terms of *lives*. A life is one run of a party from restart to restart, since a party that restarts is a new process. Weaker rules on lives and on identifying cheaters compromise the key after one honest restart. This can happen in three ways: the number of a dead block is dealt a second time, a new life votes a used block dead, or a false proof against an honest dealer opens its keys. Three rules shut these off. Keys and coins are fresh draws of a life, never taken from the disk alone, and a life takes one name for each block number of a coordinator and none for a number that it has dropped. A process signs, echoes and votes only under a name that lists its own life, and an echo counts only under a life that the name lists. A proof against a dealer counts only with the dealer's signature on the header or root that it shows false, the path of the shown leaf from its own place, and a test that the shown leaf fails; and each ML-KEM key pair of a life is signed by its party before a peer encapsulates to it, serves one peer and is used only on a ciphertext that this peer signed for both lives.

## Guarantees and cost

The pipeline produces one standard ML-DSA-65 signature for $`N = 3f + 1`$ parties, $`f`$ of whom are corrupted from the start, and it does so without any clock. Trust in the coordinator matters only for progress.

A false reply does not stop signing, but it does waste blocks. Until a failed check first identifies it, a cheater can lie in every open block, and all blocks it touched are lost. Cheaters are identified one by one, each identification leaving fewer blocks open, so the total loss is $`(f + 1) + f + \dots + 2 = f(f + 3)/2`$ blocks, 44 for $`f = 8`$, and it happens only once. The loss is at most $`f`$ if the coordinator runs a timer and honest messages meet its deadlines. Each faked restart, and each party that first arrives late, can leave $`f + 1`$ more open blocks that never finish.

In communication, the pipeline costs what Shamir preprocessing costs; with that preprocessing, [Gyre](../test-opened/gyre.md) sends 3.4 MB per signature at 17 of 25. A random value costs a party $`(2f - 1)/(m - f)`$ field elements to deal and $`(2f + 1)/m`$ to open, where $`m`$ is the number of parties that answer. At $`f = 8`$ the cost comes to 1.56 if all 25 answer and 2.67 if 17 do, and an aborting preprocessing mechanism among 17 needs $`(f - 1)/(f + 1) + 1 = 1.78`$ by comparison. These counts do not include the blocks lost to lies until the cheaters are out: for 25 parties that is at most 44 blocks, lost only once, or 8 on timely links, and faked restarts add more. [Yedoma with no clock](../test-hidden/exact-no-clock.md) and [Frazil with no state](../test-hidden/frazil-stateless.md) run on seeds and spend rounds and computation to save these bytes. The pipeline has no need for seeds.

## Lower bounds

The three limits below bind every design of this kind. Each has a model and a proof in [what robust signing forces](../../proofs/lower-bounds/robust.md).

### Restarts

At $`N = 3f + 1`$, take a prepared nonce that must serve whichever parties are silent. An honest holder of it may restart and forget what the nonce was used for while $`f`$ parties are silent. In that event the nonce must be discarded, or else a run before the restart and another after it could both use it. To prevent this, prepared nonces need a record of use that persists across a restart or a copy. For such a nonce to survive $`e`$ restarts with loss of memory, the group must have $`N \ge 3f + e + 1`$. Copies from disk can be tolerated only with help from outside the disks: agreement drawn from the memory of live processes (at $`N \ge 3f + 2e + 1`$), a counter, or a cell written once per attempt. This limit does not apply to a nonce derived from the message, which is not prepared.

### Lost blocks

A better choice of which parties answer each round improves on the $`f(f + 3)/2`$ above by at most $`2f/3`$ blocks on average, provided no round is sent twice. On timely links, up to $`f`$ are lost. A design that retransmits the rounds of one block loses at most $`f`$ if each loss identifies a cheater, while delays can force it to send each round $`f + 1`$ times.

### Packing

Packed secret sharing encodes $`\kappa`$ secrets in one shared polynomial. With $`f`$ parties silent, and possibly honest, the $`2f + 1`$ live parties must, unaided, keep the secrets from the corrupt parties among them. A product then has degree $`2(f + \kappa - 1)`$, too high for them to open unless $`\kappa = 1`$. This forbids packing products of fresh secrets in the absence of a clock.

## Evidence of silence

The packing limit hints at a trade-off. Reports that a peer missed a deadline, signed by $`f + 1`$ parties, include one from an honest party, and on timely links this means the peer is faulty. A batch without such peers has fewer corrupt parties to tolerate. It could share at a lower degree and pack once more.

The approach is insecure. Let the group tolerate $`f_s`$ silent parties, at most $`f_a`$ of them corrupt. If a batch omits $`x`$ reported parties, it hides its values from $`\max(f_s - x, f_a)`$ members. An attacker has $`f_s - f_a`$ honest parties reported by delaying their links. At that point $`f_a + 1`$ corrupt parties determine each value the batch leaves at degree $`f_a`$, including the nonce, and from one response they compute $`\mathbf{s}_1`$. The attack falls outside both thresholds and shows that, where links can be cut, $`f_a`$ is the threshold that matters. According to the [bound on packing](../../proofs/lower-bounds/robust.md#5-silence-limits-packing), each preprocessing mechanism of this class that packs five values while eight parties are silent does not hide them from some set of five members. A group that simply tolerates $`f_a`$ corrupt parties plus $`f_s - f_a`$ more parties that crash packs as many values and needs none of this.

Refusals bring a second problem. On timely links, $`f_s`$ corrupt parties need one report from an honest party, so a refusal by an honest party must be distinguished from silence. One option is to measure deadlines from the signed date of a request and to have a party refuse a request that arrives late. The party judges lateness by its local clock, which no signature vouches for. A coordinator can hold back a request until it is late, and a corrupt party can present it with an early date. Disbelieve the party's date, and an honest party is reported. Believe it, and corrupt parties can refuse with impunity. In this way an adversary that cuts network links can convert silence into an attack on the key.

Below $`N = 3f + 1`$ we know of four routes to guaranteed output, each supported by a sketched argument ([the lower bounds](../../proofs/lower-bounds/robust.md), section 6): a dishonest-majority signer with identifiable abort; an aborting signer run on each of the $`\binom{N}{f}`$ sets of $`N - f`$ parties; clocks for part of the secrecy; or broadcast. [Forced draws](../test-split/rime-forced.md) identify cheaters even if all but one party is corrupt, but a party can be identified for silence only through a public log with a clock.

## Limitations

- Any $`f + 1`$ stored shares or memories compromise the key. A copy of a running process counts as corrupt.
- With $`f`$ parties silent, one honest restart voids the reserve. The coordinator limits the number of new lives it accepts from each party, as corrupt parties can fake restarts. An honest party that restarts while it still owes the opening of a dead block is placed among the faulty ones.
- Apart from false dealings and false signed roots, the coordinator cannot convince anyone else of a cheater it has identified, and it loses that identification when it restarts. When no coordinator is trusted, $`f + 1`$ parties run a pipeline each, with $`f + 1`$ times the bytes, and agreement among them is unnecessary.
- Key generation can run as one extra block. A party joins it only on its caller's approval and with no share stored for that purpose. A mark on disk, written before a party echoes a new key, keeps one key for each purpose. A user of the key, or a party that is repaired, takes it only on the signatures of $`f + 1`$ parties, since fewer could vouch for a key of the cheaters. To let the single-scalar test apply, it must transfer the secret from the preprocessing modulus to $`q`$, and within that test a step tying the two moduli together is unresolved. During the transfer, parties deal random integers. A receiver adds them up for each value over precisely the group that the round's list specifies, and discards a reply from which a member's header is missing. Otherwise the coordinator can exclude the honest members at one coefficient, plant a guess there, and learn that coefficient of $`\mathbf{s}_1`$ when the test passes. A party that missed key generation is classed as faulty until a later block repairs it.
- A corrupt party may choose an ML-KEM key under which decryption fails more often, and one failure is all it takes to frame an honest dealer. Safety therefore rests, once for each ciphertext, on [ML-KEM's worst failure rate over seeds](../../proofs/stateless-keygen.md#4-theorems). FIPS 203 gives no figure for this rate, so its value is an assumption on ML-KEM.
- Adaptive corruption inside one committee is an open question. [The steps given for the stateless signers](../../proofs/adaptive-robust.md#2-why-nothing-is-lost) target a weaker notion, under which approvals accumulate over successive attempts, including those of parties corrupted afterwards. Applied to this case, they would demand hash-tree leaves that each name the pair and both lives, a PRF that is a programmable hash, and a lemma on the masks of the rounding message.

## Related work

ROAST runs sessions of one round under the rule of free parties, with several coordinators. [Momose, 2024](https://eprint.iacr.org/2024/1717) eliminates cheaters from asynchronous preprocessing, and its only tools are hashes and symmetric encryption. [Bandarupalli et al., 2024](https://eprint.iacr.org/2024/1666) guarantee output through elimination and through *kings*: the parties each coordinate a share of the products, in parallel with one another. Both the pipeline and the three-round threshold Raccoon of [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033) key their pads on the view. The original [threshold Raccoon](https://eprint.iacr.org/2024/184) of del Pino et al. keys them on a session identifier instead, and makes each party sign its view. [The lower bounds](../../proofs/lower-bounds/robust.md) credit further sources for marks on prepared nonces.

Related pages are [what robust signing forces](../../proofs/lower-bounds/robust.md), [robust packed signing](../test-hidden/robust-packed.md) and [Yedoma with no clock](../test-hidden/exact-no-clock.md).
