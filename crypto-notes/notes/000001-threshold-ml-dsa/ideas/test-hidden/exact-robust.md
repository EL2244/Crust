# Robust Yedoma

Robust Yedoma adds identifiable abort to [Yedoma](yedoma.md). Yedoma evaluates in MPC the rejection tests as the standard defines them, and any one cheater can force it to abort without being identified. The difficulty of [telling an honest abort from a cheater](../across/cheaters.md) is taken up elsewhere. Robust Yedoma carries on signing. It runs with $`N = 3f + 1 \le 25`$ parties, up to $`f`$ of which are corrupted statically. No signature is forged even when the coordinator is corrupt too, and signing continues whenever the coordinator is honest. Having a message shown to be false gets a party *identified*, while missing a deadline gets it counted *late*. Whenever a lie makes a check or a release fail, the coordinator either identifies a cheater or counts one late, and goes on to sign with the parties that are neither.

## Structure of Yedoma

A party holds a share of the key along with a set of seeds. Many parties hold any given seed, and the protocol expands all of its randomness from seeds.

Batch preparation happens before the message to be signed arrives. Each batch is a circuit with millions of gates whose output is material for later attempts, an attempt being one nonce used with one challenge. Once the message has arrived, any $`2f + 1`$ or more parties sign using this material.

Within a batch, certain parties take the role of dealers and input bits of values known to them. All inputs that pass the batch's check lead to an identical distribution of outcomes. Nothing that a party chooses privately makes a difference, then, and in particular no party has noise of its own within whose bounds a cheater could hide a deviation. The options left to a cheater are silence, which shows up as lateness, and sending a false message. Robust Yedoma identifies the sender of a false message, and the next section gives the observation that makes this possible.

## Each share is itself shared

A shared value is given by a polynomial of degree $`f`$, whose evaluation at 0 is the value and whose evaluation at $`i`$ is held by party $`i`$. That same polynomial also shares the share of party $`i`$. The evaluations held by the other parties determine it, and any $`f`$ of them hide it as well as they hide the shared value. For four parties and $`f = 1`$, to take an example, the polynomial is a line: the three evaluations held by the others fix it, and any one of the three leaves the share of party $`i`$ as hidden as the shared value. In other words, a party knows its share and the other parties hold a sharing of that share, and setting up this sharing involves no messages.

The messages a party sends are made of a few products of shares like these. One case is multiplying shared values $`x`$ and $`y`$ under a shared mask $`m`$: party 1 sends $`x(1)y(1) - m(1)`$, scaled by a public weight and hidden under a pad, which is a random value. If the pad, too, is a share of a shared value, the other parties hold sharings of all the ingredients of the message, and party 1 is able to prove to them that the message is correct.

## Pads derived from seeds

In Yedoma's [pseudorandom secret sharing](../across/seed-engine.md) the pads are made from pair keys, a pair key being known to two parties, and they cancel out in the sum the coordinator reads. No party outside the pair can compute such a pad or, in consequence, check a message that includes it. Given that little is sent after the message, Robust Yedoma takes all pads in that phase from the seeds instead. In batches the pads come from pair keys as before, since for larger groups seed-derived pads would mean more work.

For a given set of senders, a seed defines a random polynomial that vanishes at the evaluation points of the senders that do not hold it, and at no party outside this set. Any sender is thereby able to compute the sum of all these polynomials at its point. That sum is the party's *seed pad*, and the pads used after the message are seed pads. A seed pad is a share of a shared value, which is the property the proofs below call for, and any set of senders can use seed pads.

As with the pair-key pads, one input to a party's seed pad is a digest of its view (the replies it has received so far). Seed pads cannot be precomputed, and computing them is part of the work after the message.

The preprocessing packs several results into one shared polynomial, a packed value, that the coordinator reads at points known as slots (not the same as the slots of the test). The polynomials of the seeds vanish at these slots too, which keeps the seed pads out of the results.

The product of two shared values is of degree $`2f`$, and the degree goes up by one with each slot past the first. $`T`$ online parties hold shares that determine a polynomial of degree less than $`T`$, and that gives room for $`T - 2f`$ slots. In particular, a packed value does not open until $`2f + 1`$ parties have sent on one view. Among them $`f + 1`$ or more are honest, and an honest party sends only if it approves the message. That makes the first round after the message double as the approval.

## Proving a party's messages

After a check fails, each party, as the sole prover, proves its messages through the three steps below.

1. Folding. Each message carries a claim that the value obtained from the party's shares and its seed pad, less what the party sent, is zero. The party folds all of its claims into one shared value $`\Delta`$, a polynomial of degree $`f`$ that must vanish at the party's evaluation point.
2. Signing. The party signs, under an individual ML-DSA-87 key, a summary of its claims and folds. The coordinator builds the summary from the messages in its possession, and if the signature fails it marks the party as late.
3. Answering. If the signature is valid, each party computes its share of $`\Delta`$ with no inputs other than the summary, its seeds and its stored shares, and does so in constant time with respect to its secret streams. The party sends the share under a mask, a random polynomial derived from the seeds that vanishes at the prover's point and hides the rest.

Because $`\Delta`$ has degree $`f`$, the $`2f + 1`$ honest shares determine it even when $`f`$ false shares are present. A nonzero value of $`\Delta`$ at the prover's point shows that the prover lied. A share off the polynomial identifies the party that sent it. Without the signature, a forged summary gets no answer. [The stateless signer](../test-opened/stateless.md) applies such proofs to all its products; here they are reserved for failures.

## Public zero checks and audits

In the preprocessing based on pseudorandom secret sharing, a check ends with a result sent to each party separately. That would let a cheater make the check fail for one party and pass for the rest. Robust Yedoma swaps this for a public zero check. One sum collects all the values that must be zero, each scaled by a hidden random weight. A party commits to its term of the sum and opens it only when it has a hash of all the commitments. The check passes at a party if the opened terms, with its own in place, reproduce this hash and sum to zero.

With all parties and the coordinator reading the same result, no party can single out another with a failed check or fake a failure. A public zero check adds one round. A party sends about as much as with separately sent results up to ten parties, and less from 13 on.<sup>[estimated from counts](../../code/calc/variants/names_costs.py)</sup>

Refusing an attempt is another way for a party to lie, and one that no check catches, as a refused attempt ends before it reaches the check that would cover it. That is why each refused attempt is audited by a check that runs in parallel with later attempts and opens no hidden value. If all parties are online, the audit is a public zero check run concurrently with the next attempt. If a party is left out, folding lets one audit cover up to five attempts.

## Locating the fault in a failed batch

Batches never read the signing key, which is why a failed batch can be discarded and opened. Still, no party may open a batch that another party will use. To that end, each party closes a batch when its public zero check passes, by sending a secret string whose hash it distributed at the start. A party puts a batch to use only when all the parties that prepared it have closed it, and opens a batch only if it has not closed that batch itself.

When a batch is opened, the parties announce their terms of the failed sum in the clear. The terms are divided into 81 parts, and the search proceeds in a part with a nonzero sum. After four such divisions the search reaches one gate, and there all parties publish their shares of the gate's inputs. Shares that lie on one polynomial of degree $`f`$ are correct. A value whose shares do not is divided in the same way, until the search arrives at one value that comes from the seeds or from an earlier batch, and there each party proves its share in the way described above.

Two parties that disagree about a pad from their pair key both sign their claims. A dispute of this kind means one of the two is corrupt, and so the key is already in corrupt hands. Pair keys are also derived from the seeds, and that allows the other parties to open this pair key and see from it whose claim is false.

## Protocol

Robust Yedoma runs in four steps.

1. Batches. All parties that have not been identified and are not late prepare, over however many slots they fill, and end with a public zero check and the closing string.
2. Signing. Once the message is known, any $`2f + 1`$ or more of them sign as Yedoma's signers do, with seed pads and public zero checks.
3. Audits. Any refusal undergoes an audit.
4. Fault location. Proofs of messages follow a failed public zero check, and the search described above follows a failed batch.

## Security

Unforgeability holds against $`f`$ static corruptions and a corrupt coordinator, by an argument along the lines of Yedoma's. Opening a failed batch adds nothing, for Yedoma's proof already grants such a batch to the adversary. Everything that proofs of messages make visible is uniform, and no key that only honest parties hold is ever opened. In a run, values open along one chain of views: an opening happens only with more than half of the honest parties on one view or after a check has passed, and a check passes only with as many. The reduction does not program or read any hash, whether it is the signature's hash or the preprocessing's. [The bound](../../proofs/exact-robust.md#5-the-theorems) gains a term for forging the signatures on claims, whose number under a lying coordinator only a holder's rate of service limits, and up to about $`2^{23}`$ PRF terms for each key among 25 parties. The signer keeps no long-term count, so its caller bounds this rate and stores the totals of batches and attempts. The proof takes classical queries; [a further file](../../proofs/robust-seeds-adaptive.md) treats adaptive corruption, and quantum queries for the bound on forgery, with streams from Keccak.

Progress is shown for an honest coordinator that keeps one batch open and runs one attempt at a time, on links that are timely from the start. Under these conditions each attempt finishes as the standard's signer would finish it on the same nonce (apart from Yedoma's rare overflow of slots), unless a cheater is identified or counted late. Identifications and late counts together happen $`f`$ times at most. Each occurrence forfeits a batch, the polynomials awaiting reuse and up to eight attempts, which cheaters, having seen the challenges, can strike out. An identified cheater does not void attempts already prepared, provided all honest parties prepared them and none has been late since. Whether identification and progress hold under quantum queries is not known. Of the robust designs, [robust Frazil](frazil-robust.md) is the only one with both proved for quantum queries.

A cheater's signed summary and $`2f + 1`$ signed shares of $`\Delta`$ form a certificate. It convinces any judge, the coordinator among others, that takes the group's parameters, the names of its set-up and key and the holders' ML-DSA-87 keys from a record the judge holds, and not from the certificate. Anyone reading a certificate about a disputed pair key learns that key.

## Cost and comparison

Robust Yedoma outputs a stock (unmodified FIPS 204) ML-DSA-65 signature under one long-term key that has the standard's distribution, with all of $`\mathbf{t}`$ public. Its signatures are Yedoma's, which are close to the standard's when nobody cheats or stops. The signature distribution (on a typical matrix) and the mechanism that computes it (a PRF, ML-KEM, ML-DSA-87 and one hash as an oracle) are both grounded in the standards proper. No step of the reduction programs the hash.

When nobody cheats, Robust Yedoma and [its variant without a clock](exact-no-clock.md) send about as many bytes as Yedoma with all parties online, and they need no outside helper.<sup>estimated from counts: [with a clock](../../code/calc/variants/names_costs.py), [without](../../code/calc/variants/names_noclock_costs.py)</sup> [Gyre](../test-opened/gyre.md) is another robust design that does not program the hash. Its signature distribution, however, is grounded in the lattice problems of ML-DSA's proof, and its traffic is far heavier. If programming the hash is allowed, [robust Frazil](frazil-robust.md) sends fewer bytes.

The expense of Robust Yedoma is counted in rounds after the message. Parties that stay silent add to it: a batch has only as many slots as its preparers fill, so with silent parties new batches get fewer slots, and the cost climbs in steps.

## Limitations

- Any $`f + 1`$ parties can reconstruct the key, and one honest party that is cloned or reset gives it to the $`f`$ cheaters.
- Progress is possible only with a clock, an honest coordinator and approval from all honest signers. An honest party loses its batches when it restarts, and its restart can let a cheater that was counted late back in. Then $`f`$ silent parties idle all batches in reserve.
- Silence generates no certificate and is cheap for cheaters. A run with $`f`$ silent parties costs the same as one that excludes $`f`$ parties.
- Unless the cheater signed, the list of identified parties is stored only in one coordinator's memory. Identification does not refresh shares: an identified cheater is one of the $`f`$ for as long as the seeds are in use, and the other parties go on serving it under any other coordinator that admits it.
- A fault at an honest party registers as a lie. A dispute that opens a pair key leaves it open, and that honest party is then one of the $`f`$ until the key expires.
- The coordinator and the parties must all number the circuit's wires in the same way. A *case* is [the description of a dispute](../../specs/exact-robust.md) put to the parties for examination, and a party refuses one that gives a wire an origin which its own program does not give under that wire's number. It is the refusal that keeps signed cases from revealing a nonce, and the key along with it. Absent the refusal, as [a sketch](../../specs/exact-robust.md#10-notes-on-the-proof) argues, enough signed cases from the leader of a released attempt leak the key at $`f = 1`$. If an honest party numbers the wires differently, it refuses in error and is counted late, and a search can identify it.
- Setup and key generation require a dealer or all parties, and outside [a sketch](../../proofs/exact-robust.md#7-set-up-and-key-generation) they do not identify anyone. An imported key's previous owner still knows it, and one cheater can get all shares erased at any moment and hold up each new sharing. For this signer, [moving the key to a new committee](seed-key-moves.md) exists as a sketch.

## Credit

[The proof](../../proofs/exact-robust.md#10-credit) cites sources and related work for a share treated as a shared value, proofs of messages, pads derived from seeds, the closing of batches and the opening of a failed batch.

See also [Yedoma](yedoma.md), [the variant without a clock](exact-no-clock.md), [robust Frazil](frazil-robust.md), [ML-DSA-44 and ML-DSA-87](../across/other-sets.md).
