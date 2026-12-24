# Yedoma without a clock

*A form of [Yedoma](yedoma.md) that signs with no deadline on any round while $`f`$ of $`3f + 1`$ parties cheat. Yedoma is assumed throughout. For the wider problem, see [Robust signing with no clock](../across/robust-no-clock.md).*

Yedoma runs the rejection tests of the standard itself, in secret. As a result, the group outputs a standard ML-DSA-65 signature that unmodified FIPS 204 verifies, and nothing new is visible to the verifier. Yedoma evaluates the tests as a circuit on bits that the parties hold in shares. We refer to each AND of two shared bits as a *gate*, and traffic is measured in bits per gate. Each round of Yedoma waits for a fixed list of parties, and this requires a clock. If delays are unbounded, a slow party is indistinguishable from a silent one. A round waiting on it might never end. What follows handles signing in that setting. The group consists of $`N = 3f + 1`$ parties, $`f`$ of them statically corrupted. The coordinator, too, may be corrupt.

The approach makes every message an evaluation of a single polynomial that is independent of which other parties send. From the earliest evaluations to arrive, regardless of their senders, the coordinator forms its reply. The engine of [Pingo checked by all](pingo-all-check.md) is the simplest form of this. Yedoma needs four additions to run on it:

- messages carrying one gate per bit (more if more parties answer);
- dealers;
- a check lasting a single round when all parties answer;
- a means of identifying a cheater without opening a batch.

## One polynomial for all senders

An example with four parties, one of them corrupt, and a single gate shows the idea. A shared bit is the value at 0 of a degree-1 polynomial. Every party is assigned a fixed *place*, which is a nonzero field element. The party's *point* is the value of the polynomial at that place. For opening the gate, every party multiplies its two points together and subtracts its point of a mask. These results lie on a degree-2 polynomial, determined by any three of them. The reply is the value of that polynomial at 0, namely the gate's output under the mask.

If sent unchanged, these points would expose the entire degree-2 polynomial instead of just its value at 0. For this reason each party also adds its point of a fresh degree-2 *hiding polynomial* that is zero at 0. This leaves the reply unchanged while concealing the rest of the polynomial.

### Views

The *view* of a party is the list of replies it has taken from the coordinator up to now, one per round. No message is needed for the hiding polynomial. Each party expands its own point of it using a PRF keyed by [the engine's seeds](../across/seed-engine.md#view-dependent-pads-and-coins), which are set up beforehand. Because the PRF input includes a digest of the party's view, points sent on different views come from different hiding polynomials and do not combine.

That fixes what can be revealed. With $`c \le f`$ corrupt parties holding their own points, a value is revealed only after $`2f + 1 - c`$ honest parties have sent on the same view. Such a set of honest parties is termed a *quorum*. For four parties, a quorum is two of the three honest ones. For 25 parties of which eight are corrupt, it is nine of the 17 honest ones. Two quorums always have an honest party in common, and that party takes just one reply per round. Consequently, everything revealed lies on a single chain of views, and each nonce is used with exactly one challenge.

No separate approval step is required. A party sends the first round after the message only if it approves the message, which makes that round its approval as well. A signature therefore shows the approvals of a quorum, which holds only $`f + 1`$ honest parties when $`f`$ cheat.

### Cost per gate

When the senders form a fixed list, each sender can multiply its point by its Lagrange coefficient for that list. Added up, the weighted points give the value at 0, and a sender sends one bit per gate. When the list is not fixed, the coefficients are unknown at the time the point is sent. A sender then has no choice but to send every bit of its point, a field element of five or eight bits. The point then carries five or eight gates in one go, with the bit of each gate multiplied by a different element of a basis of the field, and the reply at 0 has the gates' outputs for its coordinates. The gates that one point carries form a *bundle*, and a gate costs one bit even so.

A shared bit is not confined to the value 0: it can be placed at other values. These places and 0 make up [the engine's slots](../across/seed-engine.md#packing-with-spare-parties), which should not be confused with the slots of Yedoma's test. In a message, each of $`\kappa`$ slots can carry a bundle. Such a message's polynomial has degree $`2f + \kappa - 1`$, and from $`2f + \kappa`$ points all $`\kappa`$ bundles can be opened. Setting $`\kappa = 1`$ gives the *plain* form.

The coordinator begins by asking for many slots. When a timer fires, it switches to single slots, asking for one for every point still missing. For four parties, the first request is for two slots, giving a polynomial of degree 3 that needs all four points. If one party stays silent, the coordinator, left with three points, requests the first slot in the plain form. The reply provides the two-slot polynomial's value at the first slot. Combined with the three points, it makes four values of a polynomial of degree 3. Four values fix such a polynomial, and the second slot can then be read from it. Every party that answered has sent two points for two bundles, and no gate costs more than one bit. The timer decides nothing except when to ask again, so its length affects no claim.

## Dealers, checks and accounts

### Dealers

Some numbers in Yedoma are needed both as bits and as residues. A *dealer* is a party that knows a summand of one of these numbers and enters the summand's bits together with its own proof. This is possible only for the party that knows the summand, so dealers must be named in advance: for them a fixed list is unavoidable. A dealer's task is accordingly confined to one round. When a list stalls, [ROAST](../../references.md#roast) replaces it with another. The bound it places on the number of replacements [holds for tasks of one round](../across/robust-no-clock.md#roast-and-sessions-of-several-rounds) and does not extend to long sessions. The same replacement applies when a list of dealers stalls.

### Checks

A check tests many gates in one pass. Take one slot, at 0. The gates' claims are combined, with random weights, into one sum of products, the *error*. If every claim holds, the error is zero; if not, it is almost never zero. Each party works out its point of the error from its own points, and the points so obtained lie on a polynomial of degree $`2f`$. A check is done in one of two forms.

- *Check by all,* used when every party answers, takes one round. When the error is zero, its polynomial has a root at 0, and division by the variable leaves a polynomial of degree $`2f - 1`$. A party divides its point by its place, then adds its point of a random polynomial of that degree. The values of all parties must now lie on a common polynomial of degree $`2f - 1`$, and the honest values, $`2f + 1`$ or more, fit this degree only if the error is zero. In a run of four parties, the four values must be collinear, and the three honest ones are collinear only if the error is zero.
- *Check by folds,* for when a party is silent or the first form fails. A *fold* is a one-round step that shortens the sum. Its random coin is derived from the view's digest. The parties keep folding until they are down to a few values of degree $`f`$. Next they *echo* the last digest: every party sends each of the others a MAC on it, then waits for $`2f`$ others to have echoed its own digest. At that point, and not before, each party reveals its points, and every party then decodes what has been revealed.

The echo must come after the last fold. If it did not, the coordinator could send two parties different replies in that fold, and they would reveal two different sums under the same mask.

### Accounts

An *account* is a sender's proof that the messages it sent were correct, and every sender owes one after a check by folds fails. In a check by all, false values or tags identify no one; their only effect is to force the folds. Accounts are adopted from [robust Yedoma](exact-robust.md), the synchronous form of Yedoma that identifies cheaters. A sender's point is itself a shared value, and accounts exploit this. Because all parties' points lie on one polynomial, the other parties collectively hold its value at the sender's place. For four parties on a line, the other three points determine party 1's point, while any one of them, taken singly, leaves it as hidden as the shared value.

In an account the sender, party 1 in the example, is the only prover. It folds the claims on its messages into one such shared value, which must vanish at party 1's place. The remaining parties reply with their points of this value, under a mask that vanishes at the same place. A sender is cleared when $`2f + 1`$ points, the sender's counted as zero, lie on a polynomial of degree $`f`$. A sender that lied almost never gets cleared. If it gives an account, it is identified as soon as all honest parties have answered. It is excluded for as long as it owes an account, and so no party has to tell a silent sender from a merely slow one. Since a false refusal is also a lie, the same checks audit attempts that were refused.

## Security

[Two lemmas](../../proofs/exact-no-clock.md#1-the-engine) cover the messages and the accounts. The rest of the argument is a sketch that follows Yedoma's, whose proof waits for all honest parties at three points:

- before the proof gives a failed batch away to the adversary;
- before a test reads the three polynomials that are used again;
- before the masked low part is opened.

Here each point is handled by one quorum. A second use would call on a second quorum, and the two quorums would share an honest party, which permits only one use. Honest parties outside the quorum send uniform values. The reduction does not program the signature's hash or the engine's hash, and does not read them. The bound is Yedoma's, except that batches and runs are charged their own engine term. It also picks up two terms: a PRF term for each seed that no cheater holds and, when the seeds are expanded by AES streams, an estimated term that counts each label that honest parties serve, so that failed batches and a corrupt coordinator raise it.

The liveness argument is a sketch. It follows [the rules of signer and coordinator](../../proofs/exact-no-clock.md#2-a-signer-on-this-engine) and assumes two conditions. First, the coordinator is honest, keeps its record and has authenticated links that preserve message order. Second, at most $`f`$ parties are faulty, a party that restarts counting among them until the coordinator accepts the restart, while the others keep their memory and approve each message that the coordinator brings, and all messages arrive in the end. Under these conditions every message is eventually signed. Neither a plain round nor a check by folds needs anyone beyond the $`2f + 1`$ honest parties, and those parties respond sooner or later. A check by folds passes whenever every point and dealt value underlying it is true. Consequently, a failed check by folds traces back to a false sender or dealer, and that party is either identified or remains excluded. Every such failure excludes one more cheater, so at most $`f`$ occur between two accepted restarts. Each costs one batch, the parts it carries and at most ten attempts, those of the open run and the refused ones awaiting an audit: the coordinator never begins a run that could leave more than ten of these pending. An excluded cheater that has not been identified stays out at least until some party restarts.

## Comparison

Among the signers of this note that need no clock, only this form and [its stateless form](exact-stateless.md) satisfy three conditions together. The argument does not program the hash, the signature's distribution depends only on the standards, and the same holds for the mechanism that computes it (a PRF, ML-KEM and one hash modelled as an oracle); as in Yedoma, the bounds on views hold for a typical matrix.

Compared with [robust Yedoma](exact-robust.md), which uses a clock and tolerates the same number of cheaters, this form drops the deadline. [A count of bytes and work](../../code/calc/variants/names_noclock_costs.py) finds that, when all parties answer throughout or $`f`$ are silent throughout, the bytes sent differ from [robust Yedoma's](../../code/calc/variants/names_costs.py) by a few percent at most, and exceed them in the largest groups. Computation is the main cost, in every signature, because accounts need the hiding polynomials of all messages to be expanded from the seeds. When all parties answer, the volume downloaded is considerably larger than the bytes sent, and the coordinator relays a large volume of data. Where no delay bound can be trusted and the proof must not program the hash, this form is appropriate. If a trusted clock is available, robust Yedoma costs less.

## Limitations

- The key is exposed by the stored seeds and shares of any $`f + 1`$ parties, or by a cloned signer process working with $`f`$ cheaters.
- Restarting invalidates prepared attempts. A party stores seeds and shares but keeps batches in memory only. A process that restarts draws a fresh random name, which each batch that it joins must list, and it neither reloads an attempt nor forms one again from the seeds. [Without these rules](../../proofs/exact-no-clock.md#3-what-dropped-rules-give-away-and-limits) two responses leave on one nonce and reveal $`\mathbf{s}_1`$ or parts of it. When one honest party restarts while $`f`$ parties are silent, every prepared attempt becomes void. [A lower bound](../../proofs/lower-bounds/robust.md#2-when-does-stock-need-a-mark) shows this loss to be unavoidable whenever attempts are usable no matter who is silent and a restarted process lacks any record of its earlier uses. Cheaters can stage fake restarts to the same effect. As a guard against this, the coordinator accepts later restarts from a party only after some signatures, and until then that party counts among the $`f`$.
- Cheaters who stay silent remain unidentified, and they pin the cost at that of the plain form.
- A message approved by only some of the honest parties consumes its attempt, or it stalls all later requests at a party still undecided.
- Every message that a slow party has yet to take is stored by the coordinator.
- An identification convinces the coordinator and no other party.
- [The number of seeds](../across/seed-engine.md#limits) caps the design at about 25 parties.
- Set-up and key generation are outside the form without a clock. The argument begins with one of two things. The first is Yedoma's own set-up and key generation, in which every holder has to take part. The second is keys that a trusted dealer issues.
- The argument handles static corruption and a classical adversary.

*Credit.* This form starts from Yedoma. Its plain form is the engine of [Pingo checked by all](pingo-all-check.md), and its accounts are those of [robust Yedoma](exact-robust.md). A stalled list of dealers is replaced by the method of [ROAST](../../references.md#roast).
