# Pingo checked by all

This page sketches a variant of [Pingo](pingo.md) in which seven or ten parties sign even if up to a third of them cheat, and which has no deadline, no dispute and no signed protocol message after key generation.

In Pingo the signers draw their own nonces and run one joint rejection test. Its inputs are checked on shares that an honest majority holds. [Robust Pingo](pingo-robust.md) is Pingo made tolerant of cheaters. It fixes a set of $`2f + 1`$ signers, and if a step fails it names or drops the party at fault and starts again. It can do this only by waiting for deadlines.

For a small group of $`N = 3f + 1`$ parties, the variant here waits for no deadlines. Of these parties, $`f`$ may be statically corrupted, and the coordinator may be corrupted in the same way. For progress there must be an honest coordinator on authenticated links, but delays need not be bounded. It starts from two observations:

- Drawing the nonces for an attempt needs only $`f + 1`$ parties, and a short list of sets of that size always includes one with no corrupt member.
- Everything else is checking. Any party can check, so the checks can go to the first $`2f + 1`$ parties that answer, whoever they are.

A party never needs to decide whether a nonce or a response was honest. The aim is that delays of any length cost bytes and time, but never safety or progress.

## Signing sets

In a small example, seven parties share a key that any three can use, and two of them are corrupt. The list has five sets of three: the four triples that can be formed from parties 1 to 4, and the set $`\{5, 6, 7\}`$. One of these sets avoids both corrupt parties, whichever two they are. If parties 1 to 4 include both, $`\{5, 6, 7\}`$ contains neither. In the other case, parties 1 to 4 include one of them or none, and one of the four triples leaves that one out. In both cases one set is *clean*, in the sense that it has no corrupt member. In the figure, parties 1 and 6 are the corrupt ones.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/pingo-all-check-sets-dark.svg">
  <img src="../../figures/pingo-all-check-sets.svg" width="640" alt="Seven parties in columns and five sets of three in rows. Parties 1 and 6 are corrupt. Four sets hold one of them, and the set of parties 2, 3 and 4 is clean. Its members draw nonces, and any five parties that answer first check the proofs and send approval checks.">
</picture>

Larger groups need only short lists: ten parties can make do with [ten sets of four](../../code/calc/variants/all_check_costs.py), and thirteen with nineteen sets of five. The description of the key names this variant and its list, so the key serves no other form, and key generation refuses a list unless each set of $`f`$ parties misses one of its sets. Only listed sets may sign, because the key check reads the shares of these sets alone. With one set always clean, signing can always continue. The difficulty is finding that set while never judging an individual party.

ML-DSA rejects most attempts, and a signature comes only after several of them. The coordinator's *request* asks one set to run a *block* of attempts for a message. The set asked is the *active set*. Its members draw the nonces, commit to them and return the responses. A block ends either in a signature or in failure, and corrupt members of the active set can make it fail whenever they choose.

In a run with no cheating, the sets take turns, and the set $`\{5, 6, 7\}`$ gets three turns out of seven. Under this rotation each party draws nonces for less than half of all signatures. Four rules let the coordinator steer work away from a set that keeps failing.

1. Failure count. Every set has a count, kept by the coordinator. Each failed block of the set increments it, and each block of the set that ends in a signature decrements it. When the count hits a cutoff that a clean set almost never attains, the coordinator bars the set for good. Blocks of a clean set fail with chance $`x`$ of around a third, so from zero the count of such a set reaches $`w`$ with chance at most $`(x/(1 - x))^w`$. A cutoff between 31 and 46 makes this $`2^{-40}`$ per block for seven or ten parties.<sup>[computed](../../code/calc/variants/all_check_costs.py)</sup> A clean set barred by mistake can halt the key.
2. Silence. If a member of a set is silent, the set does not lose its open request, but it gets no new one until a party restarts. Silence slows things down but blames no party.
3. Timer. If the block for a message is late, a timer sends a request to another set, and the message waits for whichever set has been late the fewest times. Taking any free set instead would let cheaters who answer correctly just after each timer expires slow every message and never be excluded. The timer is not a deadline. Nobody is dropped by it, and its length has no bearing on safety or progress.
4. Window. Before work on a message starts, all much older messages must be signed. If this rule were dropped, cheaters could make every block of one message fail yet sign all other messages. Their counts would then never rise, and no set would be excluded.

## Sharing, checking and conditional release

Each pair of parties holds a *pairwise key* in common. By a party's *view* we mean everything it has received in the session up to now. The values defined below are computed from the view, to keep parties who received different messages from combining their answers.

### Checking on shares

A key for $`f + 1`$ of $`3f + 1`$ parties comes in pieces, one for each set of $`f`$ parties, and each piece is held by all parties outside its set. In this way every seed is held by $`2f + 1`$ parties. For any shared value, the parties' points lie on a single polynomial of degree $`f`$, with one point for each party. To prove a value, its owner reveals that polynomial, as robust Pingo does, and each party checks the polynomial against the point it holds. The revealed polynomial is blinded as in robust Pingo and must vanish at zero, so the owner sends exactly $`f`$ coefficients and a party refuses any other count. With $`f + 1`$ coefficients a false polynomial would fit the $`f + 1`$ honest points that a release needs. Under this test a false polynomial passes through $`f`$ honest points at most. At least $`f + 1`$ of the $`2f + 1`$ honest parties will therefore complain, and that number of complaints identifies the prover. An honest prover never collects more than $`f`$ complaints.

### Release of responses

For every active signer, a party holds an *approval check*, which is the pairwise key between the two applied to the party's view, under a label that names the stage (below) and the two ends in order. The party and the signer can each compute it. The key is the same at both ends, so without the ends the check that one signer sends toward another would also count as a check toward itself, and fewer honest approvals would do. Without stage and view, the checks that approve a message would open the response before any proof is tested. A party withholds its approval checks unless it approves.

The signer encrypts its response in such a way that any $`2f`$ correct approval checks can decrypt it. To do this, it interpolates a polynomial through $`2f`$ of its approval checks, publishes the offset of every remaining check from that polynomial, and encrypts under the polynomial's value at zero. Once the offsets are known, the polynomial can be recovered from any $`2f`$ checks.

Nothing more is needed. With seven parties, a signer holds six approval checks, and any four of them open the response. Corrupt parties account for two of those four at most, and the remaining two or more are approvals from honest parties. Adding the honest signer brings the count to three honest parties, equal to $`f + 1`$.

Approval is sought at two stages. A commitment's opening is encrypted by the same method, and only parties that approve the message release it. For the response, the only parties that release it are those whose tests of the proofs passed.

### Coins

Pingo's circuit, evaluated on shared bits, outputs the *coins*. The parties generate them while no message is known yet, in a *pool* that many attempts draw on. At every AND gate, each party sends its point of the product with a mask added, and the output follows from any $`2f + 1`$ points.

This mask is a sharing of zero. Its pieces are not single bits but elements of the field that the points lie in: with one-bit pieces, the points would betray hidden bits of the circuit. Each party derives the mask from the seeds under a label computed from its view. As a result, decoding a value calls for a view that collects points from more than half of the honest parties. No party sends any round more than once, which rules out two different views both decoding a value.

The circuit ends in a check value, which is zero if all outputs were correct. The parties begin by echoing their views to each other, tagged under the pairwise keys. A party releases its last point only once it has echoes of its own view from $`2f`$ other parties or has decoded the verdict, as an unmasked point on another view exposes a hidden value of a pool that passes. Then the parties send the last points unmasked, with tags derived from the pairwise keys, so that each party decodes the verdict itself. It keeps its own point and one point with a valid tag on its own view for each other party, and it waits until $`2f + 1`$ of them lie on one polynomial of degree at most $`f`$. With fewer points, or with no test of the degree, false coins pass. A party takes no step that reads the pool before its own verdict is good. If the verdict is bad, nobody can ever use the pool, and only then does a party open its keys of the pool, which are hashed from the seeds for this pool alone. No request opens a pool, since the coins of a pool that passes hide the released scores. A key is fixed by $`f + 1`$ equal values, and a replay then shows who cheated.

## Protocol

1. *Pool.* The coins are generated by all parties. Within each set, the members bind their directions and produce a joint random string by committing to fresh strings and then opening them. Each member tests its own entry in the list and each opened string against its commitment. Pingo's toss from the seeds must not serve here: beside $`f`$ corrupt points each honest party would open it alone, on a list of its own, and the coordinator would pick among these tosses.
2. *Commit.* While the message is still unknown, the members of the active set commit.
3. *Reveal.* Every party that approves the message, for this description and this key as in Pingo, sends its approval checks, and each member that approves binds the block to this content, once, and sends the opening of its commitment in encrypted form. Pingo's scoring step comes next. There a member takes all openings from the request, its own too, so that it cannot score before the approvals are in.
4. *Prove.* The owner of each shared value reveals the polynomial for that value.
5. *Answer.* Each party tests that the request holds one score and one proof for each member, since a missing proof lets a false score through. It makes Pingo's tests on them, tests its points and sends either approval checks or complaints. A member whose own tests pass adds its response, once, encrypted and under Pingo's pairwise masks among the members, so that a release shows only the sum of the responses.

## Security

The argument is a sketch, along the lines of Pingo's. Some member of the active set is honest. That member's commitment opens only after $`f + 1`$ honest parties have approved the same content, namely the message and the block's commitments. The member's response similarly waits for $`f + 1`$ honest checks on the same view. Those checks fix each owner's polynomial, which makes every score correct. Honest parties on other views send nothing but a verdict, which the reduction can compute, and approval checks that open nothing. Past this point the argument would coincide with the one for Pingo, on Pingo's parameter sets for 3-of-7 and 4-of-10 keys and for classical queries. Sets exist for thirteen parties as well, but for lack of such a parameter set the argument does not extend to them, and the protocol refuses any such key.

Progress is a sketch as well. Whenever a process starts, it picks a fresh random identifier, its *incarnation*, and every pool lists the incarnations of its parties. A process starts a pool only if the pool lists its own incarnation and carries a serial number above the last one that it took from this coordinator. Safety needs this rule too: a second start of one pool would put one mask on two directions. The number of discarded pools is at most $`f`$ plus the number of changes among the listed incarnations, and one honest restart can produce three changes. The coordinator limits the number of changes for each party, and a party that has reached its limit is counted as one of the $`f`$ faults. Every message should then be signed eventually if the coordinator is honest and its links are authenticated, every party that is not faulty approves the message, and no clean set is wrongly excluded. Delays need not be bounded.

## Cost and comparison

Unlike robust Pingo, this variant has no need of a clock, and cheaters inflate its traffic instead of causing disputes. All $`3f + 1`$ parties check here, against $`2f + 1`$ there, so its traffic grows faster with the group. The variant suits groups of up to about ten parties, where the list of sets is short and no deadline can be relied on.

Alternatively, each signer could test the piece of the key it holds, with the same sets, encryption and failure count, as [Rime in turns](../test-split/rime-in-turns.md) does. Putting local tests on these sets is a sketch. Local tests need no pool of coins and no proofs to check, but their attempts grow faster with the number of workers, so they suit the smallest groups.

[Robust Frazil](frazil-robust.md) also tolerates cheaters, but needs timely links. [Seeded Graupel](graupel-seeded.md) serves the same setting. It rests on FHE, an assumption on rung 4b with no known reduction to the standard problems.

## Limitations

- The key is determined by the stored state of $`f + 1`$ parties. The same goes for [robust Pingo](pingo-robust.md#limits), given the stores of $`f + 1`$ signers of one set plus one recorded dispute on responses. When only stores are available, a ramp-shared key for $`2f + 1`$ active signers [gives way only near 2<i>f</i>](pingo.md#limits), which a sketch argues.
- Even with no pool open, a process that resumes from a snapshot with its old incarnation is a copy, and it proves or answers twice. Joined by $`f`$ corrupt parties, such a copy exposes the coins of all later pools and, in the end, the key.
- Every point or tag comparison must be constant-time, because there is no limit on how many requests a party tests.
- The failure count points to a set rather than to a party. A false proof or a false coin tells the coordinator, and only the coordinator, who sent it.
- When an honest party refuses a message, the blocks for that message never complete, the window holds back every later message, and the key stops. That party is counted as one of the $`f`$ faults.
- A restart takes a party out of its pools, and the party is counted as a fault until a pool lists its new incarnation. A party that restarts often, or runs two processes, hits its limit and is a fault from then on.
- Delays consume bytes and time, and one message may end up with several signatures.
- Key generation requires all parties to take part and does not identify cheaters, and [the key stays with its committee](pingo-key-moves.md).

## Related work

The coins come from the same mechanism as in [robust signing on subset seeds](robust-packed.md) and in the stateless signer, both of which run the full rejection test on it. Families of sets of this kind can be found in [Micali and Sidney](../../references.md#ms95) and in [Desmedt and Kurosawa, 2000](https://doi.org/10.1007/3-540-45539-6_39), and the latter also skip a failing set without blaming any of its members. Encrypting under approval checks amounts to [broadcast secret sharing](../../references.md#dly21) on pairwise keys.

[Committee signers](../test-split/committee-signers.md) replicate every signer and, with few corrupt parties, are robust without keeping state. [Nilas beside consensus](../chain/side-signer.md) likewise moves on from a failing set, in its case with short-lived keys.
