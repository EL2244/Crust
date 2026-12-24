# Stateless Frazil: nonce noise generated in shares

This page adapts [Frazil](frazil.md) to [signers that keep no state](../test-opened/stateless.md). Every part of the nonce, noise and all, is generated in secret-shared form from values determined by the message, which puts Frazil's shallow circuits within reach of a stateless signer. The nonce and its single-scalar test come from Frazil, and the MPC protocol and its slower variant come from Yedoma. Values are labelled by message and attempt according to [the rules for stateless signers](../test-opened/stateless.md#three-rules).

The keys are all that a stateless signer stores, and two requirements follow from that. A message must yield the same signature whichever parties take part. A dishonest coordinator that replays a request must come away from the replies knowing nothing it did not know before.

[Yedoma with no state](exact-stateless.md) fulfils both by computing the standard's exact rounding and exact tests in shares. These computations are deep circuits, made of long chains of multiplications. Each multiplication costs a round of communication, which drags a signature out over many rounds.

Frazil's circuits are shallow: its tables and kits [fit in nine rounds](../../code/calc/variants/shallow_circuits.py). In its nonce, each coefficient is an entry from a small table, times a large fixed step, plus noise, and the rejection test looks only at the table entry. The noise is the sticking point. In Frazil, a small group of parties adds private noise to each nonce. The signature depends on who those parties are, and when a request is replayed, a cheater can swap in different noise.

The design here extends shared generation to the noise and computes it from values that the message determines. Nothing is left for any party to choose, and the signature becomes a deterministic function of the message. The nonce comes out in full from one shallow circuit, and a single check verifies every multiplication that circuit performs.

The model has $`N = 3f + 1`$ parties, of which $`f`$ are corrupt. Corruption may extend to the coordinator, and honest parties may be cloned or reset. A signature cannot be issued without $`f + 1`$ honest approvals. The verifier is an off-the-shelf ML-DSA-65 verifier (FIPS 204, unmodified) under one long-term key, and one signature is produced for each message. Corruption is static. A party's state is its store, so [a guess of the corrupt set](../../proofs/adaptive-tools.md#3-guessing-the-set) should carry the argument to adaptive corruption, at a factor of $`\binom{N}{f}`$ in the bound.

## The nonce distribution

With the noise removed, each coefficient of the nonce would be a multiple of the step. Its density would be a comb, with point masses at the multiples and zero density between them.

How likely the rejection test is to accept a sample depends on the key, and [the tilt of the test acts as a shift](signs-on-lines.md#rejection-with-a-non-gaussian-nonce). The density of the nonce factors as a Gaussian times a periodic factor, the comb. Conditioned on acceptance, the Gaussian is centred and the key shifts only the periodic factor. Since a shifted comb is easy to detect, the noise must fill the gaps between the point masses. Its construction works at two scales.

### Fine noise from seeds

The parties share randomness through seeds, in the style of pseudorandom secret sharing. Each set of $`f`$ parties is missing exactly one seed, and every party outside the set holds it. From each seed comes a small random number that is added to the nonce. The corrupt parties know all of these numbers save one, and that unknown number does the hiding.

The catch is that the numbers all add up, and the nonce must not exceed the verifier's bounds. Among 25 parties there are $`\binom{25}{8}`$ seeds, about a million, and their sum has a thousand times the width of the one hidden term. That limits the seeds to hiding a fine grid, spaced a few units apart.

### Coarse noise from shared bits

Shared random bits span the range between this fine grid and the step. Multiplying a shared bit by half the step puts a point mass at each half step; a bit multiplied by a quarter of the step halves the spacing once more. Each such power-of-two weight is referred to as a level, and the number of levels is the base-2 logarithm of the ratio of the step to the fine grid.

One bit per level yields a uniform number below the step, so that the comb becomes a staircase. The staircase keeps its edges, which further bits on each level smooth out. The coarsest level takes the most bits, and finer levels take fewer. Seen in the Fourier domain, a bit of weight half a step hides the odd multiples of the coarse grid's frequency, a bit of weight a quarter step hides the next ones, and so on.

### Converting bits to numbers

Shared bits are free, whereas an AND of two of them requires one bit of communication. Converting a shared bit into a shared number is the expensive operation. For that reason the bits are summed in binary by adder circuits, and only the digits of their sum are converted, namely one per level plus a few above the levels for the carry.

The digits on the levels need not come from an adder. On a level with three bits, the low digit of their sum is uniform regardless of the first two bits. Because of this, the digit is sampled directly in place of the third bit and, once drawn, determines that bit. For instance, if the first two bits sum to 1 and the digit is 0, the third bit is 1, the sum is 2 and the carry is 1. Every level works the same way. Hence the digits are drawn at the outset, as numbers, and the adders compute nothing but the carries consistent with them.

### Conversion modulo $`q`$

The table entry and the sum of the bits now form a single value, in units of the fine grid, modulo a power of two. Since ML-DSA works modulo $`q`$, one masked opening converts the value to that modulus. The mask is the sum of one piece per seed. Each holder of a seed scales that seed's piece to modulus $`q`$ locally and adds, before rounding, a few uniform terms drawn from the same seed. These terms make up the fine noise from seeds.

## Signing

Every value that determines the signature is derived from a label made of the message and the attempt number (an attempt being one nonce used with one challenge). The label reads neither the session, nor the variant of the MPC protocol, nor the slot, since a second run would otherwise give a second signature. That includes the bits of the tables and the noise, the masks of the conversion modulo $`q`$ and the inputs to the test. By contrast, the masks on the circuit's AND gates depend on the replies that the coordinator has returned up to that point.

Because the commitment opens after the message, Frazil's late coin is unnecessary. The commitment does have to be correct, however, since a false one in a replay would give one nonce a second challenge, and two signatures on the same nonce expose the key.

A session covers a few attempts and runs in four steps:

1. A shallow circuit evaluates the tables, the adders and the kits for the test under masks, and one more round forms the product of the table entries with the key. A single check afterwards confirms that every product is correct.
2. The masked values of the conversion modulo $`q`$ are opened along with the commitment and the masked values that prepare the test. A second check verifies them, and each party computes the challenge.
3. The test's single scalar, which depends on the challenge, is opened under its mask.
4. The verdict is opened.

No step opens anything before the previous step is known to be correct. A party accepts the scalar or the verdict only if tags from $`2f`$ distinct others hold on the points that it forms for them from a polynomial of degree $`f`$. A verdict opened on a false scalar shows further bits of the kit, and a false verdict gives a second signature. When parties are silent, the second check runs in the same way, on a weighted sum of the opened values with weights that hash them. The first check never does, since sums of hidden points would then leave with no hiding term. Since multiplications appear in step 1 and nowhere else, every step after the first check is linear.

A last step, the release, opens the response of the first passing attempt. Now and then that response does not conform to the standard's format, e.g. when it needs more than the 55 hints ML-DSA-65 permits; in that case the response of the next passing attempt is released instead.

A party takes the steps of a session only for messages that it has approved, which gives the $`f + 1`$ honest approvals of the model, and only if it knows each attempt that lies eight or more below an attempt of the session on the same message as rejected or missed. It sends its share of a response, or its point in a test of a response, only under an approval that covers the release, from whose message it forms $`\mu`$ itself, and only if it knows that this attempt has passed and that each earlier one was rejected or missed the format. The test falls under this rule because enough weighted sums give the response. It knows a step or such a fact from its memory, from [its own cookie](../test-opened/stateless.md#three-rules) or from the tags of $`f + 1`$ others. Each of these is bound to a digest of the opened values, and the party reads the challenge and the public parts of the nonce under this digest. Memory is kept apart for each key and version. Without the digest or the separation, a coordinator obtains responses of one nonce on two challenges, which give the key. A response counts as a miss only after a test on shares has shown it to be the true one, since a false miss would release a second signature.

## MPC protocol

We evaluate the circuit with the MPC protocol of Yedoma, dropping its dealers, so that no party deals values during a session. In that protocol, each party sends [a point of one polynomial](exact-no-clock.md#one-polynomial-for-all-senders) concealed by random terms, and these terms cancel at the place where the reply is read. A check folds all the products into one shared value, and if every product was correct, that value is zero.

The fast variant is the result of two changes that lower the work.

The first change cuts the cost of the hiding terms. Yedoma derives them from seeds, so that a party can later be held responsible for what it sent. The fast variant gets them instead from pseudorandom zero-sharing keys, each known to a set of $`f + 2`$ parties. Such a set is an anchor of $`f + 1`$ parties and one more, and each set of $`2f + 1`$ parties must contain an anchor, or some set of cheaters knows all hiding terms and reads hidden bits of the nonce. These terms are labelled not with the message alone but with the replies returned up to their round, the ring and the number of slots on which the round is asked. Otherwise the same hiding terms turn up twice when a request is replayed with other replies or on other slots, and that lays bare hidden values and then the key. With no party accountable for what these terms hide, a wrong value among them is detected but not traced back to its sender. A party refuses to give or test an account of such a value, since the account would identify honest parties and show hidden bits.

The second change shortens the end of a check. If every party answers correctly, a check is over after one round, in Yedoma as in the fast variant. A party passes this round only if tags from all $`N - 1`$ others hold on the values that it forms for them, since a false view can pass on fewer. When parties are silent, or once values have proved inconsistent, the check of step 1 is folded down to one shared value, and Yedoma spends two rounds informing each party whether that value is zero. The fast variant needs one round, using a blinded zero test in which each party learns one masked sum, a sum that cancels when the value is zero and only then. The others send this party their points of the value times a hidden factor, under hiding terms and under pads that they share with it. The sum runs over $`2f + 1`$ distinct parties, this one among them, and the party never sends its own term. Factor, terms and pads are drawn for this party and for the replies of this check. Otherwise a false view passes the check in a second run, and the unmasked openings that follow give the key.

Should such a check fail, the coordinator runs the message again in the slower variant, whose hiding terms and two-round zero test are those of Yedoma. In the slower variant each failed check singles out a cheater, and that cheater is excluded.

## Security

We give the adversary all seeds except one. If the coordinator returns false replies, the adversary observes fresh uniform values until the following check. Correct replies show it one honest run of each attempt. The simulator's task is to produce such a run without the key.

An unreleased attempt has its commitment made uniform by the noise. When an attempt is released, the simulator begins by sampling the response, then solves for the commitment and programs the hash at one input only, $`(\mu, \mathbf{w}_1)`$. There is one subtlety. Since the noise is bounded, shifting a sample by the key could put it somewhere that an unshifted sample never reaches. The simulator covers this by weighting the far tails slightly more heavily.

The simulation is statistical throughout. Security reduces to the standard itself, with the hash programmed, because a signature at any other input is a [key-only forgery](../../proofs/key-only.md#1-games).

For uniqueness, one more step is necessary. At an input where the hash was programmed, a second signature shares the challenge but has a different response. From the two one obtains a short vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$, which solves the MSIS instance of the standard. This makes uniqueness depend on the hardness of ML-DSA-65's lattice problems. The step holds for one key and a uniform matrix, against static, classical adversaries. Since a released response can fail the format, the parameters must hold this vector inside the standard's bound in that case too, by means of narrow tables, a fine grid and a public test that rejects any challenge with a long $`c\mathbf{t}_0`$.

The argument above is sketched. Its assumptions are keys from a trusted dealer, classical oracles, and that [Frazil's public test on challenges](../../proofs/frazil.md#1-setting-constants-and-key) admits a share of 0.69 of them, which is [measured](../../code/calc/variants/moulin_tables_constants.py) and not proved. Progress needs $`2f + 1`$ lasting honest approvals under the name and version served by the coordinator, honest parties running this version and an honest member as coordinator; it does not need a clock.

## Cost and comparison

This design improves on stateless Yedoma in depth. Its rounds number in the tens, while exact rounding and exact tests need many more. Like Frazil, it should scale to 25 parties, but robust signing with local nonces [tops out at thirteen](stateless-local.md#costs-and-limits). [Outside helpers](../test-opened/stateless-helpers.md) and [encryption](graupel-seeded.md) offer other ways to sign statelessly, under different trust or a different assumption.

Yedoma holds on to three things this design lets go: a hash left unprogrammed, the distribution the standard specifies, and uniqueness that comes straight from the standard. In small groups [local nonces](stateless-local.md) need no secure computation of the nonce, and should send less than either.

## Randomness for consensus

When the message is the number of a Simplex view, as the tour defines views, the hash of the signature acts as a seed for that view. The seed is beyond anyone's power to bias, and anybody can check it using one key and an unaltered verifier. This guarantee covers one name of the key and one version, with a context string set aside for these views and a strict decoder. The bound is for one view and, [as for stateless Yedoma](../../proofs/exact-stateless.md#4-the-theorems), counts once for each open view.

The release is the one step not precomputed, and a party votes by casting its share of it. Votes stay short when packed on slots. The catch is that $`f`$ cheaters, together with the first honest party to approve releasing the seed, can open it. Unpacked votes can be hidden under a sharing of zero of degree $`2f`$, drawn for this message and attempt, so that it takes $`2f + 1`$ of them to open the response. With each such vote goes a tag addressed to each other party. A party sends a point of degree $`f`$ of the response, or of a test of it, only when it has approved and holds such tags from $`2f`$ others. Any set of $`2f + 1`$ parties contains $`f + 1`$ honest ones, and that should keep the seed hidden until $`f + 1`$ honest parties have approved. The case for this is sketched. In [Varve and most of its alternatives](../seeds/seeds.md) votes are a good deal shorter, and tables or rows are published beforehand.

## Limitations

From most severe to least:

- From the stored state of any $`f + 1`$ parties one learns the key and all values. One wrong computation on a replayed request is treated as a corruption, as it is for [all stateless signers](../test-opened/stateless.md#limits), and two builds that disagree on an input are treated the same way. Since requests repeat, work on seeds and points must take a time that does not depend on them.
- By lying once whenever the coordinator goes back to the fast variant, one cheater can impose the slower variant on nearly every message without being identified. The fast variant identifies most wrong values as well, but not one whose only effect is to make a check's sum nonzero. Lies in the slower variant add bytes and rounds until all cheaters are excluded. That cost is paid once by a coordinator that runs one session at a time and holds on to its record of which parties are identified or owe an account. A different coordinator, or the loss of that record, means paying it again.
- Each party holds many seeds. With 25 parties that is $`\binom{24}{8}`$ seeds, about 0.7 million, and their expansion is costly in computation. The argument does not extend to AES-generated streams in place of its hash: it models streams under keys the cheaters hold as oracle answers. How to build a variant with fewer seeds is unsolved.
- Uniqueness has a narrow scope. It applies to one name of the key, one setup and one version of the rules, and it is not something a verifier can check. Under a second name for the same public key, each message has a second signature. A new version of the rules needs new keys, even if every holder switches at the same moment, because two signatures on one nonce let the key be computed. A setup serves one key, and no seed or point of the key is ever replaced under its name.
- Approvals build up over time. After the verdict has opened, the response goes out on one honest approval. The record an application keeps of what it has approved is state, and an application that is copied or rolled back approves messages that conflict.
- The coordinator is the one party an identification convinces. Nothing stops any member from requesting sessions without limit, so the host of each party must bound them, for each member apart and on a link that authenticates the member.
