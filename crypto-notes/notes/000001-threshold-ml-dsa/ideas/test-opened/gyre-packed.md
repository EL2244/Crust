# Encrypted Gyre with packed points

On this page [encrypted Gyre](gyre-encrypted.md) is adapted to an honest majority. In its opening message, each signer sends one point of a polynomial that packs nine values, and the locks of encrypted Gyre are not needed any more. Readers should already know encrypted Gyre, and below "the base form" means that scheme.

Encrypted Gyre stores the key in an encrypted table, and an FHE evaluator computes each attempt (one nonce with one challenge) under that encryption. The evaluator's results are decrypted with the opening key, which $`N`$ parties, the holders, share among themselves. Opening a value means that each holder applies its share of the opening key to the ciphertext and sends what comes out. The upshot is that every holder sends a share of every opened value, thousands of values per attempt.

All these shares are there because the base form tolerates the corruption of all holders but one, and the one honest share that remains must then carry each value with no help from the others. An honest majority makes this unnecessary. The number of corrupt holders is $`f`$, and $`T'`$ holders answer an attempt, where $`T' \ge 2f + 1`$. For 17 of 25 and $`f = 8`$, the 17 holders that answer include nine honest ones, and a ninth is all that each of them needs to carry. This is why we put nine values on one polynomial, with each holder sending one point of it plus noise.

Two mechanisms of the base form disappear with packing. Both needed each value to have shares of its own:

- the zero-sum masks, which concealed shares until all signers held the same view;
- the locks, with which a spare share could unmask a false opening, and which bring in two lattice instances for their security.

The masks give way to a gate and the locks to a distance test. The packing is explained first, followed by the two substitutes.

## Packed decryption shares

The smallest case has $`f = 1`$, three answering holders and two packed values. Holder $`i`$ is assigned a node $`\alpha_i`$, the point where polynomials are evaluated for that holder. Two sharings of the opening key $`\mathsf{ok}`$ are made, $`\mathsf{ok}X + r_0`$ and $`\mathsf{ok}X^{-1} + r_1`$ with $`r_0, r_1`$ uniform and independent, and holder $`i`$ gets each of them evaluated at its node. With $`r_0 = r_1`$, a holder at a node other than $`\pm1`$ would subtract its two shares, get $`\mathsf{ok}(\alpha_i - \alpha_i^{-1})`$ and read the opening key. It uses the first share on one ciphertext and the second on the other, then adds the two results.

Decryption being linear in the key, the sum from each holder is a point of $`x_0X + x_1X^{-1} + r`$. Here the phases $`x_0`$ and $`x_1`$ are the two plaintexts together with their small errors, and $`r`$ is a random constant. Three points fix the three coefficients, and with them both phases. The corrupt holder sees one point at most, and from one point nothing about the key can be learned.

For general $`f`$ and $`T'`$, the random part has degree below $`f`$, and the $`g = T' - f`$ values are packed at the exponents $`f, -1, f + 1, -2, \dots`$ The value exponents and the random degrees are $`T'`$ consecutive exponents between them, and so the $`T'`$ points that answer determine every coefficient. This gives $`g = 2`$ in the smallest case and $`g = 9`$ for 17 of 25 with $`f = 8`$.

Each point is also smudged with noise, so that it depends on the plaintexts only and no longer on the holder's share. The noise is multiplied in decoding and again in the proof.

- When decoding, the coordinator takes combinations of the points with short integer vectors that cancel the random degrees, in the way that the weights $`1, -2, 1`$ cancel a linear polynomial on three consecutive integers, and then rounds by [nearest plane](../../references.md#babai86). The noise is scaled by the length of these vectors.
- In the argument, the simulator knows the $`f`$ corrupt shares and the plaintexts and works out the honest points from them. It does so by dividing by a monic polynomial with a unit constant term, as happens at roots of unity, using integers only. The division multiplies the error of the ciphertexts by a factor, the amplification, and the noise must still hide the amplified error.

Taking roots of unity as nodes keeps both factors small. For 25 holders, the nodes are roots of unity of order 30, which belong to a ring of degree 8. They cannot lie in the ring the evaluator works in, because the maps that pull values out of its ciphertexts are linear only over the integers. The ring of nodes is tensored on instead, and a share has eight coordinates. The dealer draws each coordinate of each random part on its own, since a draw that serves several coordinates leaves a few holders more equations than unknowns. Shares grow eight times larger while messages keep their size: each coefficient of a point then holds a word of eight values.

Decoding inverts the matrix formed by $`T'`$ consecutive powers of the nodes. Up to a unit, its determinant is a product of differences of nodes, each of them a divisor of 30. It follows that every modulus must be coprime to 2, 3 and 5. The wrap modulus of the base form is even, and this variant shifts it by one, to the prime $`M = 2^{20} - 2^{10} - 1`$.

## Gates in place of zero-sum masks

A packed point cannot be given a zero-sum mask. Masks that cancel across all nine values lie on a polynomial of degree at most seven, and the eight corrupt points pin that polynomial down. The opening key can do without a mask, each point being simulated separately, but the values cannot.

Unmasked values are open to attack. In the attack, the eight corrupt holders are not among the signers, and the coordinator steers nine signers to one challenge and the other eight to a second. The corrupt shares strip out the random degrees. From there the nine points determine the first response, and the remaining eight furnish equations in $`\mathbf{s}_1`$. It adapts the attack of [Goyal, Liu and Song](../../references.md#gls19) (section 2), which [Benhamouda et al.](../../references.md#gprss) call double dipping. At 5 of 7, all of $`\mathbf{s}_1`$ follows from two attempts in [a toy model](../../code/calc/variants/gyre_packed_toy.py), which also plays the names in gate values and in tags, the digest of the challenge, the hashed weights and the choice of moduli against their attacks.

To block this, the two online messages of an attempt are sent under [Graupel's gate](../test-hidden/graupel.md#signing-after-the-message). This is a key that cannot be formed without a 32-byte value from each other signer, sent on the same view of the attempt. Each value names the stage, its sender and its receiver, since otherwise a party's own message opens its gate. The view holds the message and the attempts in use, and for the second message also a digest of the encrypted challenge, without which two builds that differ on $`c`$ give $`\mathbf{s}_1`$. No online message can be opened before the honest signers hold the same view, and this excludes the split just described. Two other jobs fall to the gate.

- It keeps answering apart from approving. Normally the signers and the answering holders are the same set, but at 13 of 25 all 25 holders answer and the message needs approval from 13 only. An approver holds back its gate value until it approves, which leaves the remaining holders, the helpers, free to answer without approving anything. The set of approvers enters the view, and each party refuses a list that repeats a name, names a holder that does not answer or lies below the threshold, which exceeds $`f`$; otherwise a message that no honest party approved gets signed. For the same reason each party forms the encoded message and the challenge $`c`$ itself. An approval names the key, the answering holders, the approvers and the message.
- It acts as a delivery check. A party whose gate key comes back to it can conclude that all honest signers sent on its view.

## Checking decoded values

After decoding each opening, the coordinator sends the decoded values back to the parties as claims, and these may be false. With $`T'`$ points on a polynomial of degree $`T' - 1`$, no point is left over to catch a false claim. In the base form, that was the job of the locks. The check falls to the parties, who run it at two stages:

- before the masked commitment $`\mathbf{D}`$ is sent, as a false claim at that stage would let junk be opened;
- before the mask $`\mathbf{m}`$ of the response is sent, since the mask of a rejected attempt must remain closed.

The parties hash the claims into weights and use them to form 32 random weighted sums of the differences between opened values and claims. True claims make all of these sums zero. The sums are opened through the leading coefficient of a polynomial of degree $`f`$, and with 25 holders that coefficient packs eight sums into one word. Each point goes to all parties, authenticated with pairwise keys by a tag that covers sender, receiver, view and points, and a party reads its own points from memory. Without the names, a coordinator reflects a party's points and tags back to it and a false claim passes. Zero sums place the points within a small distance of a polynomial of lower degree, and each party tests that distance, on the points of all answering holders and on every polynomial. Each party forms the weights and the lattice basis of this test itself, with a separate stream for each vector of weights and weight zero on the slots that the attempt does not use. It refuses a claim outside its range (one bit for a flag, four bits for a place of the digits behind $`\mathbf{w}_1`$, and a value below its modulus for $`\mathbf{D}`$, $`\psi`$ and $`\chi`$), takes each claim into its view, and later reads $`\mathbf{D}`$ and $`\mathbf{w}_1`$ from memory. Without these rules junk opens, or the mask of a rejected attempt, or the wraps show. A failed test erases the batch.

A false claim gets through with probability about $`2^{-256}`$ for each view that the coordinator tries. At least $`f + 1`$ of the points are honest, and on them a short integer vector recovers the leading coefficient, irrespective of what the corrupt holders send. A sum passes the test only if it lies on a short arc around zero modulo a prime. A false sum is uniform modulo that prime, which puts it on the arc with probability $`2^{-8}`$, and all 32 sums must get there for a pass. The test involves no decoding.

The smallest case appears in Figure 1. There five of seven holders answer and two are corrupt, which makes $`f = 2`$. The sums lie on a polynomial of degree 2, zero sums leave the points near a line, and the $`f + 1 = 3`$ honest points keep a false sum off it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-gyre-packed-dark.svg">
  <img src="../../figures/side-gyre-packed.svg" width="640" alt="Five signers sit at roots of unity. Each sends one noisy point that carries three values, under a gate that opens only when all hold one view. The coordinator decodes the values and returns them as claims. Random sums of differences between values and claims then lie on a polynomial of lower degree only if the claims are true, and each signer tests this before it releases the mask.">
</picture>

**Figure 1.** Of seven holders, five answer and two are corrupt. With zero sums the points lie near a line, and three honest points keep a false sum off it.

One rule keeps the check from leaking. The sums are public, which means each difference must be taken in a modulus where its value has already been opened. The coordinator then already knows the sums, and nothing new comes out. The base form uses an identity over the integers that breaks this rule, and applied here it would tell whether a rejected response wrapped.

## Signing

1. The parties generate coins (two rounds), and each then evaluates the groups of attempts. A party commits to new random bytes, also after a restart, and tests that both lists hold its own entry and that each piece opens its commitment, since a coin that repeats puts two challenges on one nonce. It evaluates on the table whose hash it has tested, and here and in the later steps it refuses a ciphertext whose certified noise passes its threshold, since the error could show the opening key.
2. Over three rounds the parties open and check the flags and open $`\mathbf{D}`$. Each party carries out the comparison under encryption.
3. With the message known, $`\mathbf{w}_1`$ is opened under a gate. The public test's two values, $`\psi`$ and $`\chi`$, follow, again under a gate. A failed test sends the parties back to the start of this step.
4. On a pass, the coordinator sends back the claims and the gate key of each party. Each party stops unless the claims pass the public test and the key is that of its own last gate, since the mask of a rejected attempt gives the key. The parties send authenticated points of the sums, test them, and send points of $`\mathbf{m}`$.

## Security

We sketch the argument, which follows that of the base form. Gates hold each online message shut until one view has been agreed. The checks rule out junk openings and any release of the masks of rejected attempts. With smudging, each point depends only on the plaintexts. This allows the encrypted table to be swapped for a uniform one, which reaches the ideal game of the base form.

Provided evaluation is correct, for any fixed hash function $`H`$ the argument ends at two parts. One is forgery against the ML-DSA-65 signer as specified, with $`\mathbf{t}`$ given, which [the classification of assumptions](../ground/assumptions.md) puts on rung 1 (the standards). The other is three terms per attempt for the MLWE problem on which ML-DSA-65 is built (rung 2). Verifiers execute ML-DSA-65 as specified. The one restriction is on the key. Its matrix has to pass a public test on the norm of $`16\mathbf{A}`$ at each root, and the bound gets divided by the probability of passing that test. The bound has one more term that depends on the matrix, as in [Gyre's reduction](gyre-reduction.md#from-the-game-to-fips-204), and that term's smallness is a premise when the matrix is expanded with SHAKE128. The argument can do without the two lattice instances beneath the locks. The amplification shows up in the bound as a loss that grows with the number of attempts. $`\mathbf{D}`$ is responsible for most of that loss, because the error of the nonce gets multiplied by $`16\mathbf{A}`$.

The evaluator's assumptions are circular security (rung 4b, for which no reduction is known), ring-LWE (rung 4a), LWE in the generator (rung 3), random oracles for the hash functions internal to the protocol, and correct evaluation. The adversary statically corrupts $`f`$ holders and the coordinator, and the key comes from a dealer. A message is considered signed from the moment all honest parties have started on it. At 17 of 25, that point comes after nine honest approvals.

## Cost

With packing, one point carries $`T' - f`$ values, nine at 17 of 25, where the base form sends a share of each. Gates and checks come on top. Attempts run in pairs share their gates, and so paired attempts send fewer bytes apiece.

[Graupel](../test-hidden/graupel.md) computes considerably less, and its [form with tokens and active sets](../test-hidden/graupel-turns.md) needs an honest majority too, but its proof programs the hash. The argument here leaves $`H`$ as it is. So long as all 25 signers stay online, [Yedoma](../test-hidden/yedoma.md) has a proof of this kind on rung 1 and does without a dealer. Packing does not help small groups much. At a threshold of 2 of 3, [Nunatak](nunatak.md) takes its assumptions from rungs 2 and 1, works without a dealer and evaluates nothing under encryption.

[The lower bound on signer bytes](../walls/signer-bytes.md) is about reductions that go to the ML-DSA-65 signer as specified, keep the key and program no oracle after the message. This design programs the protocol's internal oracle, which puts it outside that class.

## Limitations

The limitations below run from most to least severe.

- Any coalition of $`f + 1`$ holders can open the table and read off the key.
- Correct evaluation is taken as an assumption rather than proved.
- The key relies on the gate and the check. If a gated message is opened on a split view, $`\mathbf{s}_1`$ is revealed. The same happens with two challenges on one nonce, so an attempt serves once, each step runs once, and a restart drops its batches. All parties must derive the same routes, constants and weights, since two maps of one nonce reveal $`\mathbf{y}`$ and then $`\mathbf{s}_2`$. Each coordinate of a point takes noise of its own. With a holder's pairwise keys one can open its gates and forge authentication tags toward it.
- Keys have a limited lifetime. The more attempts and holders there are, the larger the loss from the amplification. For that reason, under full packing, a larger group ends up with a shorter-lived key. Looser packing of $`\mathbf{D}`$, at four values in each polynomial, leaves some points spare, and from them the decoder learns the smudging noise. The amplification then shrinks and the key lasts longer, in exchange for more bytes. Nothing keeps track of how many attempts have been made.
- The size of the group is limited because the amplification grows with every additional holder, which puts large groups out of reach.
- Every one of the $`T'`$ holders has to respond. A single cheater can make every attempt fail without being identified. The check needs $`f + 1`$ honest points, so with fewer than $`2f + 1`$ holders online the locks of the base form would have to stay.
- The security model has a narrow scope. Adaptive corruption costs [a guess of the corrupt set](../../proofs/adaptive-tools.md#3-guessing-the-set). Quantum queries to the protocol's oracle remain an open question. The argument does not cover copied state.
- A dealer generates the key. Dealerless key generation, refresh and resharing are left open.

## Related work

[Packed Moulin](../test-hidden/moulin-packed.md) and [robust packed signing](../test-hidden/robust-packed.md) pack the products of an MPC protocol in the style of [Franklin and Yung](../../references.md#franklin-yung). The construction here packs decryption shares instead. [Fosli et al.](../../references.md#fikw22) employ one sharing per position. Taking shares in a ring tensored with a group is the same as [black-box sharing](https://eprint.iacr.org/2019/1134). Using roots of unity as nodes follows [Albrecht and Lai](../../references.md#al21), [Brakerski et al.](../../references.md#bfm25), [Pilvi](../../references.md#pilvi) and [Tulva](../../references.md#tulva). [The dispersed signer](../walls/generic-dispersed.md) packs the decryption shares of the generic signer in a similar way, putting all values at the top exponents. Three variants fail. Pads on points have just $`f`$ dimensions, and the $`f`$ corrupt points fix all of them. A lattice mask on the values has no noise of its own, because decoding at the points is exact. The security of a lock opened on points would come down to LWE at a much smaller noise rate than for the lock of the base form.
