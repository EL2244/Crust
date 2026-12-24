# Nunatak: two-of-three signing with one secure addition

Nunatak, a 2-of-3 threshold signer for ML-DSA-65, tolerates one corrupt party and produces signatures that an unmodified FIPS 204 verifier accepts. It builds on [the wrapped response](wrapped-response.md), in which a short response is formed from the high-order bits of a uniform residue plus the key term, and on [its reduction](gyre-reduction.md), whose proof ends at a standard signer without programming the hash. For the wrapped response, the general circuit constructs the nonce one bit at a time and spends [roughly 137,000 multiplications](wrapped-response.md#the-signing-circuit-and-its-cost) modulo $`q`$ per attempt (an attempt is one nonce used with one challenge). With three parties and one corruption, almost all of that work goes away. The only secure computation remaining is a single binary addition with hidden carries.

Each secret is the sum of three *pieces*, $`A`$, $`B`$ and $`C`$. Every piece is expanded from a seed shared by two of the parties, following pseudorandom secret sharing ([Cramer, Damgård and Ishai, 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf)). There are three parties, a *dealer* $`D`$ and two signers $`E_1`$ and $`E_2`$, and they hold the pieces as follows:

- $`D`$ holds $`A`$ and $`B`$;
- $`E_1`$ holds $`A`$ and $`C`$;
- $`E_2`$ holds $`B`$ and $`C`$.

Every party has two pieces and is missing one. Summing pieces needs no messages, so a uniform residue is obtained without any interaction. Subtracting its top three bits, once those are known, gives a short nonce. The bits themselves need not stay secret. The commitment is linear in the pieces; $`\mathbf{w}_1`$ is once more the top bits of a sum. The secure part is a sum of three small numbers, one per piece, whose carry must stay secret. The dealer helps with this addition; signing itself falls to the two signers.

| | Nunatak |
|-|-|
| Setting | $`T = 2`$ of $`N = 3`$; one party corrupted, static, with the network controlled by the adversary; all three prepare, one fixed pair signs |
| Verifier and key | unmodified ML-DSA-65; one long-term key with FIPS 204's distribution, generated with no trusted party |
| Core assumptions | ML-DSA-65 unforgeable with $`\mathbf{t}_0`$ public; ML-DSA-65's MLWE instance, three terms per attempt (ML-DSA-65's lattice problems); a premise on ExpandA's matrices; the hash is not programmed |
| Machinery | ML-KEM, a PRF, cSHAKE256 as a generator, an unforgeable authentication of one round of key generation, and three hashes as random oracles apart from the signature's (the standards) |
| Rounds and bytes | 8.4 rounds after the message; 106 kB from the busiest party per later signature<sup>[measured, scaled](../../benchmarks/designs/nunatak.md#bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup> |
| After a lie | abort; nobody is identified |
| State | two key pieces and two pair keys (one shared with each other party) on disk under authentication; prepared batches in memory; no counter in any step, but the calling program strikes each consent and counts runs of key generation on disk, in a store that it never restores; the third party keeps nothing between batches |

Unforgeability is proved on paper, [even for quantum queries](../../proofs/nunatak-quantum.md). A [Lean](../../lean/Nunatak/Whole/Signed/Late/Main.lean) proof spans key generation, preprocessing and signing together, for static corruption and classical queries, [within limits](../../proofs/nunatak.md#4-what-lean-covers). A refinement proof transfers a bound to the code, under further premises and [below the target level](#limitations). The [code](../../code/nunatak) has been built and benchmarked.

## Deriving a short nonce from a uniform residue

The wrapped response requires, per coefficient, a pair of linked values. One is a residue $`\xi`$ that is uniform modulo $`q`$. The other is a short nonce close to $`\xi/8`$, also shared modulo $`q`$. The factor 8 comes from what the signers open later, namely $`\xi + 8c\mathbf{s}_1`$, which is roughly eight times the response $`\mathbf{z}`$ of FIPS 204. Dividing a shared residue by 8 is the hard part. The construction therefore multiplies a uniform residue by 8 and extracts both values from the product.

The starting point is a uniform residue $`Y`$, the sum modulo $`q`$ of the pieces $`Y_A`$, $`Y_B`$ and $`Y_C`$. Every holder multiplies its piece by 8 and appends three random low bits $`u_J`$. The result, $`X_J = 8Y_J + u_J`$, is a residue modulo $`8q`$, and the three of them are summed modulo $`8q`$.

The residues modulo $`8q`$ split into eight intervals, each of $`q`$ consecutive values. The sum falls in one of these, interval $`g`$, at offset $`\xi`$ within it. Because $`Y`$ and $`\xi`$ are sums of pieces modulo $`q`$, they need no extra work. The interval index $`g`$ is different, because it cannot be computed locally. When $`g`$ is known, $`Y - g(q-1)/8`$ approximates $`\xi/8`$. As $`\xi`$ is smaller than $`q`$, the nonce has size at most roughly $`q/8`$.

A worked instance uses $`q = 41`$, hence residues modulo 328, and the pieces 120, 250 and 77. Their sum modulo 328 is 119, which lies in interval $`g = 2`$ at offset $`\xi = 37`$. Removing three bits from each piece recovers the pieces of $`Y`$, namely 15, 31 and 9, and hence $`Y = 14`$ modulo 41. Because $`(q - 1)/8 = 5`$, the short nonce equals $`14 - 2 \cdot 5 = 4`$, close to $`37/8`$.

For $`g`$, each interval is subdivided into $`2^{16}`$ *steps*, each roughly 128 values wide. Without communicating, every piece holder computes its *index* $`I(X_J) = \lfloor 2^{16}X_J/q \rfloor`$, the count of whole steps from zero. Since the residues modulo $`8q`$ contain $`8 \cdot 2^{16} = 2^{19}`$ steps, $`g`$ consists of the three most significant of the 19 bits of $`I(X_A) + I(X_B) + I(X_C) + 1`$. Any bits above these merely count complete wraps.

Each index loses under one step, and adding 1 centres the resulting error. Consequently an error in $`g`$ is possible only within one step of an interval boundary. For the numbers above, using four steps per interval, the indices are 11, 24 and 7. Adding 1 to their sum gives $`43 = 10 \cdot 4 + 3`$, and hence interval $`10 \bmod 8 = 2`$.

$`g`$ can be made public. The argument holds two pieces fixed and lets the third range over all $`8q`$ residues. For each value it measures the offset from the start of the interval $`g`$ that the indices give. That offset always lies in a set of $`q`$ consecutive integers, and every pairing of an interval with one of those integers arises exactly once.<sup>[Lean](../../lean/Nunatak/Statement/Round.lean#L30 "Nunatak.Covers")</sup> Hence $`g`$ is uniform and independent of $`\xi`$. The range of the offset is termed the *window*. It consists of $`q`$ points beginning within one step of zero, and $`\xi`$ remains uniform on it.

Rounding the commitment uses the same technique. Here $`16\mathbf{w}`$ is reduced modulo $`16q`$, and the residues modulo $`16q`$ are split into sixteen intervals. The interval index of $`16\mathbf{w}`$ is $`\mathbf{w}_1`$, matching [rounding as a carry](wrapped-response.md), while its offset $`\xi'`$ equals 16 times the low bits of $`\mathbf{w}`$. For this rounding, $`2^{14}`$ steps per interval are enough.

In masked implementations, each share is switched to a smaller modulus independently ([Coron, Gérard, Montoya and Zeitoun, 2022](https://eprint.iacr.org/2021/1314), §8.2, following [Fritzmann et al., 2021](https://eprint.iacr.org/2021/479) at first order). Shares are also rounded using the same indices ([Coron et al., 2023](https://eprint.iacr.org/2023/896), §4.1). The technique of summing the high bits of shares originates with [Algesheimer, Camenisch and Shoup, 2002](https://eprint.iacr.org/2002/029) (§4.1).

## Secure addition of the indices

The three indices must be added without revealing any bits of the sum other than the top ones. Holding $`A`$ and $`B`$, the dealer adds their indices in the clear and obtains a number $`a`$. The other summand, $`r`$, is the index of $`C`$ plus the centring 1, and both signers know it because each of them holds $`C`$.

The sum $`a + r`$ is secret. Every party is missing one piece, and a carry of $`a + r`$ would leak information about that piece, so no party may learn a carry.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/nunatak-carry-dark.svg">
  <img src="../../figures/nunatak-carry.svg" width="640" alt="Three parties hold three pieces, each piece known to two of them. The dealer adds the indices of pieces A and B in the clear, and the two signers know the index of piece C. One binary addition on masked carries gives the top bits, which open, while the low bits stay hidden.">
</picture>

**Figure 1.** Secure computation happens in this step only. The dealer knows one summand, both signers know the other, and the only values that travel are masked carries. $`I_J`$ denotes the index $`I(X_J)`$, shown with 11 of its 19 places.

The addition runs bit by bit, beginning at the least significant position.

At position $`i`$, the two signers hold the incoming carry $`k`$ as XOR shares. The dealer shares one seed with each signer, and each of these two seeds supplies one half of a mask bit $`m`$. Hence the dealer knows $`m`$ and neither signer does. Each signer sends out its share of $`k \oplus m`$, after which both know $`e = k \oplus m`$. Earlier, the dealer shared the bit $`a_i`$ and the product $`ma_i`$, sending one bit for each of the two, because $`E_1`$ derives its halves from a seed. The outgoing carry is the majority of $`a_i`$, $`r_i`$ and $`k`$, which equals $`a_ir_i \oplus a_ik \oplus r_ik`$. Substituting $`k = e \oplus m`$ rewrites it as $`(r_i \oplus e)a_i \oplus r_im \oplus ma_i \oplus r_ie`$. Because $`r_i`$ and $`e`$ are known to both signers, and $`a_i`$, $`m`$ and $`ma_i`$ are held in shares, each signer computes its share of this carry locally.

Each position costs four bits of communication: the dealer sends two, and each signer sends one. Like daBits and edaBits ([Rotaru and Wood, 2019](https://eprint.iacr.org/2019/207); [Escudero et al., 2020](https://eprint.iacr.org/2020/338)), the adder combines arithmetic and Boolean shares. The dealer replies to a request from the signers, and none of its messages depends on anything the signers send afterwards. The dealer therefore speaks once for a complete batch and is stateless.

For protocols of this class, the adder's cost is almost optimal. The class is this: the dealer speaks first and only once, and each signer computes its share of the next masked carry without communicating, for all digits of $`r`$ and all previous masked carries. If privacy is perfect, the three parties send at least $`3.78 \log_2 P - 4.8`$ bits when each interval has $`P`$ steps, whichever mixed radix is used.<sup>[proof](../../proofs/nunatak-digit-serial.md#2-the-bound)</sup> At 16 positions the bound is 56 bits for more than $`2^{16}`$ cells and 59 for exactly $`2^{16}`$, and this adder uses 61 up to its first top bit.

Outside the class, the only known lower bound for protocols is much smaller. It bears on any protocol among three parties, built on pre-shared seeds, where any two parties hold additive shares of a nonce with 1,280 coefficients, each taking values in a range of $`2^{20}`$ points. Assume the nonce's entropy, as seen by each party, is at most 10 bits below $`1280 \cdot 20`$, even for a party with unbounded computation. Then each party must send [at least 2 bits per coefficient](../../proofs/lower-bounds/joint-seeds.md#1-helpers-with-free-shared-seeds).<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Seeds.lean) for public messages, [proof](../../proofs/lower-bounds/engine-transfer.md#5-private-messages-in-public) for private ones, figure [computed](../../code/calc/bounds/joint-seeds.py)</sup> The bound is stated for protocols that follow a fixed schedule, store no correlations and never call ideal two-party functions. A party in Nunatak sends an average of 22 bits per coefficient.

The adder opens the top bits of the sum as it produces them. For the nonce, these bits are the interval indices $`\mathbf{g}`$, which can be made public. For the commitment, they are $`\mathbf{w}_1`$, which must stay hidden until the message is known. To keep it hidden, the dealer first adds two random values modulo 16 to the top of $`a`$:

- $`\eta_A`$, drawn from the seed it has in common with $`E_1`$;
- $`\eta_B`$, drawn from the seed it has in common with $`E_2`$.

In place of $`\mathbf{w}_1`$, the adder opens $`\mathbf{w}_1 + \eta_A + \eta_B`$. A signer knows one $`\eta`$ but not the other, and waits for the message before sending the one it knows, in steps 1 and 2 below.

A party that cheats might send wrong bits. However, each adder message is a degree-two relation among values that the other two parties hold. So each sender proves all of its messages in a batch to those two parties, in zero knowledge, with a folded proof a few kilobytes long ([Boneh et al., 2019](https://eprint.iacr.org/2019/188); [Boyle et al., 2019](https://eprint.iacr.org/2019/1390), [2021](https://eprint.iacr.org/2022/261)). Before this check passes, a cheater receives only uniformly random bits, no matter what it sends. A signer signs with nothing of a batch until the dealer's proof, the other signer's proof and the closing MAC have passed.

The dealer's message and the signers' exchange travel under one-time pads and MACs from the seed of their two ends, so the remaining party can neither read nor change them, even if it runs the network or relays them. The dealer knows $`m`$ and would read each carry from $`e`$. A receiver checks each MAC before it reads the message.

## Testing and releasing the response

The signers use the nonce and $`\mathbf{w}_1`$ to decide whether the attempt passes FIPS 204's tests, and they open the response only if it does. Short masks $`\mathbf{m}, \mathbf{m}'`$ are added to the nonce and the commitment, a step borrowed from the circuit of [Gyre](gyre.md), whose response wraps modulo $`q`$. Two values modulo $`q`$ are opened:

- $`\psi = \xi + 8c\mathbf{s}_1`$, whose test is the analogue of FIPS 204's bound on $`\mathbf{z}`$;
- $`\psi' = \xi' - 16c\mathbf{s}_2`$, whose test, the *low part*, corresponds to the bound on the low bits of $`\mathbf{w} - c\mathbf{s}_2`$ and to the count of hints.

No message is spent on the masks. Each piece draws its part of them from its seed.

Of each value, a signer holds all pieces but one. The other signer sends that one and could lie about it. The dealer also knows that piece, so it prepares, before signing, a MAC tag that the checking signer can verify.

In what follows, $`E_1`$ sends piece $`A`$ and $`E_2`$ checks it. Piece $`B`$ is handled symmetrically. Nine secret linear forms are shared by $`E_2`$ and the dealer. The dealer evaluates them on piece $`A`$ of $`\xi`$ and $`\xi'`$ and sends the result to $`E_1`$, covered by a one-time mask known to $`E_2`$.

The key term depends on $`c`$, which arrives only later. Yet $`c\mathbf{s} = \sum_k c_kX^k\mathbf{s}`$ is a signed sum of 49 of the 256 rotations $`X^k\mathbf{s}`$. The dealer takes advantage of this and tags each rotation of the key piece once per batch. When $`c`$ becomes known, $`E_1`$ folds its tags into one tag of 27 bytes, which authenticates its piece of the whole response.

Each signer's tag is needed. If a cheater's piece carried no tag, the cheater could shift it into the accepted range. Attempts that fail the test would then be released, and the unmodified verifier accepts the resulting signatures.<sup>[measured](../../code/experiments/attacks-nunatak/tests/tags.rs); in [Lean](../../lean/Nunatak/Witness/Broken.lean "Nunatak.Protocol.Witness.tag_needed") the reduction's claim fails for a second signer that skips this test</sup>

The protocol below has $`E_2`$ send at first only the top 16 of the 23 bits of its piece of $`\psi'`$, so that $`E_1`$ can run the low part before anything else is opened. Messages all carry a MAC, keyed from the seed that the signers share, over the batch, the attempt, the message to sign and all earlier messages of the attempt. An attempt takes one message, and a signer answers each of its steps once.

1. $`E_1`$ takes the message and sends $`\eta_A`$, accompanied by a one-time tag from the dealer.
2. $`E_2`$ refuses a used attempt and a nonce that is spent or has an attempt in flight. It checks the MAC on its own copy of the message, takes the message, checks the tag on $`\eta_A`$ and computes $`\mathbf{w}_1`$ and $`c`$. It sends $`\eta_B`$ with the one-time tag on it, and the top 16 bits of its piece of $`\psi'`$.
3. $`E_1`$ checks the tag on $`\eta_B`$, computes $`c`$ and runs the low-part test. If some value of the 7 missing bits would make it fail, $`E_1`$ closes the attempt and moves on to the next. If not, it marks the nonce spent and sends its pieces of $`\psi'`$ and $`\psi`$ with their tag.
4. $`E_2`$ refuses a closed attempt. It marks the nonce spent, checks the tag and runs the whole test. If the test passes, it sends the remainder of its pieces, its tag and its masks. It does so once under its caller's approval, for the first attempt that passes.
5. It is now $`E_1`$'s turn to check and test. It forms $`\mathbf{z}`$ and the hints, and outputs the signature if it verifies.

The early test in step 3 gives up little. Sixteen bits locate $`\psi'`$ to within 128 points, whereas the rejection zone spans 7,296 points. As a result, step 3 decides almost as the whole test would, and loses 2% of the passes (0.2564 against 0.2624).<sup>[computed](../../code/calc/variants/nunatak_costs.py)</sup>

The test lets through only what a standard signer would sign. An interval index can be wrong within one step of a boundary, and for that reason the test cuts one step off each end of a window (128 points for $`\psi`$, 512 for $`\psi'`$). In the low part, the three small pieces of the mask need some room, and it lies within that margin.

## Reusing unopened nonces

The low part turns away three attempts in four, and none of them ever opens $`\psi`$. A rejected attempt leaks information on the nonce only through $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$, an MLWE sample in masks that are never opened. This allows an unopened nonce to take new masks and to have its new $`\mathbf{w}`$ rounded.

In a run with no stop, nonces are consumed by attempts that pass the low part and by no others. Only a close frees the nonce of an attempt in flight, and a signer that stops, at a timeout or a failed test of a tag or MAC, drops the nonce of each attempt that has taken the message and is not closed. The upshot is 6.6 roundings for a signature but only 1.7 nonces, saving a quarter of the bytes.<sup>[proof; computed](../../proofs/nunatak-rate.md#2-the-figures)</sup> In the case of one signer, [Sprenkels and Westerbaan, 2020](https://eprint.iacr.org/2020/1158) (§3) also test the low bits first and redraw only one polynomial of the nonce.

A nonce becomes *spent* as soon as a signer sends or tests $`\psi`$. Each signer must refuse a spent nonce according to its local memory. If that rule is dropped, two prepared attempts on one nonce reveal the key.<sup>[measured](../../code/experiments/attacks-nunatak/tests/spent.rs); in [Lean](../../lean/Nunatak/Witness/Broken.lean "Nunatak.Protocol.Witness.marks_needed") the reduction's claim fails for a first signer that forgets its marks</sup> Old masks on reused nonces leak it as well, and five or six of them led to the key with no response released.<sup>[measured](../../code/experiments/attacks-nunatak/tests/masks.rs)</sup>

## Security

A message is deemed signed once every honest signer of some attempt has taken it, in step 1 or 2. [A stricter bound](../../proofs/nunatak-hosts.md#6-one-consent-one-signature) covers the five steps under static corruption, with the calling program fulfilling its duties. It assigns each valid signature a distinct attempt and a distinct consent at each honest signer. Relative to the [strong form](../../terms.md#strong-form), the theorem stated for strong unforgeability, it contains one extra term, for the masks of each attempt. The corrupt party is one piece short, and the tags guarantee that all opened values are correct. On this basis the proof needs two hybrid steps.

The first step gives each attempt a nonce that no other attempt uses. For an attempt that opens $`\psi`$ nothing changes, because no later attempt uses its nonce. An attempt that does not open it has masks that are never opened, and this permits replacing its MLWE sample with a uniform one. After that swap the attempt carries no information on the nonce, and it makes no difference whether later attempts use a new one. This step contributes two MLWE terms, one for the move to the uniform sample and one for the move back.

The second step calls the standard signer. Now that each attempt has a nonce to itself, an attempt's accepted views are in bijection with standard signatures consistent with fresh masks. The simulator of [Gyre's reduction](gyre-reduction.md) applies at this point with one oracle call, and one more term enters the bound. In the end a forgery is bounded by a standard forgery, three MLWE terms for each attempt and statistical terms, for any hash function.<sup>[Lean](../../lean/Nunatak/Statement/Online.lean#L230 "Nunatak.Unforgeable")</sup>

The step from messages and tags to this game holds in a model where the preprocessing is ideal, as is the link between honest signers.<sup>[Lean, for that model](../../proofs/nunatak.md#4-what-lean-covers)</sup> Other theorems put the real preprocessing and key generation in front of it.<sup>[Lean, with limits](../../proofs/nunatak.md#4-what-lean-covers)</sup> The joined bound is also obtained with the MLWE terms taken at the masks' own distribution, and for a standard signer whose key shows $`\mathbf{t}_1`$ alone. The latter costs $`2^{38}`$ more signatures, a solver for $`\mathbf{t}_0`$ whose time is not counted, and a premise concerning atypical keys.<sup>[Lean](../../lean/Nunatak/Whole/Standard/Main.lean "Nunatak.Whole.Standard.unforgeable'")</sup> Corruption in these theorems is static. Adaptive corruption costs a factor 4 for a key that suffers one corruption in its lifetime, with *signed* read over the parties that are honest at the end.<sup>[proof](../../proofs/nunatak.md#27-the-adder-and-its-check-realize-the-functionality)</sup>

Because each mask is a draw from the key's distribution plus nine times a uniform value plus a constant, the terms follow from ML-DSA-65's MLWE instance with a loss of a factor $`3Q_s`$ for $`Q_s`$ attempts.<sup>[Lean](../../lean/Nunatak/Statement/Widened.lean#L17 "Nunatak.Unforgeable65")</sup>

One can also assess the masks at their true widths, 342 and 18 values (MLWE at other distributions). At those widths, the masks' terms are 7.9 bits below the key's own MLWE term in core-SVP after $`2^{64}`$ signatures at [6.6 attempts each](../../proofs/nunatak-rate.md#2-the-figures). Measured in quantum gates, the spare bits are used up at about $`2^{61}`$ signatures, and at $`2^{64}`$ the bound lies about 3 bits under a standard key.<sup>[estimated](../../security/margins.md#instances)</sup> The terms count attempts. A release is the one thing that spends an approval, so a corrupt signer can bring a message to any prepared attempt, and no step caps the attempts. These margins take for granted that an attack's advantage [grows linearly with its work](../../security/margins.md#the-linear-rule).

In the specified form, the bound holds in full against quantum queries to the hashes. It picks up terms for a search for 32-byte strings, for a false proof and for a hybrid over the keys that are new in each batch. When there are three oracles, that last term makes the bound trivial at $`2^{128}`$ queries of depth $`2^{64}`$; the hybrid is not needed if the MAC is modelled as a fourth oracle and the generators satisfy two counting premises.<sup>[proof](../../proofs/nunatak-quantum.md)</sup>

## Cost

A later signature costs the busiest party, $`E_1`$, 106 kB and 8.4 rounds after the message. A round is a request of $`E_1`$ and the reply of $`E_2`$. These figures come from runs of the code, which averaged 6.50 attempts per signature, scaled to the design's 6.6.

The code prepares batches of 16 attempts. A batch with fresh nonces takes [23 rounds](../../code/nunatak/runs/counts.txt) before the message (21 on average over all batches).<sup>[measured](../../benchmarks/designs/nunatak.md#rounds-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup> With one attempt at a time, the code signs in 8.3 rounds on average after the message, and in 16 at the 90th percentile.<sup>[measured](../../benchmarks/designs/nunatak.md#rounds-online-p90-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup>

Running several attempts on one message in parallel means fewer rounds, but some of the bytes go to surplus attempts. For 4, 6 and 12 attempts in parallel, signing lasts 3.6, 3.1 and 2.3 rounds.<sup>[measured](../../benchmarks/designs/nunatak.md#rounds-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup> The signers in these runs have at least 28 prepared attempts on hand before any message other than the first (30 with six in parallel, 36 with twelve), enough that a signature seldom waits for a batch.

In the code, the dealer's messages to $`E_2`$ pass through $`E_1`$, a relay that a direct link from the dealer to $`E_2`$ makes unnecessary. The table reports kilobytes sent per signature over 600 signatures.<sup>[measured](../../benchmarks/designs/nunatak.md#t2-n3-f1-batch16-parallel1-stock28-coordinator-signer), with the split [computed](../../benchmarks/designs/nunatak.md#t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct) from the same runs</sup>

| Sender | kB |
|-|-|
| dealer | 61.3 |
| $`E_1`$, with the relay | 104.7 |
| $`E_1`$, its own messages | 47.1 (26.9 before the message, 20.2 after) |
| $`E_1`$, the relayed part | 57.6 |
| $`E_2`$ | 59.1 |
| all three, without the relay | 167.5 |

Counted under the benchmark's rule, the message lengths give the dealer 9.43 kB per attempt (spread 0.06) and 62.0 kB per signature (spread 1.8). In the runs the dealer sent 9.43 kB per attempt, and over many batches the per-signature figure is 59.1 kB with batches of 16 and 55.2 with batches of 32.<sup>[computed](../../code/calc/variants/nunatak_counts.py)</sup> This puts most of the gap to the figures below down to the batch size, and a lesser part down to first batches and unused supply.

The busiest party spends 87 ms of processor time per signature, over batches of 16 attempts, counting the prepared attempts that go unused.<sup>[measured](../../benchmarks/designs/nunatak.md#cpu-party-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup> Scaled to the design's 6.6 attempts, the runs give 8.4 rounds, 88 ms, 62 kB from the dealer and 106 kB from $`E_1`$. A first signature, on a batch of 16 new nonces, takes 362 kB from $`E_1`$ in the mean of four runs (305 to 498).<sup>[measured](../../benchmarks/designs/nunatak.md#bytes-first-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup>

Direct links and larger batches lower the traffic. The count works up from the [cost per coefficient](../../proofs/nunatak.md#23-the-adder-for-one-coordinate), taken over all three parties together: 62 bits to round $`\mathbf{w}`$ and 67 for a nonce. For batches of 32 with direct links to the dealer, the busiest party's output per signature is 57 kB (57.4) when attempts go one at a time and 80 kB (80.2) when six run in parallel.<sup>[computed](../../proofs/nunatak-rate.md#2-the-figures)</sup> Over 4,000 signatures each, runs of the code on batches of 32 match these figures within their errors of 1.5% and 1.0%: they give 57.2 and 80.8 kB once the relayed part and the leftover supply are deducted.<sup>[measured](../../code/nunatak/runs/counts.txt)</sup>

A variant, *Nunatak in three messages*, sends more bytes in return for fewer rounds. In step 2 $`E_2`$ sends all of its response, $`E_1`$ tests and releases, and $`E_2`$ outputs. Nonces are never reused. The forgery bound also holds for it, on paper;<sup>[proof](../../proofs/nunatak.md#14-the-theorem), with [its inputs](../../proofs/nunatak.md#5-options-with-no-code)</sup> the stricter bound with one consent per signature does not apply to it. It lies outside Lean and the specification and is not built, so its figures are computed.

The table below shows, for a pair signing over many batches of 32 attempts with direct links to the dealer, the kilobytes sent per signature and the mean number of rounds.<sup>[computed](../../proofs/nunatak-rate.md#2-the-figures), by [script](../../code/calc/variants/nunatak_costs.py)</sup> Between messages the pair adds batches, in order that no signature waits for one. For the schedule in three messages, the 2.1 rounds break down into 1.57 rounds of request and reply and the release, which receives no reply and is reckoned as half a round.

| Schedule | All three, kB | Busiest, kB | Rounds after the message |
|-|-|-|-|
| one attempt at a time | 158 | 57 | 8.3 |
| six attempts at once | 226 | 80 | 2.9 |
| three messages, six at once | 328 | 138 | 2.1 |

With one attempt at a time, runs of the code on batches of 32 recorded 157.2 kB overall, 57.2 kB from the busiest party and 8.23 rounds. For six attempts in parallel the figures were 227.8 kB, 80.8 kB and 2.94 rounds. The leftover supply has been subtracted from these figures (as run: 158.0 and 57.4 kB, and 228.6 and 81.3 kB). The runs averaged 6.56 and 9.64 attempts per signature, and the computed averages are 6.57 and 9.55.<sup>[measured](../../code/nunatak/runs/counts.txt)</sup>

## Key generation

No trusted party is needed for key generation. Each coefficient is $`3x + x' - 4`$, where $`x, x'`$ are two digits in $`\lbrace 0, 1, 2 \rbrace`$. Each digit is itself the sum, modulo 3, of three pieces. The dealer, who knows two of a digit's pieces, shares modulo $`q`$ two bits that indicate whether their sum is 1 and whether it is 2. Since the signers know the third piece, from their side the digit is linear in these two bits.

One round of key generation has to be authenticated. With that round carrying a 4.6 kB ML-DSA-87 signature, the code takes nine rounds and 48 kB from the busiest party.<sup>[measured](../../benchmarks/designs/nunatak.md#bytes-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer)</sup> A party can abort a run once it has seen the public key,<sup>[measured](../../code/experiments/attacks-nunatak/tests/keygen_ends.rs)</sup> so the number of runs multiplies the forgery bound, and its square multiplies the ML-KEM terms and the terms for repeated strings. A standard key can also be split into pieces by its holder, who is then trusted. A separate theorem bounds forgery under this import, and its signing terms carry no factor for the number of runs. Its conditions are an honest owner, calling programs that meet their obligations, at most one exposed holder per split, designated beforehand, fresh secret seeds and no clone at the other holders, and a counting premise on the PRF. Among the obligations, the keys and coins of the owner's links stay secret, and the owner forms the digests on its stored keys once, after testing the key.<sup>[proof](../../proofs/nunatak-import.md#2-the-game-and-the-theorem)</sup>

## Refresh

Because signing reveals nothing about the pieces, they can be renewed. A refresh adds a sharing of zero, generated from a seed under keys that the refresh erases afterwards. It replaces the pair keys and erases every prepared batch. For a generated key, the refresh tolerates one corruption per epoch, provided four conditions hold:

- its messages are sent under keys that no earlier corruption has seen and that the operators compare outside the machines;
- any party held during the refresh is counted in both epochs;
- no old share is erased until all three have signed a statement that they stored the new one;
- every refresh and every repair comes with a signed approval.

Under adaptive corruption, the proof guesses the corrupted party in every epoch, losing 2 bits per epoch, with abandoned refreshes counted. The refresh is a variant on paper, outside the specification and the code.<sup>[proof](../../proofs/nunatak-refresh.md)</sup>

## Other parameter sets

ML-DSA-87 has the same two roundings (8 and 16 intervals). Constructing a form for it is an open problem. The proof would require masks for its key, digits modulo 5 during key generation, and more than [one oracle call per attempt](../../proofs/band-opening.md#one-oracle-call-an-attempt). A single call needs $`\kappa a_0 \lt 1`$. For ML-DSA-87, $`\kappa = (2^{23}/q)^{1792} = 5.76`$, while a uniform draw passes both norm tests with probability $`a_0 = (1 - 241/2^{20})^{1792}(1 - 241/(2\gamma_2))^{2048} = 0.258`$. This gives a product of 1.49, compared with 0.68 for ML-DSA-65.

ML-DSA-44 instead rounds to 32 and 44 intervals. Since a top digit modulo 44 is not a set of bits, handling it would take dealt values and proofs over a second field. [Yedoma on these parameter sets](../across/other-sets.md#costs) comes with [a proof](../../proofs/other-sets-yedoma.md#6-the-theorem) that, for a typical matrix, reduces to the unmodified signer of either set. With four parties, all online, the busiest sends an estimated 57 kB on ML-DSA-44 and 74 on ML-DSA-87, over roughly 20 rounds.

## Limitations

- Attempts are state to be used once. A signer that is reset or cloned, or whose random source and clock both repeat, answers two challenges with one $`\xi`$ if the other signer is corrupt or has the same fault, and from this the key can be computed.<sup>[measured](../../code/experiments/attacks-nunatak/tests/repeats.rs)</sup> For a generated key and classical queries, the forgery bound holds where each batch has a signer that stays honest and unaffected for as long as its nonces are in use, provided that the second signer refuses a start on a nonce that has an attempt in flight. More than one signature can then come from one approval. A restart with new secret seeds adds the term for the tag of the store and no other.<sup>[proof](../../proofs/nunatak-resets.md)</sup>
- A fault or a changed build at an honest party counts as a corruption of that party, so where one other party is corrupt, it can give the key. The dealer is deterministic and responds to repeated requests, which lets the network replay a request until a fault strikes.
- An approval must be kept with its share. An import gives no evidence of knowing the key: pieces computed with the public key as the only input satisfy its checks.<sup>[measured](../../code/nunatak/tests/second.rs)</sup> Two corrupt peers can also conclude a key generation under any public key.<sup>[measured](../../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> The second signer turns away an approval made on other pair keys, but no step looks at the consent behind it.

  If a host (a party together with its calling program) filed consents by key, the consent for such a false share could be applied to its true share, and a corrupt signer would then end up with the signature.<sup>[measured](../../code/experiments/attacks-nunatak/tests/consents.rs)</sup> To prevent this, the host [must keep](../../specs/nunatak.md#duties-of-the-caller) each consent with the share it was given for, and must run, for each share, one process with a memory of its own. The forgery bound under a generated key then holds where such shares exist. With refresh it needs one rule more, the last of the refresh conditions above: a signed approval for each refresh and repair.<sup>[proof](../../proofs/second-committees.md#10-nunatak)</sup> A key imported from an honest owner also has a bound of this kind, if the calling programs and the owner fulfil their duties and the key is not refreshed.<sup>[proof](../../proofs/nunatak-import.md#2-the-game-and-the-theorem)</sup>
- Each batch needs the third party and is usable by one pair. If one party is lost, all pieces are with the other two. Under a generated key, they can admit a replacement third party as part of a refresh, with the pieces checked against their stored hashes.<sup>[proof](../../proofs/nunatak-refresh.md)</sup> Before that, they can sign only with what memory still holds. A host whose store fails its test counts as lost. The repair is neither specified nor implemented, and a survivor that withholds its piece ends the key.

  Both must participate and approve the new party, and they must take their most recent sharing as the starting point. No step tests that approval. A lost or retired device in someone else's hands is counted as the one corrupt party of each epoch that it had not erased.<sup>[computed](../../code/calc/variants/nunatak_refresh_limits.py)</sup>
- The refinement proof that starts from the code does not attain the target level. It [ties the code to the model](../../lean/ties/Refine/Nunatak/MainEngine.lean "Refine.Nunatak.signedSecure") all the way from key generation to a signature. Its win condition is narrower. It covers a single key and a single list of identity keys and builds the callers' signatures into the game. It allows up to $`2^{20}`$ batches and fewer than $`2^{20}`$ calls of the parties, with messages to sign under $`2^{29}`$ bytes and other inputs under $`2^{30}`$ ([bounds](../../lean/BOUNDS.md#s32)). Its givens are ideal draws, most hashes modelled as random oracles, unquantified collision terms, unproved premises about KMAC, and two further premises, namely that no stream of a sampler or a coin in the hashes the crate defines runs out of acceptable values ([samplers](../../lean/BOUNDS.md#s30), [also](../../lean/BOUNDS.md#s31)) and that calls into ML-KEM return ([ML-KEM](../../lean/BOUNDS.md#s43)). The challenge sampler reads at most 256 bytes; if they do not suffice, the model and the signers go on with a challenge of fewer than 49 terms, which the verifier in the code refuses ([challenge](../../lean/BOUNDS.md#s3)).

  As written, and with their records read as indexed ones, its solvers cost up to $`2^{35}`$ times the forger's calls, and each call that begins or joins a batch counts in it as 64 signing requests. Priced heuristically, with MLWE at 181 bits, its MLWE terms reach 1 at $`2^{128}`$ oracle calls with as few as 1,366 such calls,<sup>[Lean](../../lean/ties/Refine/Nunatak/MainPins.lean "Refine.Nunatak.pairedLateRange"), arithmetic alone</sup> nowhere near the cap of $`2^{20}`$. The refinement checks the steps of the code, and the security level is taken from the theorems above.
- Lean does not count the solvers' steps. In the joined bound of the model they come with the same factor $`2^{35}`$ as written. On the MLWE underlying ML-DSA-65, the bound then reaches 1 at $`2^{128}`$ calls from about $`2^{16.4}`$ signing requests, for key generation run once.<sup>[estimated](../../proofs/nunatak.md#4-what-lean-covers), with advantage linear in work</sup> [A lemma on paper](../../proofs/nunatak.md#4-what-lean-covers) supplies solvers of the same advantage that sample lazily, at the forger's work and a fixed part of about $`2^{108}`$ bytes, under a heuristic concerning KMAC's streams. Using these, for a single key generation with ML-DSA-87 on its links and $`2^{64}`$ signatures, the joined bound is 0.3 bits below a standard key in gates at the masks' widths and 68 bits below it on the MLWE of ML-DSA-65 itself, as on paper.<sup>[estimated](../../code/calc/security/nunatak-lean-level.py)</sup> These figures and the fixed part hold provided callers admit only the asks to start, join or deal batches that these signatures need, refused ones included ([the counts](../../proofs/nunatak.md#4-what-lean-covers)). The protocol does not impose this limit.
- No party is identified by an abort, and with attempts run singly, the number of rounds has a long tail.
- As in Gyre, signatures differ detectably from those of a single signer,<sup>[measured](../../code/experiments/attacks-nunatak/tests/told.rs)</sup> and $`\mathbf{t}_0`$ does not stay hidden.

## Related work

The proof of Nunatak does not program the hash, and the key is distributed as in FIPS 204. [Rime](../test-split/rime.md) and *Mithril* ([Celi, del Pino, Espitau, Niot and Prest, 2026](../../references.md#mithril)) send fewer bytes overall. They need no third party and answer in an average of two and four rounds respectively, but their proofs program the hash, as the proof of [Ogive](../test-hidden/ogive.md) does. For $`N = 3`$, each of Ogive's parties sends roughly 6 kB over 3.2 rounds under ML-DSA's lattice problems, provided the third party also answers after the message.<sup>[measured](../../benchmarks/designs/ogive.md)</sup>

[Helped Moulin](../test-hidden/moulin-helped.md) is structured the same way, with every party preparing and $`T`$ of them signing. For three parties it sends 836 kB per later signature,<sup>[measured](../../benchmarks/designs/moulin-helped.md#bytes-later-t2-n3-f1-batch32-pack0-sealed1)</sup> more than ten times Nunatak's 62 kB on direct links and about eight times the 106 kB with our code's relay.

Several [published signers](../published/published-stock.md) are closely related. *Trilithium* also has two signers plus a helper that communicates once, on one-hot vectors modulo $`q`$. In Trilithium a corrupt helper can mount attacks that its authors term selective disclosure attacks and regard as harmless. *TALUS* does its preparation with Boolean carries and gives its key a bounded lifetime. *Quorus* rounds by the same factor and performs its test in secret. [Cozzo and Smart](https://eprint.iacr.org/2019/1060) estimated what generic MPC would cost for Dilithium, and for its hash among three parties.

For some functions, three parties with one malicious cannot have guaranteed output while also hiding inputs from one more party ([Alon, Omri and Paskin-Cherniavsky, 2020](https://eprint.iacr.org/2020/701), Theorem 1.1, §1.1.2). Nunatak halts with an abort.

Converting replicated shares to bits locally appears in [ABY3](https://eprint.iacr.org/2018/403) and [Araki et al., 2018](https://eprint.iacr.org/2018/762) (§4.3). The term *share splitting* for this was introduced by [Fantastic Four](https://eprint.iacr.org/2020/1330) (§1.2), which attributes the conversion to ABY3 and Araki et al. Dealer-assisted masked wires follow [ASTRA](https://eprint.iacr.org/2019/429) and [Katz, Kolesnikov and Wang, 2018](https://eprint.iacr.org/2018/475) (§2.1), in which one party receives correction bits for the AND gates.

Nunatak is the starting point for [a variant with no MLWE term](nunatak-unsent-bits.md), [forms for larger groups](nunatak-wider.md) and [a two-party form with no third party](nunatak-two.md). The last of these keeps lasting records, and its form with silent oblivious transfer relies on LPN, another studied problem.

## Files

[Specification](../../specs/nunatak.md) · [proofs](../../proofs/nunatak.md) · [quantum queries](../../proofs/nunatak-quantum.md) · [refresh and repair](../../proofs/nunatak-refresh.md) · [Lean theorems](../../lean/Nunatak/Main.lean) · [code](../../code/nunatak/README.md)
