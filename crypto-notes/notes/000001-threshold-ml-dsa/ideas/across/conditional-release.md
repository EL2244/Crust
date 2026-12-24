# Conditional release

After the challenge, each party holds a share of the response $`\mathbf{z}`$. A single secret bit, the verdict of the rejection test, decides whether $`\mathbf{z}`$ may be revealed. A rejected response is correlated with the key and must never be opened. In Moulin, about $`2^{25}`$ rejected responses reveal the key if they can be told apart, and in Graupel roughly $`2^{26}`$ attempts suffice to recover it.<sup>[measured, scaled](../../code/calc/security/attacks-moulin-rejected-responses.py); [measured, scaled](../../code/calc/security/attacks-graupel-rejected.py)</sup> The shares, however, are summed by a coordinator, who may misreport any sum. *Conditional release* is the step that opens $`\mathbf{z}`$ on a true pass and never otherwise.

The constructions divide according to whether any party can falsify the verdict. If no party can, the parties may learn the verdict and withhold $`\mathbf{z}`$ when it is negative. If some party can, the parties instead send $`\mathbf{z}`$ under a mask that vanishes only when the verdict is both correct and positive.

## False reports of openings

Moulin's [single-scalar test](../test-hidden/one-scalar-test.md) reduces the entire rejection test to a single number $`\theta`$. An attempt (one nonce used with one challenge) passes when $`\theta`$ plus some noise falls in a public window. The test has the parties open

```math
v = \theta + E + r,
```

where $`E`$ is the noise, hidden from every party, and $`r`$ is a mask known to nobody. The value $`\theta + E`$, which equals $`v - r`$, is never revealed. Instead, from the opened $`v`$ and their shares of $`r`$, the parties derive shares of an *accept bit* $`b`$, which is 1 only if $`v - r`$ lies in the window. The bit reads whole cells of values of $`r`$, so a cell that an end of the window cuts counts as a rejection.

Consider the case where $`T - 1`$ of the $`T`$ signers are corrupt. Because no share is redundant, the coordinator can report any $`v'`$ as the sum, and the parties will compute their shares of $`b`$ as though $`v'`$ were correct. Shifting $`v'`$ shifts the window, which can let a rejected attempt pass. In helped Moulin without a check on $`v`$, a report off by half the modulus opens every rejected response (13 of 13 at 3 of 5 and 9 of 9 at 5 of 9). With all rules applied, it opens none.<sup>[measured](../../code/calc/moulin/majority-online.py)</sup> In Graupel, with the term for the top digit left out of its [lock](../test-hidden/graupel-lock.md), altering that digit of $`v'`$ by half its range opens 8 of 8 rejected responses.<sup>[measured](../../code/calc/security/attacks-graupel-steps.py)</sup> Hence, before $`\mathbf{z}`$ is opened, both of the following must hold:

1. each opening was reported correctly ($`v' = v`$);
2. $`b = 1`$.

These claims can be tested on values that every party sees. We refer to this approach as *checking in the open*, and either MACs or proofs can carry it out.

With MACs, each shared value $`x`$ is accompanied by shares of $`\Delta x`$ for a hidden key $`\Delta`$. This lets every party locally form a share of $`\Delta(x - x')`$ for any claimed $`x'`$. The claim $`b = 1`$ is simply another claim of this kind. The parties add up these shares and proceed if the total is zero. Because a corrupt party sending last could cancel the others' shares, the shares have to be committed first. If the commitment is left out and a corrupt party sends last, every refused response of the run opens in unaided Moulin, while none opens under the [cover](#computing-the-product) described below.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> In toy versions of two other designs, a check share chosen last cancels the sum.<sup>[measured](../../code/calc/variants/glaze_finished_toy.py); [measured](../../code/calc/variants/names_runs_toy.py)</sup> The method needs three rounds after $`v`$ (commit, open, send $`\mathbf{z}`$).

Proofs are the alternative. [Glaze](../test-hidden/glaze.md) has no mask $`r`$. There, $`v`$ is the sum of the signers' scores (each signer's part of the tested number) plus hidden noise. If an attempt passed, each signer proves its score and its share of the noise, which MACs bind before the message. It then sends $`\mathbf{z}`$ after the other signers' proofs verify. This method uses two rounds after $`v`$. [A variant on samples](../test-split/corner-rounds.md#the-joint-test-with-preprocessed-coins-and-early-proofs) proves some attempts together with their scores, thereby saving one of these rounds.

Round counts for a joint test checked in the open are bounded from below. Assume that a proof binds each response, that tests run in the clear, that responses travel in the clear or under pairwise masks, that all messages pass through the coordinator, and that no signer is co-located with the coordinator. Under these assumptions, [the minimum](../test-split/corner-rounds.md#lower-bounds-on-rounds) is three rounds after the message, unless the bound on a single round can be circumvented.<sup>[proof](../../proofs/lower-bounds/joint-rounds.md#1-three-rounds)</sup>

Figure 1 illustrates four further constructions. Two are for a verdict that cannot be falsified, and two are for one that can.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/tour-release-dark.svg">
  <img src="../../figures/tour-release.svg" width="640" alt="Four ways to release the response only when the attempt passed. Where nobody can fake the verdict, the parties learn it first and then send the response (majority Moulin) or the last mask (Gyre). Where cheaters can fake it, each share carries a term that is zero on a true pass and hides the response otherwise: a cover of one-time MACs (unaided Moulin) or a lock that is an LWE sample (Graupel).">
</picture>

**Figure 1.** Whether the verdict can be falsified decides whether the parties may withhold the response. The check value $`\delta`$ (defined below) is zero on a true pass and is multiplied by a secret. In the cover the secret consists of MAC keys, and in the lock it is an LWE secret.

## Withholding when the verdict cannot be falsified

A [Rime](../test-split/rime.md) signer derives its challenge itself and tests its own piece of the nonce (the short part that only it knows) under that challenge, so the verdict never passes through another party. It answers an attempt only if it accepts it, and masks each answer pairwise so that the masks cancel in the sum and only the sum is revealed. Most of these answers are sent for nothing, since a signature comes only from an attempt that all $`T`$ signers accept. Sending [accept bits first](../test-split/rime-shorter.md) saves most of those bytes but adds a round.

Two rounds cannot save those bytes. Assume that the nonce pieces are independent, that no part of any piece is fixed by a shared string, and that the response is the sum of the pieces. The accept bits, for their part, are assumed independent and unpredictable from public values, shared strings, the key or another signer's state. Under these hypotheses, the one message that a signer sends after the challenges [must carry a response](../test-split/corner-rounds.md#lower-bounds-on-rounds) for every attempt that might end up signing. A signer that can first find out which attempts the others accept is exempt, and a signer co-located with the coordinator is in that position.<sup>[proof](../../proofs/lower-bounds/local-rounds.md#1-two-rounds-carry-many-responses); [Lean](../../lean/LowerBounds/LocalRounds/Main.lean#L7 "LowerBounds.LocalRounds.bytes") on ideal draws, as a bound on the mean length of this message</sup>

Against one corrupt party, each piece of the nonce can go to two holders, and no verdict can then be falsified. At the first pass, [Ogive](../test-hidden/ogive.md), which tests attempts in order, stops and withdraws the commitments made for the later attempts.

A joint test gets the same from an honest majority. Among $`2f + 1`$ signers, let at most $`f`$ be corrupt and let each hold a Shamir share of degree $`f`$, with pairwise keys authenticating the shares so that the coordinator cannot alter them. A corrupt party can block an opening but cannot change its result: away from the true value, the shares do not lie on a single polynomial. This is how [Majority Moulin](../test-hidden/moulin-majority.md) opens the accept bit $`b`$, and if $`b = 1`$ it then sends $`\mathbf{z}`$. [Robust Graupel](../test-hidden/graupel-robust.md) uses the same method to decode its verdict. Masks are unnecessary and every message can be checked. A false share is therefore detected straight away, and if the set of holders is larger, [its sender can be identified](cheaters.md).

[Majority Gyre](../test-opened/wrapped-response.md) keeps less secret. It puts the response behind a short mask $`\mathbf{m}`$. Each attempt opens the masked value, the wrapped response $`\psi`$, and runs the test on it publicly. Until a pass, $`\mathbf{m}`$ is the one value kept back, and in the meantime a single MLWE sample conceals it. Even in this design, a false report would expose the key. A false $`\psi`$ might pass on an attempt that the true one had failed. The mask would then be opened on a rejected attempt, telling which coefficients wrapped, and every wrap puts a bound on one coefficient of $`c\mathbf{s}_1`$. When the crate's built-in test is disabled, the masks are opened on every one of the 133 rejected attempts, and the wraps of 81 coefficients near an edge become visible;<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup> with 400,000 attempts, bounds of this kind fix the key,<sup>[measured](../../code/experiments/attacks-gyre/tests/counts.rs)</sup> and in runs without the short masks, fitting the wraps of $`\psi`$ gives a forgery after $`2^{19}`$ attempts, or after $`2^{18}`$ when the wraps of $`\psi'`$, the second value that Gyre opens, are added to those of $`\psi`$.<sup>[measured](../../code/calc/security/attacks-gyre-wraps.py)</sup> That is why Gyre, too, relies on self-checking openings.

[Yedoma](../test-hidden/yedoma.md) runs in secret the tests that the standard specifies and opens their verdicts unchecked, since a false report does no more than shift a uniform value. Before the masked low part is opened there is one check on shares, and there is another before $`\mathbf{z}`$.<sup>[proof](../../proofs/yedoma.md#4-after-the-message)</sup> [Yedoma in fewer rounds](../test-hidden/exact-fewer-rounds.md) replaces these two waits with the locks of the next section, and a low part that is uniform for every key [opens a round earlier](../test-hidden/exact-three-rounds.md).

## Masking by a check value under a dishonest majority

Because nothing stops the coordinator from reporting falsely when all parties but one may be corrupt, the parties never read the verdict. Instead, one shared value checks two claims together: that the report $`v'`$ equals the true sum $`v`$, and that the accept bit $`b`$, computed at $`v'`$, is 1. In a large field, with one hidden MAC key per claim, $`\Delta_v`$ and $`\Delta_b`$, the *check value* is

```math
\delta = \Delta_v (v - v') + \Delta_b (b - 1).
```

It vanishes whenever both claims are true. The value $`\delta`$ is never opened directly. Each party sends a share of $`\mathbf{z} + \mathbf{a}\delta`$, where the *multiplier* $`\mathbf{a}`$ is secret and uniform:

- if the attempt truly passes, $`\delta = 0`$ and the shares sum to $`\mathbf{z}`$;
- in every other case the sum is uniform, unless the corrupt parties cancel $`\delta`$ with an error they introduce, which requires guessing a key. In unaided Moulin's [cover](../test-hidden/cover.md) the chance is at most $`2^{-131.7}`$ in each attempt.<sup>[Lean](../../lean/Moulin/Cover/Main.lean "Moulin.conditional_release"), for an honest party fixed in advance and ideal preprocessing</sup>

Such openings allow the parties to respond to whatever claim the coordinator makes, once per attempt, without checking the claim, so long as every honest party responds to one and the same claim, a condition that [masks keyed on the view](#other-release-conditions-and-the-effect-on-the-proof) enforce. If the attempt truly passes, the coordinator gets $`\mathbf{z}`$. In every other case it learns nothing more than that the attempt was not released. Restricted to the sums, $`n`$ releases under a single key can be simulated to within $`n/\lvert\mathbb{K}\rvert`$ when keys lie in a field $`\mathbb{K}`$.<sup>[Lean](../../lean/MoulinHelped/Release/Main.lean "MoulinHelped.Release.releases")</sup>

The construction is an instance of conditional disclosure of secrets ([Gertner et al., 1998](https://doi.org/10.1145/276698.276723)), as formulated by [Aiello, Ishai and Reingold, 2001](https://doi.org/10.1007/3-540-44987-6_8) (section 3.1). The reported commitment $`\mathbf{w}`$ needs protection as well. Without such protection, responses open on a $`\mathbf{w}`$ of the coordinator's choosing, in half or more of 8 attempts in unaided Moulin, in 61 of 61 accepted ones in three-round majority Moulin, and in 69 of 69 accepted ones in helped Moulin.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-online.py); [measured](../../code/calc/moulin/majority-online.py)</sup> That protection may take the form of a third term in $`\delta`$, a commitment, a private test run by every signer, or a coin that shifts $`\mathbf{w}`$ after the message.

Designs vary in how they compute the product, in what they mask, and in how long their secrets stay in use.

### Computing the product

Since $`\mathbf{a}`$ and $`\delta`$ are both secret, and $`\delta`$ is not fixed until after the message, computing their product is nontrivial.

Unaided Moulin's [cover](../test-hidden/cover.md), a mask made from one-time MACs, applies Beaver's technique. With a preprocessed mask $`\phi`$, the parties open $`\delta - \phi`$ while holding shares of $`\mathbf{a}\phi`$. This makes $`\mathbf{a}\delta = \mathbf{a}(\delta - \phi) + \mathbf{a}\phi`$ computable locally. Because the opened value is uniform, a party gains nothing by sending last, and a single short round takes the place of commit and open. Helped Moulin follows the same approach with [a cover that the helpers prepare](../test-hidden/moulin-helped.md). Graupel's [lock](../test-hidden/graupel-lock.md) performs the multiplication under encryption and needs no round at all.

Under an honest majority, masking is also an option for saving rounds. Multiplying two shares of degree $`f`$ gives a point on a polynomial of degree $`2f`$, and $`2f + 1`$ signers together hold enough of these points. Consequently each signer multiplies its shares of $`\mathbf{a}`$ and $`\delta`$ locally, without anything being opened. This *local product* is the basis of [three-round majority Moulin](../test-hidden/moulin-majority-three-rounds.md).

Here the check value can do without secret keys. The keys $`\Delta_v`$ and $`\Delta_b`$ were there to protect the opening of $`\delta - \phi`$, in which a corrupt party could have cancelled an error it knew. The local product removes that opening altogether. The two claims must nonetheless be kept separate, and a public generator $`Z`$ of an extension field does this with $`\delta = (v - v') + Z(b - 1)`$. Since both brackets lie in the base field while $`Z`$ lies outside it, the two terms cannot cancel. As before, the terms are sent under masks that cancel in the sum, and every signer tests $`\mathbf{w}`$ privately under a hidden key.

### What is masked

The two covers and the local product mask all 1,280 coefficients of $`\mathbf{z}`$ in the 44-bit field of their MPC. The mask $`\mathbf{a}\delta`$ is assumption-free, but the pairwise pads that hide each individual term lean on a PRF. Coefficients widen from 23 bits to 44, and with them the final message swells from 3,680 to 7,040 bytes.<sup>[computed](../../code/calc/moulin/counts.py)</sup>

Another option is to encrypt each share of $`\mathbf{z}`$ with a hash stream under a short key and to mask just that key. Such a masked key is termed a *lock*. A [three-round form of unaided Moulin](../../specs/moulin-unaided-three-rounds.md) applies these as *locks on seeds*. It phrases acceptance itself as a test for zero: two polynomials in the top bits of $`r`$, locked individually, whose zeros cover 55 to 63 of the [admitted cells](../test-hidden/one-scalar-test.md#computing-the-accept-bit-with-one-masked-opening). Cells are ranges of values of those top bits. A cell is admitted when each of its points, combined with the reported $`v'`$, gives a value inside the window.

Graupel's lock is limited to masking a short key. Its mask carries LWE noise. A short key comes through that noise by rounding, and an exact $`\mathbf{z}`$ would not.

[Pingo](../test-hidden/pingo.md) pairs locks with the local product. It keeps Glaze's test, and an honest majority checks the proofs of scores on shares, where they boil down to one check value. Of the signers, $`f + 1`$ then lock their responses under short keys, and all signers open each key plus a random multiple of that check value. The key is recoverable only when the check value is zero, and this allows the check and the response to share one round.

[Serac](../test-hidden/serac.md) uses two layers of such keys, an outer and an inner one, to lock responses to the single-scalar test. The outer layer opens if no reported value was wrong, and the inner one if the verdict is a pass. Take away the outer layer, and a coordinator could obtain verdicts on false values whose pass rate differs from key to key. For two keys, a verdict on a false value passes with probability 0.940 under one and 0.954 under the other, while a verdict on the true value passes with probability 0.878 under both.<sup>[computed](../../code/calc/variants/moulin_cores_toy.py); [proof](../../proofs/serac.md#7-measured-rates-and-rules-that-must-not-be-dropped)</sup>

[Nunatak for two](../test-opened/nunatak-two.md#checking-the-sum-modulo-q-and-modulo-8) locks the masks of a wrapped response under a key that opens when two small equations hold. Since a false report there doubles as a test on the key, an audit and the signers' persistent records bound the number of false reports, each record costing five bits of the bound. With the audit and the stopping rule switched off, bounds on $`c\mathbf{s}`$ predicted all 30 verdicts. With the full set of rules in force, 16 key lifetimes ended after an average of 0.44 tests on the key, and never more than two.<sup>[measured](../../code/calc/variants/nunatak_two_toy.py)</sup>

### Accept labels

A short key involves few products, few enough to preprocess them all and dispense with Beaver's round. Accept labels put this into practice.

Party $`i`$ draws two random values, $`K_i`$ and $`\Delta_i`$. It encrypts its share of $`\mathbf{z}`$ under its *accept label* $`K_i + \Delta_i`$, and the coordinator is meant to learn that label only on a true pass. Write $`\hat{b}`$ for the accept bit plus a secret multiple of the MAC check on the report $`v'`$. With this choice $`\hat{b} = b`$ on a correct report, and on an incorrect one it is uniform.

The MAC of $`v`$ is opened alongside $`v`$, under a mask. With both reports public, $`\hat{b}`$ is linear in values that preprocessing shared. Besides each such value, preprocessing has shared its product with $`\Delta_i`$. Hence shares of $`K_i + \Delta_i\hat{b}`$ can go out in the same round as the encrypted responses, and the coordinator sums them. Three cases arise:

- a true pass ($`\hat{b} = 1`$) lets the coordinator learn the accept label and, through it, $`\mathbf{z}`$;
- a true rejection ($`\hat{b} = 0`$) lets it learn $`K_i`$;
- a false report gives neither.

[Frazil](../test-hidden/frazil.md) adopts accept labels and sends them, like Serac, under an outer layer of keys. That layer tests the reports, so Frazil's labels read $`b`$ in place of $`\hat{b}`$, and a false report leaves them shut. In Frazil a true rejection opens the next attempt in a list as well, so a list runs only until its first pass.<sup>[proof](../../proofs/frazil.md#3-after-the-message)</sup> A sum breaks when any term is lost. Under an honest majority the label can be put on a polynomial of degree $`2f`$ instead, and any $`2f + 1`$ true points suffice to open it. [Frazil on the votes](../chain/frazil-votes.md#lock-polynomials-from-seeds) derives that polynomial from seeds. [Moulin on a quorum](../test-hidden/moulin-quorum.md) assembles it from pair keys and public corrections.<sup>[Lean](../../machine/quorum-65/lean/Moulin/Stmt.lean "Threshold.Moulin.secure"), as [read here](../../proofs/moulin-quorum.md#3-forgery)</sup> [Tracked Moulin](../test-hidden/moulin-tracked.md#release-by-accept-labels), whose security is an open problem, also releases by accept labels.

Any value fixed early can be treated this way: it is sent encrypted, and a short key releases it. Rime and Graupel send their commitments in this form and open them with 48 bytes.

### Lifetime of the secrets

In unaided Moulin, the MAC keys of the release last for one attempt, and preprocessing makes new ones for each attempt, even [with a lasting engine key](../test-hidden/moulin-lasting.md). In tracked and helped Moulin they last for a batch, and the masks are renewed in each attempt.

The LWE secrets of Graupel's lock live as long as the signing key. Each use gets a fresh module-LWE matrix from a hash of the attempt and of the reported value. This spares the lock any preprocessing per attempt, at the cost of one more assumption.

For each release, Pingo expands a new key and multiplier out of long-lived seeds. The seeds outlive the sessions. If those of $`f + 1`$ signers from one signing set are stolen later, they open the sessions recorded for that set. For a threshold of 5 of 7, the stores of $`f + 1`$ signers open a recorded pool, and those of $`f`$ signers do not.<sup>[measured](../../code/experiments/attacks-pingo/tests/regress_stores.rs)</sup> Serac and Frazil also derive keys and multipliers from long-lived seeds.

## A lower bound for one-round locks on coefficient-wise tests

In each joint test above, $`\mathbf{z}`$ is sent at least one round later than the values it tests. The question is whether they can be sent together.

Gyre is the case at hand: its wrapped response $`\psi`$ is tested against a bound coefficient by coefficient. Together with their shares of $`\psi`$, the parties would send values that release a key to the short mask $`\mathbf{m}`$ when $`\psi`$ passes, and only then. Such values are a lock in the same sense.

Equality is cheap to test with linear forms. Here $`\kappa`$ is the key, $`a`$ a secret mask and $`x`$ the opened value. $`\kappa + a(x - x_0)`$ reveals $`\kappa`$ only at $`x = x_0`$, and $`(x - x_0)\kappa`$ hides it only there. A linear form singles out one point. The check value $`\delta`$ accordingly tests only equalities.

A range test has to stay closed at many points. At Gyre's bound $`\beta = 196`$, a coefficient of $`\psi`$ fails on $`2 \cdot 8\beta = 3{,}136`$ residues, and the 1,280 coefficients together fail on four million.

A lock with no errors needs one term for each failing residue and each value modulo $`q`$ in the key. With nine values in the key, that makes 36 million terms, or $`4.31q`$. The theorem below shows that a lock allowed rare errors is not much cheaper.

> **Theorem.** Let a lock, in the round in which some values are opened, reveal linear forms in uniform secrets that are independent of all other values, with coefficients affine in the opened values. Let it release a key of nine values (enough for 192 bits) if the range test on 1,280 coefficients passes and hide the key entirely if the test fails, erring on at most one point in 10,000. Then it reveals at least $`3.42q`$ values.<sup>[Lean](../../lean/LowerBounds/Reductions/Statement/Lock.lean#L82 "LowerBounds.Reductions.RangeLock")</sup>

$`3.42q`$ values of 23 bits each make 82 MB per attempt.<sup>[computed](../../code/calc/bounds/reductions.out)</sup>

Gyre has a second test, at its own width. When both tests are counted and the opened values are uniform, with one attempt per round and a lock that never errs, a signature needs at least 580 MB, no matter which passing attempts the lock releases.<sup>[Lean](../../lean/LowerBounds/Reductions/Statement/Lock.lean#L92 "LowerBounds.Reductions.LockPerSignature")</sup> These figures add up what all signers send. When only one signer is honest, that signer must send all of it, and with more honest signers the length is shared (for the 580 MB, if an attempt signs with probability $`2^{-15}`$ or more).<sup>[proof](../../proofs/lower-bounds/plain-edges.md#5-locks-on-real-values)</sup> The case of parallel attempts is open.

Linear locks on Glaze's single sum of scores obey [a similar bound](../../proofs/lower-bounds/joint-rounds.md#1-three-rounds), Theorem JT3, which counts preprocessed values but gives no bound in bytes.<sup>[proof](../../proofs/lower-bounds/joint-rounds.md#1-three-rounds)</sup>

### Circumventing the bound

Each of the two known circumventions acts on the number $`\theta`$ of the single-scalar test.

The first uses encrypted tables in place of linear forms, which is possible for a single scalar because it has few digits. In *release through garbled tables*, before $`v`$ is opened, each party fixes a table of encrypted entries with a level per digit. A correct digit's MAC tag decrypts one entry, which contains the key to the next level. An incorrect digit decrypts nothing. Evaluation stops at a single row of label shares. Summed over all signers, these rows give the accept label only when $`b = 1`$. As a result, $`v`$, its tags and the encrypted $`\mathbf{z}`$ are all sent in the same round.

If a majority is honest, the tags are local products, which yields [Moulin in two rounds](../test-hidden/moulin-two-rounds.md) and, with seeds, [the two rounds of Frazil](../test-hidden/frazil.md#signing-in-three-rounds). [Yedoma in two rounds](../test-hidden/exact-two-rounds.md) employs garbled tables but no scalar. Its tables evaluate the standard's tests on the few dozen slots containing coefficients close to a bound, as well as on 69 further slots for the hint count.

The second approach binds the secrets to the nonce and uses Poisson counts. A Poisson count equals zero with probability $`e^{-\text{rate}}`$, which makes rates additive in the exponent.

The *product-form rejection test* expresses $`\theta`$ as a sum with one term per coefficient of the challenge $`c`$, plus small terms in $`cc^\ast`$. For every possible value of a coefficient, preprocessing sets up a secret-shared hidden count. Its rate includes the matching term together with a nonce-dependent offset. Separate counts cover the small terms. The challenge picks out one count per coefficient, and an additional count raises the offsets to a public total. Provided the key and challenge pass a test and the nonce lies outside a set of mass $`2^{-130}`$, the sum $`F`$ of these counts is zero with probability proportional to $`e^\theta`$, to within a factor $`1 \pm 2^{-41}`$.<sup>[proof](../../proofs/product-form-test.md#2-the-chance-of-a-pass)</sup>

$`F`$ is then used in place of $`\delta`$. Parties send $`\mathbf{z} + \mathbf{a}F`$, or a label masked by $`F`$, without opening anything first. With at most 40 signers and an exact Gaussian nonce on Moulin's key, between 0.25 and 0.31 of attempts pass the test, while the scalar test passes 0.59. Consequently, a signature needs roughly double the number of attempts. When attempts run one after another, having two rounds per attempt rather than three saves no rounds per signature.<sup>[computed](../../proofs/product-form-test.md#4-what-the-test-costs)</sup>

## Costs

Figure 2 gives the round count of each construction. Table 1 records which choice each design makes.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/release-rounds-dark.svg">
  <img src="../../figures/release-rounds.svg" width="640" alt="The rounds of one attempt after the message, for thirteen forms of release. Yedoma, which runs the standard's tests in secret slots and withholds until two checks have passed, takes eight rounds among 3f + 1 parties and fifteen among 2f + 1. Withholding after checked openings takes six rounds, a check of MACs in the open five, proofs of the scores four (checked in the open in Glaze, and on shares under a lock in Pingo) or three if they travel beside the scores, a mask times a check value four or three, two layers of locks three or four (Serac, with the low part in one stage), labels under a layer of keys three (Frazil), and garbled tables two, with or without a coin that shifts an open commitment. A linear lock on the test of each coefficient would take two, but a lower bound makes it 82 MB long.">
</picture>

**Figure 2.** Round counts for a single successful attempt. The byte figures for garbled tables are the extra bytes over three-round Frazil.

On average a signature needs more rounds than its successful attempt alone, because failed attempts come before it. A few designs call for more detail:

- **Yedoma** applies its norm tests only to the handful of coefficients close to a bound, which it has sorted beforehand into secret slots. In each slot $`j`$ it opens a masked value $`v_j`$ followed by a verdict $`b_j`$. It does this first for the low-part test and afterwards for the test on $`\mathbf{z}`$. Most attempts stop at one of the verdicts, giving an average of 22 to 23 rounds per signature among $`3f + 1`$ parties and 34 to 35 among $`2f + 1`$.<sup>[estimated](../test-hidden/yedoma.md#cost)</sup>
- **Majority Moulin** reaches agreement on the message first. It then opens $`\mathbf{w}`$ over two rounds so that every share is verified.
- **Glaze and Pingo** carry a block of attempts through the first two rounds and prove only the selected attempt. It is possible for a block to finish with no signature. With Pingo at 17 of 25, keeping two blocks committed before each message, signatures averaged 5.0 rounds.<sup>[measured](../test-hidden/pingo.md#costs)</sup>
- **Serac** first opens the high bits of $`\mathbf{w}`$ and then the low part along with $`v`$. Every additional stage of the low part costs one more round. Since most of its attempts stop at the low part, at 17 of 25 with 8 corrupt parties a signature averages about 6 rounds with one stage and 8 with two.<sup>[estimated](../test-hidden/serac.md#costs)</sup>
- **Frazil** and two-round majority Moulin open $`\mathbf{w}`$ before the message. Their first round opens a coin that shifts it. Because their attempts are chained, a Frazil signature averages 3.1 to 3.5 rounds, or 2.1 to 2.5 with garbled tables.<sup>[estimated](../test-hidden/frazil.md#costs)</sup>

Two published signers perform a secret test on every coefficient and release one round later. Beskar ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)) masks the keys of the encrypted shares with a random combination of the rejection bits. Triptych ([Li et al., 2026](https://eprint.iacr.org/2026/3084)) encrypts them under the accept label of a garbled circuit. Both appear in Table 1 next to our designs.

Table terms: a *kit* denotes the preprocessed material for one masked number. *No identifiable abort* indicates that a corrupt party is able to stop signing without being identified.

| Release | Who may lie | Rounds | What hides a rejected $`\mathbf{z}`$ | Cost per attempt | Evidence |
|-|-|-|-|-|-|
| withhold (Rime) | all but one | 2 | it is not sent | all $`T`$ tests must pass | [proof](../../proofs/rime.md#4-the-theorems) |
| withhold (majority Moulin) | under half | 6 | it is not sent | one round for $`b`$ | [Lean](../../proofs/moulin-majority.md#9-what-lean-covers) |
| withhold after checks ([Yedoma](../test-hidden/yedoma.md)) | under half | 15, or 8 among $`3f + 1`$; two more if hints are in doubt | it is not sent | 58 secret slots, filled ahead; two checks on an attempt that signs; no identifiable abort | [proof](../../proofs/yedoma.md#4-after-the-message) |
| withhold after proofs ([Glaze](../test-hidden/glaze.md)) | all but one | 4 | it is not sent | a coin with MACs, [1.4 to 1.9 kB](../../benchmarks/designs/glaze-engine.md); after a pass, a proof of [55.6 kB with its leaf](../../benchmarks/designs/glaze.md#security192-log-n13-queries27) sent and $`T - 1`$ received (both sizes measured) | [proof](../../proofs/glaze.md#theorem) |
| withhold on pairs ([Ogive](../test-hidden/ogive.md)) | one of all parties | 3, or 2 for two pairs under keys | it is not sent; in two rounds, or among three signers after a false call, a hash stream | two pairs: 32 B and a bit for each tested place; three signers: a kit of 199 to 289 bits ahead, and 380 B for nine places ([computed](../../proofs/ogive.md#4-rows-and-costs)); no identifiable abort | [proof](../../proofs/ogive.md) |
| mask (Gyre) | under half | 4 | an MLWE sample | [5% of passes](../../proofs/gyre.md#3-equal-distributions) | [proof](../../proofs/gyre.md#4-proof-of-theorem-1) |
| locks under a local product ([Pingo](../test-hidden/pingo.md)) | under half | 4 | it is not sent; after a false score, a hash stream | a coin of 21 to 41 B; after a pass, a proof of 3 kB and $`32(f + 1)`$ B; no identifiable abort | [proof](../../proofs/pingo.md#6-the-theorem) |
| two layers of locks ([Serac](../test-hidden/serac.md)) | under half of the holders, who may be all signers but one | 3 with $`2f + 1`$ signers, else 4; one more for each further stage | a hash stream | a kit of 1,716 bits ahead for each masked number; with fewer signers, a helper deposits 9.5 kB per nonce and about 3 kB per kit ([estimated](../../proofs/serac.md#6-rows-and-costs)); no identifiable abort | [proof](../../proofs/serac.md#3-the-protocol) |
| labels under a layer of keys ([Frazil](../test-hidden/frazil.md)) | under half | 3 | a hash stream | a kit of 1,207 bits ahead for each masked number; $`32T`$ B of labels and $`3{,}680/(T - f)`$ B of response ([estimated](../../proofs/frazil.md#6-rows-and-costs)); no identifiable abort | [proof](../../proofs/frazil.md#3-after-the-message) |
| labels on polynomials of degree $`2f`$ ([Moulin on a quorum](../test-hidden/moulin-quorum.md)) | under half | 3, after a poll | a hash stream | for each listed nonce, a kit of two masked numbers with 122 cells each ahead; then $`10(3m - 3f - 2) + 1`$ values of 34 bits among $`m`$ holders, and twice 3,904 or 64 B of response; false shares are named where they are decoded, false terms are not | [Lean](../../machine/quorum-65/lean/Moulin/Stmt.lean "Threshold.Moulin.secure"), as [read here](../../proofs/moulin-quorum.md#3-forgery) |
| garbled tables ([Frazil](../test-hidden/frazil.md#signing-in-three-rounds)) | under half | 2 | a hash stream | 10 to 14 kB ahead from each of $`f + 1`$ garblers; 25 kB more per signature than in three rounds at 17 of 25 ([estimated](../../proofs/frazil.md#6-rows-and-costs)); no identifiable abort | [proof](../../proofs/frazil.md#3-after-the-message) |
| cover (unaided Moulin) | all but one | 4 | a uniform vector | [7,040 B](../../specs/moulin-unaided.md#11-rounds-and-sizes); 1,287 products | [proof](../../proofs/moulin-unaided.md#73-the-bad-events) |
| helpers' cover (helped Moulin) | all signers but one, under half of the batch | 4 | a uniform vector, pads from a PRF | 7,040 B; helpers | [Lean](../../lean/MoulinHelped/Main.lean "MoulinHelped.simulation") on ideal pads, and [on bytes](../../lean/MoulinHelped/Main.lean "MoulinHelped.OnBytes.unforgeable") with the PRF as a random oracle |
| locks on seeds (unaided Moulin) | all but one | 3 | a hash stream | [under 1% of passes; locks grow with <i>T</i>](../../specs/moulin-unaided-three-rounds.md#1-the-two-sets) | [proof](../../proofs/moulin-unaided-three-rounds.md) |
| lock under a signer's own key ([helped Gyre](../test-opened/gyre-helped.md)) | all signers but one, under half of the helpers | 3 | an MLWE sample, a hash stream | eleven values per signer; helpers | [proof](../../proofs/gyre-helped.md) |
| lock (Graupel) | all but one | 3 | module-LWE, a hash stream | [2,011 B at <i>T</i> = 17](../../specs/graupel.md#14-message-sizes) | [proof](../../proofs/graupel.md#55-the-lock-games-8-9) |
| Beskar | under half | 3 | keys masked by the rejection bits | a table for each coefficient | cited |
| Triptych | all but one; all parties sign | 4 | a garbled accept label | a garbled test for each coefficient | cited |

**Table 1.** Rounds follow the message, and ours count agreement on it (for Gyre, an echo, in which signers compare their views, and three openings). Cited counts are the papers' own. Beskar's, as its paper describes it, includes a check that all parties hold the same message, and the table leaves open whether Triptych's does. Our sizes are computed unless the cell marks them measured or estimated. Each proof holds in the model that it states.

## Failure modes of masked release

The term *masked release* covers every construction above in which the parties never learn the verdict and send $`\mathbf{z}`$, or a short key to it, under a term that opens it only on a true pass. In the covers and the local product, the parties send $`\mathbf{z} + \mathbf{a}\delta`$. Locks on seeds, Graupel's lock and accept labels do the same with a short key. A masked release is secure provided that:

- the opening condition holds exactly on a true pass (for the covers and the local product, this is the condition that the check value $`\delta`$ is zero);
- its secrets, hereafter the *lock secrets*, remain hidden and correct. They comprise the MAC keys, for instance $`\Delta_v`$, $`\Delta_b`$ and $`\Delta_i`$; the multiplier $`\mathbf{a}`$; and, in Graupel, the LWE secret;
- each one-time mask and multiplier serves one attempt and one report. In helped Moulin an attempt named twice gave the key in 104 of 104 runs;<sup>[measured](../../code/calc/moulin/majority-online.py)</sup>
- all honest parties answer the same view, and the commitment $`\mathbf{w}`$ is bound as well, as discussed above and in the last section.

It can fail in four ways. A lock can fail open without detection, the two claims can cancel algebraically, reused keys can leak, and a closed release does not reveal why it stayed closed.

### Undetected failure of the lock secrets

If an attempt genuinely passes, then $`\delta = 0`$ and the mask $`\mathbf{a}\delta`$ is zero for any choice of lock secrets. It follows that valid signatures contain no information on those secrets, and a fault in them does not show in any signature. If a lock secret is zero or has leaked, the mask conceals nothing at all. The lock then fails open, like a cover, and the key becomes recoverable from rejected responses.<sup>[sketch](../../proofs/graupel-variants.md#the-lock-fails-open)</sup> In Graupel with 3 signers, making any one of the five lock secrets zero suffices to open the lock, and a single leaked secret, that of the lowest digit, uncovers three others in a chain, after 32, 45 and 36 accepted attempts, or after 59, 40 and 35 if that secret is zero. For 17 signers, the final step of the chain needed 24 accepted attempts of 48. After that, the key can be extracted from rejected responses in about $`2^{26}`$ attempts, or $`2^{25}`$ with the best false report. An attacker who holds only the public key needs about $`2^{27}`$.<sup>[measured](../../code/calc/security/attacks-graupel-cascade.py); [measured, scaled](../../code/calc/security/attacks-graupel-rejected.py)</sup>

Separate self-tests are only a partial safeguard. They have no means of detecting a leaked secret, or a fault on inputs they never encounter. In addition, a test on sums without MACs misses a zero secret in the presence of one corrupt party.<sup>[proof](../../proofs/graupel-variants.md#what-no-test-sees); [measured](../../code/calc/security/attacks-graupel-trial.py)</sup>

Corrupt parties are also able to probe a lock undetected. An illustration uses Glaze on samples, which checks coins in advance and proves some attempts along with their scores. If the key of its lock were a hash of the sums that test a proof, the corrupt parties' trials would reveal every secret digit that a verifier uses to check the proof. This would take eleven calls of $`2^{20}`$ trials each, or fewer, larger calls. After that, the lock would open on a false score. The attack works at full size, with one prover and one verifier, 20 columns and 11-bit digits. It works whether the lock is placed on all sums or only on the sum $`U_0`$.<sup>[measured](../../code/calc/security/attacks-glaze-covered-call.py)</sup> By the design's rule, the prover is identified at the first such call.

### Cancellation between the two claims

The check value combines the claim that the coordinator's report $`v'`$ equals the true opening $`v`$ with the claim that the accept bit $`b`$, evaluated at $`v'`$, is 1. These two terms must be kept from cancelling. Unaided Moulin's cover keeps them apart by giving the two claims different keys. The helpers' cover, which has one key for both, and the local product do so with a public generator $`Z`$ of an extension field.

If one key covers both claims and the factor $`Z`$ is absent, $`\delta`$ is a multiple of $`(v - v') + (b - 1)`$. A report $`v' = v - 1`$ sets the first bracket to 1. That cancels the $`b - 1 = -1`$ of a rejected attempt, and on a rejection $`\delta`$ comes out as zero. When tried, such a report opened 41 of 41 rejected responses in three-round majority Moulin and 42 of 42 in helped Moulin. With all rules applied, not one opened.<sup>[measured](../../code/calc/moulin/majority-online.py)</sup>

Another risk outside a field is that the mask can lose entropy. Graupel's $`v`$ is taken modulo $`P^4`$, with $`P = 769`$. If the coordinator shifts $`v'`$ by $`P^3`$, the error's product with any multiplier has only 769 possible values (9.59 bits), too few to hide much.<sup>[computed](../../code/calc/security/attacks-graupel-cascade.py)</sup> That is why Graupel's lock has a secret for each base-<i>P</i> digit. [Laur and Lipmaa, 2007](https://eprint.iacr.org/2005/378) (section 4) took up the same gap for composite orders.

### Reuse of lock secrets

One [form of Moulin](../test-hidden/moulin-steps.md) keeps long-term MAC keys. With no dealer, a corrupt party can use one key at set-up and another in a batch, and the tags end up combining the signing key with [two different multipliers](patterns.md#5-one-secret-under-two-multipliers). Each attempt leaves the corrupt party with six linear equations in the 1,280 coefficients of the key, and it recovers the key after around 214 attempts.<sup>[measured](../../code/calc/security/attacks-gyre-unlinked-mac-keys.py)</sup>

[Three-round majority Moulin](../test-hidden/moulin-majority-three-rounds.md#tracing-failed-attempts) would run into a comparable problem if it traced failures, which is why it opens no key of a mask. Suppose that it traced a spoiled attempt by opening the keys of that attempt's masks, and that one such key also masked the round's other attempts. A coordinator who falsely declares an attempt spoiled can in this way unmask a rejected response of that round.<sup>[sketch](../../proofs/moulin-majority-sketches.md#three-online-rounds)</sup> The last step was tried on toy fields. On top of the points of the corrupt signers, one term of round 3 whose pad opens was enough to learn a rejected response, in 3 runs out of 3.<sup>[measured](../../code/calc/moulin/majority-three-traps.py)</sup>

### Distinguishing rejection from a false report

If a masked release does not open, all that either a rejection or a false report leaves is noise. [Accept labels](#accept-labels) tell the two apart, since only a true rejection opens $`K_i`$. In tracked Moulin a true rejection can be recognised, since the hash of $`K_i`$ was fixed in advance. Frazil fixes no such hash. Its coordinator tries the opened keys as accept keys, and if the response is not short it takes them as reject keys, which open the messages of the next attempt. Graupel can get the same property from a [second lock](../test-hidden/graupel-cheaters.md) that opens on a true rejection.

No masked release checks $`\mathbf{z}`$ directly. A false share of $`\mathbf{z}`$, however, makes the signature invalid. In three-round majority Moulin a false term changed $`\mathbf{z}`$ in 55 of 55 runs, in helped Moulin a false share changed it in 39 of 39, and the stock verifier rejected all of them.<sup>[measured](../../code/calc/moulin/majority-online.py)</sup> [Identifying the sender](cheaters.md) is another matter.

## Other release conditions, and the effect on the proof

The release condition can be something other than the verdict. A coordinator can also show different honest signers different views. *Masks keyed on the whole request* counter this. Since each pair of signers derives its mask from the signer set, the message and the transcript, the masks cancel only among signers that hold the same view ([Espitau et al., 2024](https://eprint.iacr.org/2024/496), section 2.1; [Katsumata et al., 2024](https://eprint.iacr.org/2024/1033), section 3.2). If the masks do not depend on the replies, two replies on $`v`$ open 40 of 40 rejected responses in three-round majority Moulin and 46 of 47 in helped Moulin; under the rule they open none.<sup>[measured](../../code/calc/moulin/majority-online.py)</sup> Unaided and helped Moulin replace an echo round, in which signers compare their views, with such masks.

On a blockchain, consensus can supply the conditions:

- the last round can [wait for finality](../chain/group-key-on-a-chain.md);
- Frazil's earlier steps can [travel inside the votes of a view](../chain/frazil-votes.md);
- [a lock on each share](../../proofs/quorum-lock.md) can open when $`N - f`$ of the $`N`$ validators agree.

Hiding the verdict also helps the security proof. Typical proofs program the hash at the moment the commitment $`\mathbf{w}`$ is opened. Because a forgery at a programmed point is of no use to the reduction, the message must be counted as signed from that moment.

The reduction, however, has no need to program the hash where an attempt fails. An attempt that is never released carries an *unseen accept coin*, in the sense that no party has seen whether it passed. If attempts pass with probability at most $`p`$, a forger who reuses the hash point of such an attempt finds that point unprogrammed with probability about $`1 - p`$ or more, and in that event the reduction can use the forgery.

This lets the proof count the message as signed only at the release (in Frazil and unaided Moulin, once all honest signers have sent the release round, whether or not the attempt passed), and the bound weakens by a factor of approximately $`1/(1-p)`$:

- Graupel loses 1.2 bits;<sup>[proof](../../proofs/graupel.md#57-rejection-and-the-last-step-games-12-13)</sup>
- Frazil with late approval loses 1.28 bits on top of its base loss, so 2.0 bits in all for one key at an advantage of $`2^{-128}`$;<sup>[proof](../../proofs/one-round-on-seeds.md#1-approval-at-the-last-message)</sup>
- unaided Moulin loses 1.35 bits, both as specified and in a variant with late approval, which is not built;<sup>[proof](../../proofs/moulin-unaided.md#8-approval-at-the-last-round)</sup>
- Rime loses at most 1.5 bits on the SelfTargetMSIS term alone.<sup>[proof](../../proofs/rime.md#1-the-result)</sup>

Revealing the verdict first gives up this gain. In Rime with accept bits first, the verdict is public: before it responds, each signer announces which attempts it accepts. The main proof of that variant counts an attempt as signed as soon as all honest bits are set. Counting responses instead, a proof guesses which attempts stay unanswered and loses 66 to 67 bits on SelfTargetMSIS at $`2^{64}`$ sessions.<sup>[proof](../../proofs/rime-answered.md#1-wins-and-theorems)</sup>

*Credit.* The published scheme *Quorus* ([2026](https://eprint.iacr.org/2025/1163), sections 3.1 and 3.2) contains a related form of the unseen accept coin. Quorus takes a message to be signed only when an attempt releases $`\mathbf{z}`$, and on rejected attempts its proof does not program the hash. [Note 000010](../../../000010-single-framework/README.md) states conditional release as an abstract variant and proves it in Lean for one-time slots on a fixed set of $`2f+1`$ parties, with values and claims in one finite field ([section 6](../../../000010-single-framework/writeup/06-layers-variants.tex)). Claims in a second field and MACs in place of an honest majority are outside that statement, so both forms of Moulin retain proofs of their own.

These pages give more detail: [the cover](../test-hidden/cover.md), [the lock](../test-hidden/graupel-lock.md), [helped Moulin](../test-hidden/moulin-helped.md), [tracked Moulin](../test-hidden/moulin-tracked.md) (an open problem), [Gyre's reduction](../test-opened/gyre-reduction.md) and [the main lower bounds](../walls/walls.md).
