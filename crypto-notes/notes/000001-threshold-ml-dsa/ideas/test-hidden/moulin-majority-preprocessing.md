# Honest-majority preprocessing for majority Moulin

Below we describe how [majority Moulin](moulin-majority.md) prepares its signing attempts in batches before signing begins. The preprocessing computes millions of secret multiplications, each costing a dealer slightly less than two field elements, and is actively secure against corrupt parties and a corrupt coordinator. It opens values before any check is made, and what follows explains why that is safe.

An *attempt* is one nonce used with one challenge. Each attempt needs 72,329 multiplications, meaning products of two shared values computed without any party learning them. A batch of 32 attempts needs 2.3 million. Up to $`f = \lfloor (T-1)/2 \rfloor`$ parties and the coordinator may deviate in any of them. Every multiplication is computed with a protocol that performs no tests and is secure against passive adversaries only. Everything is verified together in a single check when the batch ends.

Most of the multiplications produce *signs*, random values $`\pm 1`$. The nonce is assembled [from random signs](nonce-from-signs.md): it has 2,816 coefficients and uses 22 signs per coefficient. A further 764 bits supply the noise and the mask of the [single-scalar test](one-scalar-test.md), the Gaussian test applied to one number to decide whether a response may be released. Altogether, an attempt consumes 62,716 signs.<sup>[computed](../../code/calc/moulin/majority-costs.py), with the count of multiplications</sup>

The cost is kept low by the following three techniques:

- Each dealer sends less than one element per random shared value, since every pair of parties already shares a key.
- Per multiplication, the cost to each party is one opened element, and values are opened before any check is made.
- A final check reduces all the multiplications of a batch to a single one.

Opening before checking is the approach taken by [Goyal and Song, 2020](https://eprint.iacr.org/2020/134) (section 2.2, following Genkin et al.), in which every value opened before the check carries a mask. This protocol additionally opens some values without masking them. Doing so is safe because a batch has no inputs. It draws on fresh randomness and on no secret. The key is introduced only after the [commit point](moulin-majority.md#preprocessing). In that round each party erases all of the batch's secrets apart from its outputs (the shares that signing will use) and confirms the transcript. Consequently, a batch that fails before this point may leak all of its randomness, and privacy has to be proved only for batches that pass.

## Notation

Values are Shamir shares of degree $`f`$ modulo a 44-bit prime $`P`$. In what follows, a *field element* means one value modulo $`P`$. The nonce is constructed modulo $`P`$ and afterwards [rounded to ML-DSA's modulus <i>q</i>](moulin-majority.md), and roughly one value out of fourteen is kept modulo $`q`$. Honest parties add a random *dither* when rounding. A shared value is written in brackets, and $`x^{(i)}`$ denotes party $`i`$'s share of $`[x]`$. A list of shares is called *consistent* when all of them lie on a common polynomial of degree $`f`$.

## Dealing random shares

The multiplications are carried out by $`2f + 1`$ parties, called the *dealers*. For 17 of 25, $`f = 8`$, which makes 17 parties dealers. A dealer here is a signing party that deals shares of random values, rather than a trusted dealer of the key. Since at most $`f`$ dealers are corrupt, at least $`f + 1`$ are honest. All the arguments below depend on this honest majority.

Every pair of parties shares a long-term [pairwise key](moulin-unaided.md) obtained from ML-KEM. In every batch, the two derive a *batch key* from that key together with fresh nonces from all parties. The batch key is expanded by a PRF into as many shared random outputs as the batch requires.

Each dealer's random polynomial is fixed by PRF outputs. For example, with $`f = 1`$ and three dealers, party 1 sets the value of its line at 2 to the output it shares with party 2, and its value at 3 to the output it shares with party 3. These two points determine the line, so the dealer sends nothing. More generally, a polynomial of degree $`f`$ is determined by $`f + 1`$ PRF outputs, and the dealer sends shares to the remaining $`f - 1`$ dealers, encrypted under the same keys. [ATLAS, 2021](https://eprint.iacr.org/2021/833) (section 2.4) uses this way of seeding $`f`$ shares and attributes the technique to earlier work.

Since each dealer knows its own polynomial $`p_i`$, the parties combine the polynomials. From the adversary's view, the $`f + 1`$ sums $`\sum_i i^h p_i`$ for $`h = 0, \dots, f`$ are uniform and independent. This holds because $`f + 1`$ dealers are honest and a Vandermonde matrix is invertible when restricted to any $`f + 1`$ columns ([Damgård and Nielsen, 2007](https://www.iacr.org/archive/crypto2007/46220565/46220565.pdf), section 3.1). With $`f - 1`$ elements sent for every $`f + 1`$ outputs, a dealer spends $`(f-1)/(f+1)`$ elements on each random shared value.

Degrees are not tested at this stage. Next comes an *echo*, a round where every party sends each peer a MAC tag on the hash of the transcript. The echo establishes that all honest parties hold their shares before any *coin*, a shared random value that a later check reads, is opened.

## Multiplication

Because the local products $`x^{(i)}y^{(i)}`$ lie on a polynomial of degree $`2f`$, weighting them with the Lagrange coefficients $`L_i`$ gives additive shares of $`xy`$. The product is masked by a random value $`[\hat{z}]`$, which the dealers have dealt at degree $`f`$ as described above. Each dealer subtracts its share of $`[\hat{z}]`$, adds a *pad* (a PRF output computed from its batch keys) and sends the result as one field element. Since the pads of all dealers add up to zero, the coordinator obtains the following sum and learns nothing beyond it:

```math
\sum_i \Big( L_i \big( x^{(i)} y^{(i)} - \hat{z}^{(i)} \big) + \mathsf{pad}^{(i)} \Big) = xy - \hat{z} .
```

Once the coordinator has sent the sum to all parties, $`[\hat{z}] + (xy - \hat{z})`$ is a sharing of $`xy`$ at degree $`f`$. The protocol follows the multiplication of Damgård and Nielsen (section 3.3) but replaces its second sharing of the mask at degree $`2f`$ with pads. Inner products, however long, also open just one element. A dealer spends $`1 + (f-1)/(f+1)`$ elements on a multiplication, with the dealing of its mask included. At $`f = 8`$ that is 1.78, and for any $`f`$ it stays below two. Dealing a value that all $`m`$ parties of a run keep costs $`(m-f-2)/(f+1)`$, which is larger once $`m \gt 2f + 1`$, as in key generation at 17 of 25.

Generating a sign costs as much as a multiplication, and a dealt random $`[a]`$ takes over the role of the mask. After opening $`a^2`$, the parties divide $`[a]`$ by a public square root. The quotient is $`\pm 1`$, each value with probability one half ([Damgård et al., 2005](https://eprint.iacr.org/2005/140), section 4). Should $`a = 0`$, the batch is aborted without any party being blamed. Since a batch of 32 draws approximately two million signs from a 44-bit field, such an abort is expected around once in $`2^{23}`$ batches.

The same approach with cubes yields a [trit for the key](nonce-from-signs.md), uniform over $`\lbrace -1, 0, 1 \rbrace`$. Because $`P - 1`$ is divisible by 3, opening $`a^3`$ leaves three possible values of $`a`$. A linear map applied to $`[a]`$ and $`[a^2]`$ produces shares of a trit that tells which of the three $`a`$ is.

Numbers are built from bits, and bits from signs. Because the mask $`r`$ of the single-scalar test needs to be uniform modulo $`P`$, an attempt forms two candidates from 44 random bits apiece. A comparison on the shared bits of each candidate outputs a bit that says whether that candidate is below $`P`$. That bit is opened, and the mask is taken to be the first candidate below $`P`$. The attempt is discarded if neither is below $`P`$, which is the case in 0.4% of attempts.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>

All values opened up to this point are of the form $`\sum_j x_j y_j + x_0`$ in shared values. Such an expression will be called a *relation*, and each party writes it to its log together with the opened value.

A corrupt party can deviate in three ways:

- Adding an error to a sum, the additive attack of [Genkin et al., 2014](https://eprint.iacr.org/2015/154).
- Dealing shares that do not lie on any polynomial of degree $`f`$.
- When acting as coordinator, sending different parties different sums.

Deviating as coordinator breaks the transcript hash that every party tags in the echo. The other two deviations are fixed before the coins of the check are opened. Moulin's [lattice preprocessing engine](preprocessing-engine.md) with ring-LWE multiplication follows the same order and carries out its multiplications with ring-LWE ciphertexts.

## The batch check

In SPDZ ([Damgård et al., 2012](https://eprint.iacr.org/2011/535)), a MAC stops corrupt parties from changing a shared value, and all openings are tested by one MAC check at the end. Here the Reed-Solomon code stands in for the MAC, in that the shares of the $`f + 1`$ honest dealers already determine each value. The *batch check* therefore tests whether each relation holds of the values so determined and whether all dealt shares are consistent.

Relations are handled by the test of Goyal and Song (Protocols 6 to 9). In common with other tests of its sort, it merges many claims into [a random linear combination, drawn after the values are fixed](preprocessing-engine.md). A coin taking one of $`2^{44}`$ values would hit one of millions of bad ones too often. Coins are drawn instead from the extension field with $`P^8 \approx 2^{351}`$ elements. Such a coin is a list of eight values modulo $`P`$. Its entries are shared at degree $`f`$ like any other value and opened as shares that must be consistent.

A first coin $`\gamma`$ gives relation number $`\iota`$ the weight $`\gamma^\iota`$. In the weighted sum the relations become one claim $`\langle \vec{\mathsf{x}}, \vec{\mathsf{y}} \rangle = \mathsf{z}`$ on shared vectors with 2.3 million entries. The sum is false whenever any relation is, unless $`\gamma`$ is one of at most $`2^{22}`$ roots.

A *fold* makes the claim smaller. A small case is a claim on two products, $`x_1y_1 + x_2y_2 = \mathsf{z}`$. Here $`\mathsf{X}`$ is the line taking the values $`x_1, x_2`$ at the points 1 and 2, and $`\mathsf{Y}`$ is the line for $`y_1, y_2`$. If the claim is true, the parabola $`\mathsf{H} = \mathsf{X}\mathsf{Y}`$ satisfies $`\mathsf{H}(1) + \mathsf{H}(2) = \mathsf{z}`$. The dealers compute shares of its values at 2 and 3 as unchecked products. At the point 1 they put $`\mathsf{z}`$ minus the value at 2, and they interpolate through the three points. Even for a false claim the result's values at 1 and 2 sum to $`\mathsf{z}`$, unlike those of $`\mathsf{H}`$. The two polynomials must then differ, and they agree on at most two points. At a random point, the claim that $`\mathsf{X}\mathsf{Y}`$ equals the result is a claim on one product, and almost surely a false one.

The fold actually used is wider. Both vectors are cut into 2,048 pieces of 1,131 entries, to be read as the values of vector polynomials $`\vec{\mathsf{X}}, \vec{\mathsf{Y}}`$ at 2,048 fixed points. In this form the claim is that $`\mathsf{H} = \langle \vec{\mathsf{X}}, \vec{\mathsf{Y}} \rangle`$, a polynomial of degree 4,094, has sum $`\mathsf{z}`$ over these points. The dealers compute shares of $`\mathsf{H}`$ at enough points to interpolate it. All but one of these values are unchecked inner products, the exception being a value that the claimed sum $`\mathsf{z}`$ determines. At a fresh coin $`\gamma'`$, the claim shortens to $`\langle \vec{\mathsf{X}}(\gamma'), \vec{\mathsf{Y}}(\gamma') \rangle = \mathsf{H}(\gamma')`$. A second fold, at a coin $`\gamma''`$, reduces it to one product.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-fold-dark.svg">
  <img src="../../figures/moulin-majority-fold.svg" width="640" alt="A claim on 2.3 million products is cut into 2,048 pieces and evaluated at a random point, which leaves 1,131 products. A second fold leaves one product, which opens. A false claim makes two polynomials differ, and they agree at few points.">
</picture>

*Figure 1. Two folds take a batch of 32 attempts down to one product. For a false claim, the interpolated polynomial differs from the correct one no matter what the corrupt parties send, and at a random point the two almost surely disagree.*

One random pair goes into the second fold as a mask, so that the last three values (the two factors of the one product and its claimed value) can be opened as shares that must be consistent. In the same round, each party opens masked random combinations of the shares dealt to it. Over the values that all parties receive it opens a combination in each field, and a dealer opens one more over the values modulo $`P`$ that only dealers receive. These openings must be consistent too (the test of Lindell and Nof, as in [Furukawa and Lindell, 2019](https://eprint.iacr.org/2019/658), section 4.1). The check for shares modulo $`q`$ works the same way, with coins drawn from the field with $`q^{16}`$ elements.

In a key generation or a batch of up to 32 attempts, a false relation or a share off its polynomial passes with probability at most $`2^{-329}`$ times the number of honest parties in the run, for any sums the coordinator returns, over ideal channels and against static corruption.<sup>[Lean](../../lean/MoulinMajority/Main.lean#L24 "MoulinMajority.check_sound, programs_fit")</sup> The check spans six rounds, and its communication, including the dealing of its masks, is about two per cent of the bytes of a batch of 32.

### Adaptive corruption and the size of the extension field

A field of $`P^4`$ elements would be adequate against static corruption, at $`2^{-153}`$.<sup>[computed](../../code/calc/moulin/majority-bounds.py)</sup> The larger field is needed against an adversary that chooses whom to corrupt as the run proceeds. The encrypted shares that dealers send when a coin is dealt are relayed by the coordinator. No tag protects them and no degree test has been run yet; nothing stops the coordinator from adding errors to them. After such errors, no polynomial of degree $`f`$ passes through all $`2f + 1`$ shares of the coin, and each choice of $`f + 1`$ dealers interpolates to a different coin. The coordinator has read every one of these shares by the time it replies. If some set's coin would let the false sums through, the adversary corrupts the remaining $`f`$ dealers and relocates their shares onto that set's polynomial. The list is then consistent.

In this way the adversary gets as many chances as there are sets. For $`P^4`$ elements this brings its probability of success to at least $`2^{-140}`$ at 17 of 25 and $`2^{-73.1}`$ at 86 of 128,<sup>[computed](../../security/adaptive-attacks-majority.md#2-choice-of-the-batch-check-coin-by-the-surviving-honest-set)</sup> and for $`P^8`$ it is below $`2^{-200}`$ at all sizes.<sup>[proof](../../proofs/adaptive-moulin-majority.md)</sup> [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536) (Theorem 5.1) and [Groth and Shoup, 2023](https://eprint.iacr.org/2023/1175) (Remark 5.2) run into the same loss, and both answer it with longer coins.

In unaided Moulin, the batch check gives way to the [final check](preprocessing-engine.md). There, one three-move lattice proof shows both that the summed secrets and noises are short and that every opened value is correct. The fold is akin to the recursion in [Boneh et al., 2019](https://eprint.iacr.org/2019/188) (section 5.1), where the input is known to one party. Here the proof is computed on shares, by the dealers.

## Privacy of values opened before the check

The argument is by resampling. The game is cut off when the first honest party gets past the commit point, the step at which it erases the batch's secrets and confirms the transcript. The batch's secrets are then replaced with fresh ones, and it is shown that nothing in the adversary's view changes.

1. The party holds a tag on one transcript hash from each honest party. Every honest party must therefore have seen the same sums, and none has released its keys.
2. The check passed, so up to $`2^{-329}`$ the honest shares are consistent and the shared secrets satisfy every relation.
3. Fresh secrets are drawn uniformly among all those that agree with every opened value. A square is invariant under $`a \mapsto -a`$, and a cube under multiplication by a cube root of unity. The mask $`[\hat{z}]`$ attached to each product absorbs the change. The opened bits on the candidates for the mask $`r`$ are likewise unchanged, so the candidate in use gets a fresh draw below $`P`$. The new secrets therefore follow exactly the distribution that the circuit specifies. Resampling extends to the dither that the $`f + 1`$ honest parties add when they [round a mask to <i>q</i>](moulin-majority.md).
4. The secrets are moved along polynomials that vanish at the corrupt parties (Figure 2). The $`f + 1`$ honest dealers propagate the change via the inverse of their Vandermonde matrix. PRF outputs between honest parties are the only values the change affects. The pads are among these outputs, and they absorb the change in the honest parties' messages.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-redraw-dark.svg">
  <img src="../../figures/moulin-majority-redraw.svg" width="640" alt="Five parties share a secret on a parabola, and two are corrupt. Adding a parabola that vanishes at the corrupt points moves the secret and the honest shares. The pads between honest parties move back, so every message stays the same.">
</picture>

*Figure 2. When $`f = 2`$, any value of a secret agrees with the same two corrupt shares. The opened sum does not change, so the changes in the honest parties' terms add up to zero, and pads between honest parties can cancel those changes.*

This justifies replacing the preprocessing with an ideal one, which deals fresh, correct shares modulo $`P`$ and reports what each rounding to $`q`$ drops. It does not stop corrupt parties from adding an error of their choosing to the nonce rounded to $`q`$, and the only limit on that error is [an audit](moulin-majority-identify.md) by an honest coordinator.

Against static corruption and without rewinding, this step loses $`2^{-329}`$ for each honest party in each run.<sup>[Lean](../../lean/MoulinMajority/Main.lean#L23 "MoulinMajority.early_openings")</sup> The bound assumes ideal channels, where PRF outputs, tags and hashes are ideal; real ones add [further terms](../../proofs/moulin-majority.md#6-the-byte-level-bound-and-quantum-queries), chiefly ML-KEM's. Lean proves this for the circuit of a batch and for that of key generation, the cubes from which key generation draws FIPS 204's key being part of the second.

For unaided Moulin, the [engine theorem](preprocessing-engine.md) takes the same form: its ideal preprocessing leaks until the final check and then resamples one honest party's shares. For this, ring-LWE and module-LWE are needed.

The step that fails without pads is the last one, in which the pads absorb the change. A coordinator that saw individual shares, in excess of the number that determines their polynomial, could predict some messages from the others. It could then send different sums to two groups in one round and, in the following round and before any echo, read honest shares off the messages that contradict the prediction ([Goyal, Liu and Song, 2019](https://eprint.iacr.org/2019/646), section 2).<sup>[measured](../../code/calc/moulin/majority-engine.py "5 of 5 runs with bare shares from six parties at f = 2; 0 of 5 under pads")</sup> In this protocol a batch attacked this way fails at the next echo, and the key is never used with it. Even a batch that passes would, however, be compromised by individual terms. From the terms of an opened square, the square $`a(X)^2`$ of the sharing polynomial of $`[a]`$ can be read off, and one corrupt share then resolves the sign. Under pads, all the coordinator sees is the sum. [Packed Moulin](moulin-packed.md) runs the identical steps of the signs as one, and must rule out this attack with an additional measure.

## Key generation

For key generation, all $`N`$ parties run a different circuit. It samples $`\mathbf{s}`$ from trits and computes its autocorrelation $`\Gamma`$, the key's product with itself, which the single-scalar test requires. The [key test](one-scalar-test.md) imposes two upper bounds on $`\Gamma`$; two shared bits record whether they are met.

The response also requires $`\mathbf{s}_1`$ modulo $`q`$ exactly, so the commit point is followed by a [share conversion](moulin-keys.md). Each party samples a vector of wide integers as a mask, and the sum $`\mathsf{wm}`$ of these masks is known to no one. In addition, a uniform value $`[\hat{\mathbf{s}}_q]`$ has been dealt modulo $`q`$. Under pads, the parties open one sum modulo the 44-bit prime $`P`$ and another modulo $`q`$. The final step is done locally:

```math
\mathbf{d} = (\mathbf{s}_1 - \mathsf{wm}) \bmod^{\pm} P, \qquad \mathbf{d}_q = (\mathsf{wm} - \hat{\mathbf{s}}_q) \bmod q, \qquad [\mathbf{s}_1]_q = [\hat{\mathbf{s}}_q] + \mathbf{d} + \mathbf{d}_q .
```

Because the integers are sufficiently narrow, $`\mathbf{s}_1 - \mathsf{wm}`$ almost never wraps modulo $`P`$. As a result, $`\mathbf{d}`$ is a true integer difference that can be reduced modulo $`q`$. At the same time, the integers are wide enough to hide $`\mathbf{s}_1`$ apart from a small leakage, and the proof takes that leakage into account.

The two padded sums are opened after the check, yet a corrupt party is not compelled to use identical integers in the two fields. If it used different ones, the shares modulo $`q`$ would be shifted by a vector that only the adversary knows,<sup>[measured](../../code/calc/moulin/majority-engine.py "with no test the shifted shares are stored in 5 of 5 runs, and with the coin open early they pass the test in 5 of 5; 0 of 5 under the rules")</sup> and signing under the key would then require the adversary's cooperation. For this reason a further test follows the two sums. It starts by opening a coin, which stays closed until the sums are fixed. The coin determines $`\mathbf{A}`$, which prevents the secret from being adapted to the matrix, and it also determines the weights of 21 random sums comparing the two sharings. Every sum is opened in both fields under a separate random mask, called a *blind*, that has passed through the same conversion. Once the public differences are removed from both values, an honest execution yields one and the same integer on both sides, except in the rare case that a sum wraps modulo $`P`$. The comparison is made modulo $`q`$.

Each weight takes one of 256 small integer values. Because the sum modulo $`P`$ may or may not wrap, a shift can pass a given sum for at most two values of its weight. It therefore survives all 21 with probability roughly $`(2/256)^{21} = 2^{-147}`$.

To conclude, the parties simultaneously open the sums, the two key-test bits and $`\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. This vector is computed modulo $`P`$, and modulo $`P`$ it reveals more than its residue $`\mathbf{t}`$ modulo $`q`$. To hide the quotient, a random multiple of $`q`$ is added. Around 3 runs in 100 have to restart because the masked vector falls outside its range, and around 1 in 100 because the key fails its test.<sup>[computed](../../code/calc/moulin/keys.py)</sup>

Whenever an honest party reports a key, the honest parties all hold shares of a single key that passes its test. Assuming ideal channels and static corruption, the failure probability is at most $`2^{-329}`$ per honest party per run, plus $`2^{-146}`$ per key generation.<sup>[Lean](../../lean/MoulinMajority/Main.lean#L21 "MoulinMajority.key_consistent")</sup>

## Resharing

Resharing needs no multiplication. At least $`T`$ old parties deal a random mask to every party of the new committee, shared at the degree of that committee. Each old party knows the part of the mask that it dealt, which allows the old parties, jointly, to open the key minus the mask, as a batch does when it loads the key. Each new share equals the corresponding share of the mask plus the public difference.

One test secures the transfer against false shares and a false difference. Each committee holds a blind, and the key minus the mask is opened along with the difference of the two blinds. A coin is opened next. Under its blind, each committee lists its shares of one random combination, the old parties over the key and the new ones over the mask. Both lists have to be consistent, and subtracting the new value from the old has to give the same combination of the opened differences. The coins are drawn from fields with $`P^{16}`$ and $`q^{32}`$ elements. These fields have twice the degrees used in the batch check, because both committees give the adversary a choice of sets. With ideal pairwise keys a false transfer then passes with probability at most $`2^{-436}`$ at all sizes up to 128 parties.<sup>[proof](../../proofs/adaptive-moulin-majority.md#4-the-check)</sup> In the sense of [Desmedt and Jajodia, 1997](https://csis.gmu.edu/jajodia/desmedt25-7-1997.pdf), resharing is a redistribution of shares, and it has seven rounds.

## Cost

For 17 of 25, where $`f = 8`$, the cost of a sign to each of the 17 dealers is $`1 + 7/9`$ elements modulo $`P`$: one element for the opened square $`a^2`$ and $`(f-1)/(f+1)`$ for dealing the random $`[a]`$. Over a batch of 32 attempts a dealer's cost adds up to 23.8 MB in 19 rounds, about 0.74 MB per attempt. Under [FIPS 204's key](nonce-from-signs.md) an attempt ends in a signature with probability 0.58, and a batch averages 18.6 signatures. Divided among them, with the online phase counted, a signature costs 1.30 MB.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> No public-key operation appears in the preprocessing, which tolerates $`f = \lfloor (T-1)/2 \rfloor`$ corrupt parties, and the mechanism that computes the signature relies on the standards without further assumptions. The table gives the split of the bytes.

| Part | Share of the bytes sent |
|-|-|
| opened squares of signs | 46% |
| dealing the values for signs | 36% |
| all other products, their masks and the masks of the check | 9% |
| masks and messages for the rounding to $`q`$ | 7% |
| the messages of the check | 1% |
| the online phase, tags and the rest | 1% |

Its numbers apply to a dealer at 17 of 25 and to any signature after the first, with batches of 32, and are computed from the message formats. Key generation, at 0.68 MB in 28 rounds, is charged to the first signature as well. Resharing costs 0.1 MB.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>

## Limitations

- A PRF output must never be used twice. No test notices a reused pad or mask, and a batch key that repeats ties a disclosed batch to a live one. The [sealed layer](moulin-majority.md#limits) of Majority Moulin defends against a repeated source of randomness or a copied process. It protects only while every run on the key uses it and each run includes an honest party that is neither repeated nor copied, and in a batch that party has to be a signer.
- A batch can be used only while all of its parties continue to answer, through to its last attempt.
- Unless the old parties erase, resharing revokes nothing. The key can still be computed from any $`f + 1`$ old shares, and equally from old ML-KEM keys together with recorded traffic. A party therefore [retires a committee](../../specs/moulin-majority.md#11-resharing) only on a signed record of a newer sharing, and then it ends its runs in that committee and erases its keys first and its share afterwards.<sup>[proof](../../proofs/moulin-majority-erasure.md#2-the-theorem)</sup>
- Unequal implementations make resharing leak. By design the blinds of the two lists cancel, their difference being public. When the weights that old and new parties derive from the coin disagree, every failed run reveals one equation in the key over each extension field, even if no party is corrupt. That makes up to 16 linear equations modulo $`P`$ and 32 modulo $`q`$, with more from every retry.<sup>[proof](../../proofs/moulin-majority-sketches.md#faults-and-unequal-implementations)</sup> Binding the weights with an echo would lessen the exposure but add one more round.
- Neither key generation nor resharing identifies a cheater. A batch that fails before its commit point can be disclosed, since its secrets are discarded. Past the commit point, a key generation's secrets are the key. A party that observes a failure has no means of knowing that the others have not finished: the coordinator may have lied to that party only. In a resharing, only the dealt mask hides the key. Neither run, then, discloses anything, and one corrupt party can block either. Up to its commit point a key generation could still be traced, in the same manner as a failed batch is [replayed](moulin-majority-identify.md).
- A corrupt party can select among keys or prevent a key from moving. By aborting after $`\mathbf{t}`$ is opened it can select among keys, and the bound then loses a factor equal to the number of key generations. It can also use false tags in the last echo to block the signed record of the new sharing. The shares still sign, but the old ones remain, and no key can move to a new committee without such a record.
- The check is algebraic and does not reach the rounding from $`P`$ to $`q`$; that rounding has [its own audit](moulin-majority-identify.md).

## Related work

Each component is published. We prove their composition anew here, because our shares come from PRF outputs, our sums pass through one untrusted relay under pads, some values are opened with no mask, and failed batches are disclosed. With fewer than a third of the parties corrupt, Furukawa and Lindell (section 4.2) check a circuit through one random combination. Signs account for four fifths of the bytes and all run identical steps, and that is where [packing](moulin-packed.md) applies. Except for nonces and tags, dither seeds, batch keys and replies determine every message before the commit point, and this is what allows a coordinator to [replay a failed batch](moulin-majority-identify.md). A [form for changing committees](../chain/moulin-majority-ahead.md) brings such disclosure to key generation and resharing.

Details are in the [specification](../../specs/moulin-majority.md), the [proof and Lean statements](../../proofs/moulin-majority.md), the [code](../../code/moulin/majority) and the [benchmarks](../../benchmarks).
