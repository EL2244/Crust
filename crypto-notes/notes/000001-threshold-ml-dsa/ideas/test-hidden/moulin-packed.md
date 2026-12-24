# Packed Moulin

Packed Moulin is a variant of [majority Moulin](moulin-majority.md) in which packed secret sharing lets the parties beyond the threshold share the preprocessing, so that the cost to each party decreases with the size of the committee. It starts from the [honest-majority preprocessing](moulin-majority-preprocessing.md) of majority Moulin.

Majority Moulin signs inside one shared circuit whose rejection test is kept secret. The parties evaluate that circuit via a coordinator, under an honest majority. At 17 of 25, each of the 17 signers sends 1.30 MB per signature, and the 8 parties not signing have no work. Four fifths of that traffic is spent on secret [random signs](nonce-from-signs.md), values $`\pm 1`$ unknown to any of the parties. With the nonce assembled from these signs at 22 to a coefficient, tens of thousands of them go through the same steps in parallel. Packed Moulin packs several signs into one polynomial, so that each element sent does the work of several. Parties that would otherwise sit idle take up the added load. The result at 17 of 25 is 363 kB per signature from each party, and less in larger groups. On the protocol side, each opening now carries a full-degree mask, which also unpacks results and mixes them across slots. The coordinator replies in packed shares, and each sign is represented by a shared value and a shared inverse root.

| | Packed Moulin |
|-|-|
| Setting | $`T`$ of $`N \le 128`$; $`f = \lfloor (T-1)/2 \rfloor \ge 3`$ corrupt parties among all $`N`$, static or adaptive, and the coordinator; at least $`2f + 3`$ parties answer |
| Verifier | unmodified FIPS 204 at ML-DSA-65, one long-term key |
| Signature distribution | as in majority Moulin: unforgeability of unmodified ML-DSA-65 (the standard itself, through a lemma on $`\mathbf{t}_0`$), or its MLWE and SelfTargetMSIS instances (ML-DSA-65's lattice problems);<sup>[Lean](../../proofs/moulin-majority.md#4-the-reduction-for-one-key)</sup> hashes as [random oracles](../methods/quantum.md) that answer in superposition |
| Preprocessing mechanism | ML-KEM and SHA-3 (the standards themselves) |
| Rounds | 20 before the message per batch; 6 after it per attempt; 9.6 per signature |
| Bytes per signature | 698 kB at 7 of 10, 363 kB at 17 of 25, 187 kB at 67 of 100<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> |
| After misbehaviour; state | as in majority Moulin, whose [layer against reset and cloned parties](moulin-majority.md#limits) is counted in the bytes; after misbehaviour the packing factor can fall ([below](#excluded-parties-and-other-limits)) |

An *attempt* pairs one nonce with one challenge. In a model with the standard key, an attempt ends in a signature with probability $`p = 0.58`$, and all costs quoted per signature assume this rate.<sup>[computed](../../code/calc/moulin/majority-rate.py)</sup>

A Lean proof bounds forgery and key recovery in a model with FIPS 204's key, assuming static corruption and ideal channels and leaving aside the layer against reset and cloned parties.<sup>[Lean](../../lean/MoulinMajority/Main.lean#L18 "MoulinMajority.secret")</sup> A [paper proof](../../proofs/adaptive-moulin-majority.md), [also in Lean](../../lean/MoulinMajority/Adaptive/Main.lean#L7 "MoulinMajority.Adaptive.secret"), extends the bounds to adaptive corruption, and [another](../../proofs/resets-moulin-majority.md), partly in Lean, treats that layer. The [code](../../code/moulin/majority) comes with a proof that it refines the model with the layer disabled, and [further refinement proofs](../../lean/TIES.md#majority-moulin-sealed-batches-and-signing) carry the bounds under the layer to its sealed key generation, packed batches and online phases, within the limits stated there. The code itself runs with the layer enabled and, at the design's pass rate, [sends the bytes that were counted](../../benchmarks/designs/moulin-packed.md).

## Random signs and packed sharing

To make a sign, the parties share a random value $`a`$ and the coordinator opens its square $`a^2`$. Dividing $`a`$ by a root $`\varrho`$ of $`a^2`$ gives the sign. Its value is $`\pm 1`$, and which of the two it is stays hidden from all parties. Producing a sign consumes one shared random value and one opened square. Majority Moulin performs its multiplications on $`2f + 1`$ parties, with $`f`$ the number of corrupt parties it tolerates. Parties beyond these are [spare capacity](preprocessing-ladder.md), and packing puts that capacity to use in these two steps.

*Packed sharing* ([Franklin and Yung, 1992](../../references.md#franklin-yung)) lends itself to such work. An unpacked sharing hides one secret in a polynomial of degree $`f`$. A packed sharing places $`\kappa`$ secrets at $`\kappa`$ fixed points that no party owns, called *slots*. Hiding them from $`f`$ parties calls for the *packed degree* $`\bar{f} = f + \kappa - 1`$, because a polynomial of that degree has $`f + \kappa`$ coefficients, enough for $`\kappa`$ secrets and $`f`$ random values.

Multiplying two such polynomials yields a polynomial of degree $`2\bar{f}`$. With $`m`$ parties running a batch and $`m \ge 2\bar{f} + 1`$, multiplication can proceed slot by slot, and each element sent is amortized over $`\kappa`$ products. The number of slots, $`\kappa`$, is called the *packing factor*, and $`m`$ parties permit any $`\kappa \le (m - 2f + 1)/2`$. In the case 17 of 25, all $`m = 25`$ parties run and $`f = 8`$, making $`\kappa = 5`$ and $`\bar{f} = 12`$.

Figure 1 draws the smallest case, 7 of 10 with $`f = 3`$. Without packing, a sharing has degree 3 and one secret, and seven parties can multiply. Packing two slots raises the degree to 4, and nine parties multiply both secrets in the same operation.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-slots-dark.svg">
  <img src="../../figures/moulin-majority-slots.svg" width="640" alt="At 7 of 10 with three corrupt parties, a plain sharing has degree 3 and one secret, and seven parties can multiply. A packed sharing has degree 4 and two secrets, and nine parties can multiply both at once.">
</picture>

**Figure 1.** In the case 7 of 10 with $`f = 3`$, two more parties make room for a second slot. The slots are drawn as squares, corrupt parties are jagged and idle ones dashed.

## Signers and helpers

Packed Moulin runs each batch on almost all responding parties. At least $`T`$ of them are the signers, and they finish with ordinary shares of degree $`f`$, the same shares that majority Moulin prepares. The rest are *helpers*. They drop out at the *commit point*, the round that confirms a batch, before the key is used in it. Once the commit point is reached, the signers continue with majority Moulin as is.

Without packing, the preprocessing protocol has each party send its term of a product under a pad. The pads cancel when summed, and the coordinator returns that sum to all parties. Once sharing is packed, three features of this protocol no longer work:

1. With the pads the coordinator obtains one value, but it now needs $`\kappa`$.
2. Replies sent in the clear stay as long as before, because all parties would still receive all opened values.
3. The circuit does not work slot by slot. Building the nonce mixes coefficients through a Hadamard matrix, each sign comes from dividing $`a`$ by a root of $`a^2`$, and the signers must end up with unpacked shares of the result.

A mask of full degree handles the first and also carries out the unpacking and the mixing. Replies in packed shares take care of the second and of the division by the root.

## Full-degree masks

The coordinator can read $`\kappa`$ slots only after seeing all $`m`$ shares of a product, and those shares reveal a great deal besides the slots. The shares of a square determine the polynomial $`a(X)^2`$ and with it $`a(X)`$ up to sign. One corrupt share settles that sign, after which all the secret signs are lost.<sup>[measured](../../code/experiments/attacks-moulin-helped/variants/signs-bare-squares.out)</sup> Without a mask, the coordinator reads all [sources](../../proofs/local-levers.md) of a passing batch (the shared random values whose squares are opened) in 2 of 2 runs. With a mask it reads them in 0 of 2.<sup>[computed](../../code/calc/moulin/majority-engine.py)</sup>

The defence is for each party to subtract its value of a fresh polynomial $`Z`$ of degree $`m - 1`$ that vanishes at every slot. After this subtraction the $`m`$ messages are uniform, apart from the slots and the shares that the corrupt parties hold.

It is not enough for the mask to have the product's degree, $`2\bar{f}`$. An example is the setting of Figure 1 with ten parties running. Here $`f = 3`$ and two slots make $`\bar{f} = 4`$, which puts a product at degree 8, and the mask is chosen to match, at degree 8. Nine of the messages now fix the tenth, and this lets the coordinator predict it. In one round, the share of $`x`$ that the coordinator returns to party 10 is off by one. When the parties multiply $`x`$ by $`y`$ in the next round, the message from party 10 is off by that party's share of $`y`$. Before any check runs, the coordinator reads that share off the difference between the message and its prediction. At the same degrees, with $`f = 2`$ and three slots, the attack succeeds in 2 of 2 runs when ten parties use masks of degree 8, and in 0 of 2 when the degree is 9.<sup>[computed](../../code/calc/moulin/majority-engine.py)</sup> Because the false share later fails the [check](#security), which combines every relation the shares must satisfy into a single one, the batch whose value was read is never used with the key. There is no lasting gain in a narrower mask alone.<sup>[measured](../../code/experiments/attacks-moulin-helped/variants/signs-narrow-mask.out)</sup> A mask of degree $`m - 1`$ leaves no message determined by the others.

The two degrees coincide whenever exactly $`2\bar{f} + 1`$ parties run, as they usually do. They differ when the coordinator [calls in all remaining parties](moulin-majority-identify.md) to decode a false share. The attack and its remedy are due to [Goyal, Liu and Song (2019)](https://eprint.iacr.org/2019/646), who present them in section 2. Section 5.1 of [Benhamouda et al. (2021)](https://eprint.iacr.org/2021/1223) describes the attack as double dipping, and note 7 of [*TurboPack* (2022)](https://eprint.iacr.org/2022/1316) puts the remedy to work on packed sharings.

The mask is lightweight. Any two parties share a key for the batch, and both expand it into the same pseudorandom stream. Party $`i`$ deals its own polynomial $`Z_i`$, which has degree $`m - 1`$. The values of $`Z_i`$ at the $`m - 1`$ other parties are taken from the streams that party $`i`$ shares with them, and party $`i`$ chooses the value of $`Z_i`$ in the first slot. Together these $`m`$ values fix the polynomial without any message being sent, which is the approach of [*ATLAS* (2021)](https://eprint.iacr.org/2021/833), section 2.4.

This fixes the values of $`Z_i`$ in the other $`\kappa - 1`$ slots, so the dealer tells the coordinator by how much each of them differs from its intended value. Each party deals one such $`Z_i`$, and these are combined into masks $`Z`$ in the way other dealt values are. The coordinator applies the same combination to the reported differences and adds the result when it reads the slots, so it never has to send anything back.

### Unpacking and mixing

Since the intended values are allowed to be nonzero, an opening can unpack its result or mix it across slots. In the setting of Figure 1, nine parties, namely the seven signers and two helpers, hold a product of degree 8 whose two slots contain $`z_0`$ and $`z_1`$. For *unpacking*, the deal additionally produces two ordinary sharings $`[\hat{z}_0]`$ and $`[\hat{z}_1]`$ of degree 3 among the seven signers, together with a mask $`Z`$ whose slots hold $`\hat{z}_0`$ and $`\hat{z}_1`$. The coordinator obtains $`z_0 - \hat{z}_0`$ and $`z_1 - \hat{z}_1`$ and forwards both to the signers, who add them to the two sharings. The signers end up with $`[z_0]`$ and $`[z_1]`$ at degree 3.

As an example of *mixing*, the target might be $`z_0 + z_1`$ in the first slot and $`z_0 - z_1`$ in the second, that is, $`\mathbf{H}z`$ for the Hadamard matrix $`\mathbf{H}`$ of order 2. Individual parties cannot move a value between slots, whereas the coordinator can. Here the deal produces a packed sharing of a random $`\hat{z} = (\hat{z}_0, \hat{z}_1)`$ along with a mask carrying $`\mathbf{H}^{-1}\hat{z}`$ in its slots. After obtaining $`z - \mathbf{H}^{-1}\hat{z}`$, the coordinator multiplies it by $`\mathbf{H}`$ and sends back $`\mathbf{H}z - \hat{z}`$. Adding the sharing of $`\hat{z}`$ gives the parties a packed sharing of $`\mathbf{H}z`$. The nonce goes through the same step with a matrix of order 256. Since there are two slots, its 256 coefficients occupy 128 polynomials, two per polynomial.

A mask ends up holding $`\hat{z}`$ or $`\mathbf{H}^{-1}\hat{z}`$, a value unknown to every party, since every dealer points its $`Z_i`$ at one common linear function of the values that it deals itself, and combining the dealings preserves that relation. Both steps reuse openings that happen anyway, an approach also found in Benhamouda et al. (section 4.3.2), [Beck et al. (2021)](https://eprint.iacr.org/2021/500), section 6.1, and [sharing transformation (2022)](https://eprint.iacr.org/2022/831), section 4.5.

## Replies in packed shares

Even with packing, a party that received every opened value would download 0.83 MB per signature at 17 of 25. Without packing the figure is 1.30 MB. For this reason the coordinator answers in shares, following [Goyal and Song (2020)](https://eprint.iacr.org/2020/134), section 2.3. This reduces the download to 0.36 MB.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>

Concretely, the coordinator places the $`\kappa`$ opened values in the slots of a fresh polynomial of degree $`\bar{f} = f + \kappa - 1`$. A polynomial of that degree is fixed by $`f + \kappa`$ values. Of these values, $`\kappa`$ fill the slots, while the other $`f`$ make the polynomial vanish at $`f`$ parties, picked in rotation by a public rule, who consequently need no message. Every remaining party is sent a single point.

The same idea applies to the deal, the phase in which the parties generate their shared random values. Here all $`m`$ parties act as dealers. Each dealer draws one stream value per other party, $`m - 1`$ in total, from the key it shares with that party, and $`\bar{f} + 1`$ of these determine its polynomial. The remaining $`(m - 1) - (\bar{f} + 1)`$ stream values number $`24 - 13 = 11`$ at 17 of 25. For every such value, the dealer gives the coordinator the difference between the polynomial and that value. A *correction* of this kind is a share masked with a one-time pad, namely the stream value shared exclusively by the dealer and the party concerned. Combining the $`m`$ polynomials into $`m - f`$ outputs follows the unpacked deal, and each corrected party gets from the coordinator one sum of corrections per output.

### Dividing by the root

A sign is $`a/\varrho`$, with $`\varrho`$ a root of the opened square $`a^2`$. The root differs from slot to slot, so dividing by it would mean multiplying by a public polynomial, which raises the degree by $`\kappa - 1`$. The coordinator instead withholds the square and hands back $`\varrho`$ and its inverse $`\bar{\varrho} = 1/\varrho`$ as packed shares. Two relations are added to the check, $`(a - \varrho)(a + \varrho) = 0`$ and $`\varrho\bar{\varrho} = 1`$. Between them they force $`a\bar{\varrho} = \pm 1`$ whichever of the two roots is used, and $`a`$ and $`-a`$ both satisfy them. With either relation missing, the coordinator can, with no accomplices, cancel the nonce in a batch that passes. The deviation of $`\mathbf{y}`$ is reduced from 70,000 to 14,000, matching that of the [dither](../../terms.md#dither), the private noise a signer adds to conceal the nonce. Responses under the dither alone [leak a little of the key each](../../security/adaptive-attacks-majority.md#consequences-of-a-passing-check); the runs, on one batch of eight attempts, recover no key.<sup>measured: [without the first](../../code/experiments/attacks-moulin-helped/variants/signs-root.out), [without the second](../../code/experiments/attacks-moulin-helped/variants/signs-inverse-root.out)</sup>

A sign is now the product $`a \cdot \bar{\varrho}`$. Nobody has formed this product yet, and for most signs nobody has to. Signs appear in the circuit inside weighted sums, and $`\sum_j \mathsf{w}_j a_j\bar{\varrho}_j`$ is an inner product. Each party evaluates this inner product on its shares at degree $`2\bar{f}`$, and the number of signs in it does not matter: it is opened once, under one mask. A value must be brought back to degree $`\bar{f}`$ before it is multiplied again, and values that are not multiplied again skip this step.

A nonce entry is a weighted sum plus the product of two other weighted sums, and once the Hadamard mix is done, each coordinate is multiplied by a last sign. The two factors and the last sign all undergo a further multiplication. This is why the 22 signs of a coefficient cost three extra openings on each coordinate, all taken in one extra round.

## Security

In the packed protocol the coordinator's workload grows, but the trust placed in it does not. As in majority Moulin, the check on a batch happens once, after that batch's openings. Using random weights, the check merges all the relations that the shares must satisfy into one. It also tests the degree of all dealt and returned shares; for the shares of the check's coin modulo $`q`$, this degree test runs only at $`2f + 1`$ signers. An echo, run before any of the check's coins is opened, confirms that each honest party holds the shares it was dealt and the shares returned to it.

A false sum of corrections can still be consistent. If it is, its only effect is to shift a random value, before the value is used, by an amount known to the coordinator. Any other false sum, root or mask appears as a share off its polynomial or as an error in some relation and slot. The check detects these, as in section 6.1 of [Goyal, Polychroniadou and Song (2021)](https://eprint.iacr.org/2021/834).

The first coin, $`\gamma`$, gives relation $`\iota`$ the weight $`\gamma^\iota`$. With only this weighting, errors in two slots of one relation could cancel. Without a second coin, the coordinator can get such errors past the check with no help, and rejected responses are released as signatures.<sup>[measured](../../code/experiments/attacks-moulin-helped/variants/signs-slot-coin.out)</sup> In runs of the preprocessing protocol this happens in 2 of 2 runs with no second coin and in 0 of 2 with it.<sup>[computed](../../code/calc/moulin/majority-engine.py)</sup> A second coin $`\varsigma \ne 0`$ is drawn to prevent this, and relation $`\iota`$ in slot $`h`$ gets the weight $`\gamma^\iota\varsigma^{h+1}`$, a distinct monomial. Being constant across slots, the first factor can scale shares. The second varies with the slot and goes into the Lagrange weight that a party applies to the term it sends. Relations that mix slots (those of the Hadamard step) get their weights through the inverse Hadamard matrix. The soundness error against static corruption is unchanged at $`2^{-329}`$,<sup>[Lean](../../lean/MoulinMajority/Main.lean#L24 "MoulinMajority.check_sound")</sup> and against adaptive corruption it is bounded by $`2^{-202}`$.<sup>[proof](../../proofs/adaptive-moulin-majority.md#4-the-check)</sup>

The early openings carry no information. The proof moves each secret along a polynomial that vanishes at the corrupt parties and finds the messages unchanged. Degree $`\bar{f}`$ leaves room for $`\kappa`$ such moves and $`f`$ zeros, and the full-degree mask moves with the shares, as the pads did in the unpacked protocol. A signer waits for [tags](moulin-majority-identify.md), MACs under keys that parties share pairwise, from all parties before it crosses the commit point, so no honest helper can have disclosed its randomness. A run that drops the rule shows what goes wrong without it.<sup>[measured](../../code/experiments/attacks-moulin-helped/variants/disclosure-helpers-count.toml)</sup> Up to the error of the check, the signers' outputs can therefore be swapped for draws from the ideal distribution, the one that an unpacked batch's outputs follow,<sup>[Lean](../../lean/MoulinMajority/Main.lean#L23 "MoulinMajority.early_openings")</sup> and for both, one theorem bounds forgery and key recovery over ideal channels.<sup>[Lean](../../lean/MoulinMajority/Main.lean#L18 "MoulinMajority.secret")</sup> In that game, at 17 of 25 and with eight corrupt helpers keeping to the protocol, $`2^{20}`$ packed batches end in a signature the verifier accepts, except with chance $`2^{-9}`$, by a loose count that is not a rate.<sup>[Lean](../../lean/MoulinMajority/Live/PackedSign/Main.lean "MoulinMajority.Live.PackedSign.Main.reaches_at_caps")</sup> The design falls about half a bit short of ML-DSA-65 itself.<sup>[estimated](../../security/margins.md#signers)</sup>

## Cost

At 17 of 25 we have $`m = 25`$ and $`\kappa = 5`$, and a dealing produces $`m - f = 17`$ outputs. A packed square is a single opened $`a^2`$ used for five signs. For one party, its cost is the sum of:

- the opening, one element;
- the corrections of the deal, $`11/17`$, as a dealer sends 11 corrections per 17 outputs;
- the mask, $`(\kappa - 1)/17 = 4/17`$, which is the $`\kappa - 1`$ differences a dealer reports, again per 17 outputs.

Divided among the five signs, this is 0.38 elements per sign, compared with 1.78 in majority Moulin.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> Figure 2 shows the resulting effect on a complete signature.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-packed-bytes-dark.svg">
  <img src="../../figures/moulin-packed-bytes.svg" width="640" alt="Bytes that the busiest party sends for one signature against committee size. Unpacked, the cost rises from 725 kB at 3 of 5 to 1.45 MB at 86 of 128. Packed, it falls from 0.70 MB at 7 of 10 to 0.17 MB at 86 of 128.">
</picture>

**Figure 2.** Bytes per signature sent by the busiest party, as a function of committee size. The cost grows with the committee when unpacked and shrinks with it when packed. The points are 3 of 5, 7 of 10, 17 of 25, 67 of 100 and 86 of 128, with batches of 32 attempts, one attempt at a time, and all parties honest and on time. Each point uses $`p = 0.58`$. At 67 of 100 the packing factor is 16 even though the parties allow 17, because 256 coefficients need 16 polynomials in both cases. All points are [computed](../../code/calc/moulin/majority-costs.py).

The curve levels off since the rounding to ML-DSA's modulus $`q`$, the unpacked outputs and the online phase do not pack. A helper sends most of the bytes that a signer sends.

These figures amortize a batch over all its signatures. At 17 of 25, a batch of 32 needs 6.44 MB before it yields its first signature; on a batch of 4, the first signature costs 1.05 MB.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>

On the computational side, holding each sign as a pair $`(a, \bar{\varrho})`$ roughly triples the number of products that the batch check covers, but $`\kappa`$ of them share a polynomial. As a result, a party computes more at $`\kappa = 2`$ and less for $`\kappa = 5`$ and above.

The coordinator does many more field multiplications, yet it receives two fifths of the bytes at 17 of 25 and a sixth at 86 of 128.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> Measured, its time drops by roughly 30% at 17 of 25 and by more than half at 67 of 100.

| Core-seconds per signature | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|
| busiest party, unpacked | 0.10 | 0.12 | 0.20 |
| busiest party, packed | 0.13 | 0.06 | 0.04 |
| coordinator, unpacked | 0.09 | 0.21 | 0.80 |
| coordinator, packed | 0.11 | 0.15 | 0.31 |

*Measurements of [the code](../../code/moulin/majority) ([unpacked](../../benchmarks/designs/moulin-majority.md), [packed](../../benchmarks/designs/moulin-packed.md)) on eight pinned cores, with FIPS 204's key and with the layer against reset and cloned parties switched on. Each entry is the cost of one attempt in batches of 32 (of 8 for the unpacked form at 67 of 100), divided by $`p = 0.58`$, following [the benchmarks' summary](../../benchmarks/README.md#results).*

Per attempt, the code sends the bytes counted here.<sup>[measured](../../benchmarks/designs/moulin-packed.md)</sup>

## Excluded parties and other limits

The 363 kB figure at 17 of 25 holds only when all 25 parties are honest and on time. Every excluded party cuts into the saving that packing brings.

When a batch stops on a failed test, a complaint or a missed deadline, an honest coordinator [learns a cheater, a late party, a dispute pair](moulin-majority-identify.md) (two parties, at least one of which cheated) or a list of shares that do not fit. It leaves these parties out of the next set, along with any that it merely suspects. Attempts spoiled by false rounding that the audit misses end in neither a signature nor a finding. While at most $`N - T`$ parties are corrupt or late, the number of sets that can fail with a finding is [bounded](moulin-majority-identify.md#choosing-the-next-set).<sup>[Lean](../../lean/MoulinMajority/Main.lean#L37 "MoulinMajority.failed_sets_bounded")</sup> The table below lists the cost of each exclusion at 17 of 25. Even the first exclusion removes a slot and reduces $`\kappa`$ from 5 to 4.

| Parties left, of 25 | 25 | 24 or 23 | 22 or 21 | 20 or 19 | 18 |
|-|-|-|-|-|-|
| packing factor $`\kappa`$ | 5 | 4 | 3 | 2 | unpacked |
| bytes per signature | 363 kB | 431 kB | 552 kB | 776 kB | 1.30 MB |

*Cost at 17 of 25 as parties are excluded.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>*

Until the commit point, a batch requires every one of its $`m`$ parties. Missing a single deadline keeps a party out until the coordinator restarts, or until the party is needed to decode a list or to complete a set. As a result, brief outages add up. A dispute pair can take both of its members out. At 17 of 25, packing ends after seven late parties or four cheaters; at 7 of 10, after two late parties or one cheater.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> Restarting lets the cheaters back in.

Helpers that are late are counted as faults. The bound on failed sets holds provided that at most $`N - T`$ parties, helpers among them, cheat or are late. At 17 of 25, eight cheaters plus one late helper break this premise, and the bound no longer holds. Failures may also surface late. A false root or sum may not appear until the final round of the check and can cost an entire batch of 32.

Packing inherits two limits of majority Moulin unchanged. At 17 of 25, any nine stored shares are enough to recover the key. At the largest counts that the setting allows, moreover, the adaptive theorem [has no content](../../proofs/adaptive-moulin-majority.md#10-what-is-checked-and-what-is-open), so in that range only static corruption is covered.

Packing also changes the audit of the rounding step. Preprocessing rounds down from a 44-bit working prime $`P`$ to $`q`$, and the audit opens some of the roundings to catch false ones. In a batch of 16 or more, packing opens one rounding per four live ones, which saves bytes. The upshot is that a cheater adding large errors spoils up to four attempts on average before being caught, and small errors can slip through.<sup>[proof](../../proofs/moulin-forms-steps.md#2-the-audit-and-the-centre) for large errors; [Lean](../../lean/MoulinMajority/Sealed/Identify/AuditMain.lean "MoulinMajority.Sealed.Identify.audit_binds") for the chance that one batch passes, under the layer, for errors on one coefficient and on a fresh draw in place of the second salt</sup> The best strategy for the cheater spoils 4.00 attempts on average. Small errors on all pairs survived 199 and 200 of 200 audits and spoiled 0.001% to 0.003% of attempts.<sup>[computed](../../code/calc/moulin/majority-audit.py)</sup> In the Rust crate a large error escapes detection unless its candidate is audited, and an error of $`2^7`$ in every candidate passes.<sup>measured: [test](../../code/experiments/attacks-moulin-helped/tests/rounding.rs), [output](../../code/experiments/attacks-moulin-helped/variants/rounding.out)</sup>

Small groups barely benefit. At $`f = 1`$ the traffic through the coordinator goes up, and at $`f = 2`$ it drops by only 1% to 11% with two to four slots. For this reason neither case is packed.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup>

## A lower bound for dealing

In information-theoretic protocols among $`N = 2f + s`$ parties, with $`s`$ the number of parties past $`2f`$, some circuits need on the order of $`N/s`$ bits per gate, so packing cannot in general gain more than a factor of order $`s`$ ([Damgård, Larsen and Nielsen, 2019](https://eprint.iacr.org/2019/220)). The deal gets a separate count here because our shares come from PRF streams.

Assume that each stream is known to at most $`\mathsf{g}`$ parties ($`\mathsf{g} = 2`$ for the pairwise keys above), that all steps are linear, and that one hidden random polynomial of degree $`\bar{f}`$ with $`\kappa`$ secrets is dealt to $`f`$ corrupt and $`m_h`$ honest holders. In this setting the honest parties, including the dealers, must send at least $`(m_h - \mathsf{g}\kappa)/(\mathsf{g} - 1)`$ elements.<sup>[proof](../../proofs/moulin-majority-sketches.md#the-cost-of-dealing)</sup> The unpacked deal attains this bound when the keys are pairwise.

The argument is a count of stream values. Each honest holder needs a share that appears fresh, but no stream value reaches more than $`\mathsf{g}`$ parties. In addition to the corrupt points, the polynomial has $`\kappa`$ free values, and these account for $`\mathsf{g}\kappa`$ holders without a message. Every message draws in one more stream value, which hides the message and accounts for $`\mathsf{g} - 1`$ more holders.

In the case 17 of 25, 8 of the 25 holders are corrupt, leaving $`m_h = 17`$. The bound for $`\kappa = 5`$ and $`\mathsf{g} = 2`$ is $`17 - 2 \cdot 5 = 7`$ elements among 17 honest parties. Counting one element for the opening and none for a mask, a packed square needs at least $`1 + 7/17 \approx 1.4`$ elements. Our packed square uses 1.65 elements, and 1.9 with the mask.

The bound rewards a larger $`\mathsf{g}`$, and [the preprocessing protocol for large groups](../../specs/large-engine.md#6-keys-of-three) works with keys shared by three parties.

[One dealing](../../proofs/wedge-dealing.md) matches the bound for each value of $`\mathsf{g}`$ without packing. Pseudorandom secret sharing ([Cramer, Damgård and Ishai, 2005](../../references.md#pw-prss)) is the opposite extreme. It deals shares of degree $`f`$ with no message but needs a key per set of $`m - f`$ parties, more than a million at 25 parties. Benhamouda et al. cut the number of keys with covering designs if spare parties are available.

Keeping FIPS 204's key, [a lighter signing layer](moulin-lighter-layer.md) uses a smaller prime and fewer signs: 9 and 14 signs in batches of 32 under a wider dither, a 34-bit prime, and two challenges for each nonce. It has a rejection theorem of its own, and its proof ends not at the standard itself but at ML-DSA's lattice problems. [A program built on it](moulin-quorum.md), whose batch check is no weaker than this one, sends a quarter less at 17 of 25 and a tenth more at 67 of 100, while doing more work in both cases.<sup>[measured, scaled](../../benchmarks/designs/moulin-quorum.md)</sup> Its first signature needs a full batch of 32; its links require ML-KEM-768, and its bound is stated for a shorter key lifetime and a weaker notion of signing.

## Related designs

Other designs put the spare parties to other uses. [Helped Moulin](moulin-helped.md) spends them on a larger $`f`$, up to $`T - 1`$. [Robust packed signing](robust-packed.md) turns them to error correction: at $`N = 3f + 1`$, with an honest coordinator and timely links, it signs regardless of what $`f`$ parties do, except for rounding errors that get past the audit. [Robust Frazil for large groups](../across/large-robust.md) is another robust design, and it needs a clock after the message besides.

[Signs on lines](signs-on-lines.md) shrinks the sign count itself. Working in batches of 240 attempts, it gets by on a quarter or so of the secret signs ([15,935 per attempt](../../specs/signs-on-lines.md#2-profiles) as opposed to 61,952) and has no need of a spare party. Packing can be layered on it, one such batch to a slot.

[Frazil for large groups](../across/large-groups.md) packs shared bits instead of signs. It sends 112 kB at 17 of 25 and 57 at 67 of 100, scaled (110 and 62 as run),<sup>[measured](../../benchmarks/designs/frazil-large.md)</sup> but one absent holder stops its preprocessing.

Among published work, the closest structure is in section 1.1 of [Gordon, Starin and Yerukhimovich (2021)](https://eprint.iacr.org/2021/303). There the parties all preprocess packed shares and reshare them to a committee that unpacks. *TurboPack* similarly routes packed products through one party, which reconstructs and redistributes them. Benhamouda et al. also give the values random weights in one short check (section 5.2), and their masks let the leader go ahead without the stragglers (section 5.1), as the masks of robust packed signing do. Another paper with the idea that parties beyond the threshold pay for packing is [Escudero et al. (2026)](https://eprint.iacr.org/2026/061).

For details, see the [specification](../../specs/moulin-packed.md), the [proof and Lean statements](../../proofs/moulin-majority.md), the [code](../../code/moulin/majority) and the [benchmarks](../../benchmarks).
