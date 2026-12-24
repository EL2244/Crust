# Reusing secret signs in Moulin's nonce

Below we explain how Moulin's jointly secret nonce can reuse its secret signs across many coordinates. The cost of a coordinate drops from 22 opened squares to about 8.4. The construction starts from [a Gaussian nonce from secret signs](nonce-from-signs.md).

## Background

In Moulin the nonce is a vector that the signers hold in shares and that no party knows. It is made from *secret signs*, shared values that are either +1 or −1. Every sign uses one *opened square*, as the page on the sign-based nonce explains. Opened squares make up the bulk of what a party sends, and cost is counted in them. There are 2,816 coordinates in the nonce, matching one to one the coefficients of $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$. Moulin spends 22 fresh signs and two products of shared values per coordinate.

The first step adds the signs into *entries*, one number for each coordinate. In a second step, a public Hadamard matrix maps every block of entries onto as many coordinates. The change here is to let one sign contribute to many entries, which reduces how many signs an entry must have to itself. Two facts allow this. First, linear maps on shares involve no communication, and putting a sign into many sums costs nothing. Second, the rejection argument makes no demand that the nonce be Gaussian. The next section gives the condition it needs instead.

## Rejection with a non-Gaussian nonce

The nonce $`\mathbf{x}`$ has variance $`\sigma^2`$ in each coordinate, and its density can be written $`\mathcal{N}_\sigma(\mathbf{x}) \varrho(\mathbf{x})`$, with $`\varrho`$ the ratio of that density to the Gaussian. The key's contribution is a vector $`\pmb{\nu}`$ whose norm is about $`0.05\sigma`$, and the response is $`\mathbf{x} + \pmb{\nu}`$. The rejection step keeps an attempt with probability proportional to $`e^{\theta} = \mathcal{N}_\sigma(\mathbf{x} + \pmb{\nu})/\mathcal{N}_\sigma(\mathbf{x})`$. When the density is multiplied by this ratio, the factor $`\mathcal{N}_\sigma(\mathbf{x})`$ cancels, leaving $`\mathcal{N}_\sigma(\mathbf{x} + \pmb{\nu})\varrho(\mathbf{x})`$: on accepted attempts the response has a centred Gaussian factor, and the shift enters only through $`\varrho`$.

When the nonce is made of signs, $`\varrho`$ is a sum of point masses, and any shift of it is easily spotted. Yet before any value is revealed, each honest party adds, as part of its dither, Gaussian noise that it samples itself. Its variance is $`\sigma^2/G`$. The larger $`G`$ is, the less noise there is. Moulin sets $`G = 160`$.

This noise smooths out $`\varrho`$. Let $`F`$ denote the density of the nonce plus noise, divided by the Gaussian of variance $`\sigma^2(1 + 1/G)`$. By completing the square, $`F(\mathbf{a})`$ turns out to be the average of $`\varrho`$ over a Gaussian whose centre is $`\mathbf{a}/(1 + 1/G)`$.

On an accepted attempt, the revealed value is $`\bar{\mathbf{z}} = \mathbf{x} + \pmb{\nu} + \text{noise}`$. Here $`\varrho`$ appears shifted by $`\pmb{\nu}`$. Moving the centre of the average by $`\pmb{\nu}`$ amounts to moving the point $`\mathbf{a}`$ by that vector scaled by $`1 + 1/G`$. Hence the density of $`\bar{\mathbf{z}}`$ relative to the same Gaussian is

```math
F\bigl(\bar{\mathbf{z}} - \tilde{\pmb{\nu}}\bigr), \qquad \tilde{\pmb{\nu}} = (1 + 1/G)\,\pmb{\nu} .
```

A simulator drawing the same nonce without any shift gets $`F(\bar{\mathbf{z}})`$. The identity is valid for all nonces, and each rejection argument in this family begins from it. For a particular nonce, the remaining task is to show that a small shift alters $`F`$ only slightly, summed over all attempts in a [Rényi divergence](../ground/proof-recipe.md). There is no need for a Gaussian nonce. It is enough for $`\varrho`$ to be close to flat once the noise has smoothed it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/lines-tilt-dark.svg">
  <img src="../../figures/lines-tilt.svg" width="640" alt="Relative to a Gaussian, the density of a nonce made of signs is a comb of spikes. One honest party's noise smooths it to a nearly flat curve. Rejection shifts this curve slightly, so only the mismatch of its ripples leaks.">
</picture>

**Figure 1.** Divided by a Gaussian, a sign-based nonce's density is a sum of spikes. Noise from a single honest party smooths it until it is nearly flat. After rejection, the key's contribution is visible only as a slight shift of that function. The drawing greatly exaggerates the deviations from flatness.

## Entries from lines in a finite grid

Each entry, one number on the input side of the Hadamard transform, therefore need only be close to Gaussian in this smoothed sense.

A long sum of signs is almost Gaussian already, but its tails are a touch thinner than a Gaussian's. If it is multiplied by a second sum that is large in value and varies only slightly, the scale of the product fluctuates and the tails fill in. The signs carry weights, set so that the low moments equal those of a Gaussian.

If both sums drew on fresh signs, each entry would consume many of them. The entries share signs instead, arranged so that no two entries have two signs in common. Families this close to disjoint are the designs of [Nisan and Wigderson, 1994](https://doi.org/10.1016/S0022-0000%2805%2980043-1).

Lines in a finite grid have this property (Figure 2). There is a secret sign at each point $`(m, i, j)`$ with $`m \lt 97`$ and $`i, j \in \mathbb{F}_{193}`$, and $`m`$ marks the position along a line. The line with direction $`a \lt 18`$ and offsets $`(i_0, j_0)`$ is the set of the 97 points $`(m, i_0 + am, j_0 + a^2m)`$ obtained as $`m`$ varies. The points $`(m, 5 + 2m, 7 + 4m)`$, to take a case, form the line of direction 2 with offsets (5, 7). Through a given point passes exactly one line of each direction, so 18 lines use its sign. Two lines of different directions can agree in the second coordinate for only one $`m`$, if any, and parallel lines share no point.

One entry is computed from each line, in four steps.

1. The secret sign at each point of the line is multiplied by a public sign, drawn at random for that line and that point.
2. The short sum is taken over the four points with $`m \lt 4`$, plus one fresh secret sign of weight 40. Ranging between 36 and 44, it is the factor that is large but varies only slightly.
3. The long sum is taken over the other 93 points, with weights near 8, plus one fresh secret sign of weight 22.
4. The product of the two sums, divided by 4, is the entry.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/lines-grid-dark.svg">
  <img src="../../figures/lines-grid.svg" width="640" alt="Secret signs sit on a grid of points. Each entry of the nonce reads the signs along one line, and two lines share at most one point, so a sign serves one entry in each direction.">
</picture>

**Figure 2.** A scaled-down example with lines of seven points. Lines wrap around, and two of them share one point or none.

The entries are pairwise uncorrelated because two lines have at most one point in common. The dependence left over runs along cycles — chains of lines in which each line meets the next and the last meets the first. Short cycles are rare thanks to the term $`a^2m`$ in the third coordinate. The public signs put a random sign on each cycle, and this keeps the sum over cycles small.

Next the entries are transformed. Of the grid's $`18 \cdot 193^2 = 670{,}482`$ lines, 670,400 are kept. The number 670,399 is prime and congruent to 3 modulo 4, so Paley's construction from quadratic residues applies and returns a Hadamard matrix of order 670,400; multiplying by this matrix is a cyclic convolution. A third fresh sign is then multiplied into each output coordinate. One block of lines thereby provides coordinates for 238 nonces of 2,816 coordinates each, or in other words for 238 attempts.

A line reads 97 shared signs, and 18 lines draw on each of those signs. An entry, and hence a coordinate, uses about $`97/18 = 5.4`$ shared signs, plus three fresh ones, drawn in steps 2 and 3 and after the transform. That makes 8.4 opened squares, as opposed to 22. Each coordinate's two products stay as they were.

## Security and cost

Sharing signs gives up little security. [The rejection theorem](../../proofs/signs-on-lines.md#1-the-rejection-theorem) for this grid works from [Moulin's](nonce-from-signs.md#a-rényi-divergence-bound-for-the-approximate-nonce) premises, FIPS 204's keys at the scales for up to 40 signers, and $`G = 165`$, slightly less noise than Moulin uses. In the model, the adversary sees the public signs and chooses the key's shifts adaptively, in blocks that hold $`2^{60}`$ attempts altogether. Against such an adversary, an event with probability $`\varepsilon`$ under the simulator has probability at most $`1.04\varepsilon^{1679/1680} + 2^{-130}`$ in the real execution. At $`\varepsilon = 2^{-128}`$ the factor and the exponent lose 0.13 bit beyond the added term.

The proof works with the Hermite expansion of $`F`$. The bound on the low-degree terms comes from counting how lines can intersect. Here the Hadamard matrix has quadratic characters as entries, and Hasse's theorem controls the sums over four of its columns that arise. The high-degree terms are bounded with a generating function.

### Honest majority

The more noise, the more reuse. [Majority Moulin](moulin-majority.md) tolerates $`f \lt T/2`$ corrupt signers. This leaves at least $`f + 1`$ honest signers to share the noise between them, and the scheme can work with $`G = 24`$, about seven times Moulin's noise. On a grid over $`\mathbb{F}_{139}`$ with 93 points on a line, 35 entries share each sign, one along each of 35 directions. A coordinate accounts for about $`93/35 + 3 = 5.7`$ opened squares, and [the theorem](../../proofs/signs-on-lines.md#1-the-rejection-theorem) for this grid loses 0.33 bit, with an added term of $`2^{-128}`$. The outcome is *majority Moulin on lines*, which shares its key, preprocessing mechanism and rounds with majority Moulin and whose batch is one block. [The specification](../../specs/signs-on-lines.md#8-the-batch) gives this batch. The proof covers the nonce and the signing layer, the latter with a dither that several parties share as [a sketch](../../proofs/signs-on-lines.md#2-the-signing-layer), and does not cover the batch.

### Dishonest majority

In the dishonest-majority setting each signer must add the full noise, as any one of them may be the only honest signer. The response has to stay within the bound of an unchanged verifier all the same, and noise on that scale leaves no margin to spare. The grid of 35 directions would then need [about 2.2 attempts](../../proofs/block-sessions.md#9-what-stays-open) for each signature, not 1.76, at 17 signers and on the scales of [its theorem](../../proofs/signs-on-lines.md#1-the-rejection-theorem). The grid of 18 directions at $`G = 165`$ calls for no noise beyond what Moulin already adds, and [Moulin in blocks](block-sessions.md) builds it into unaided Moulin.

### Comparison with the lower bound

For key-free proofs that credit only the part of the dither with variance $`\sigma^2/G`$, the [lower bound on opened squares](../walls/opened-squares.md) is $`\frac12\log_2(1 + G)`$ for each coordinate of a signature (3.7 at $`G = 165`$ and 2.3 at $`G = 24`$). The two grids open 8.4 and 5.7 for each coordinate of an attempt, and a signature takes more than one attempt. Each count includes three fresh signs, which this proof cannot share.

### Combination with packed sharing

[Packed Moulin](moulin-packed.md) saves in another way. It puts several secrets into the slots of one polynomial. That calls for more parties, and lines call for none. A form that joins the two, *packed Moulin on lines*, puts one block in each slot. Each block needs its own public signs, and so the map from signs to sums changes from slot to slot. A party accordingly applies the map of each slot to its shares and combines what comes out with public polynomials, each picking out one slot. [The specification](../../specs/signs-on-lines.md#10-packed-batches) gives the steps, and no theorem covers them.

## Limitations

- Each batch is a block of 238 or 240 attempts, and the first signature waits for the full block. A batch is lost along with its signer set, and also upon a failed online test or a restart. With a threshold of 17 of 25, eight corrupt signers can make up to [49 signer sets](../../proofs/moulin-majority.md#3-the-claims) fail with a finding, as in majority Moulin, and each failure wastes a batch. These costs mean that the nonce is suited to a signer set that signs often, as with [a lasting key on every block](../chain/every-block-keys.md).
- The public signs in step 1 are outputs of a joint coin that no party can bias. The theorem averages over these signs, and its count includes every started block, whether it is used or not. Under that count, $`2^{60}`$ attempts cover $`2^{52}`$ started batches, or $`2^{48}`$ where a packed batch counts as 16 blocks. Public signs may not be reused across blocks.
- One repeated seed or cloned process at one honest party can expose the key to the coordinator and $`f`$ corrupt signers, unless majority Moulin's [sealed layer](moulin-majority.md#limits) wraps the batch, so a party serves blocks only under it. From a batch's third round onward, that layer encrypts messages such that they can be opened only once all parties have tagged the same transcript. The analysis above does not cover that layer.

## Open: a nonce on a sphere

A cheaper construction, for which we have no security proof, samples the nonce on a sphere. It begins with a vector of signs and multiplies it alternately by an orthogonal matrix and by fresh signs. Because the norm is preserved, rejection turns on one scalar, as in the Gaussian case, and eight products per coordinate suffice. It is a conjecture about the matrices that the direction is close enough to uniform over the lifetime of a key.

## Details

[Specification](../../specs/signs-on-lines.md), [proof](../../proofs/signs-on-lines.md), and [the form with helpers](moulin-helped-lines.md).
