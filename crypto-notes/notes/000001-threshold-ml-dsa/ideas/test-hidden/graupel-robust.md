# Robust Graupel

Robust Graupel is a variant of [Graupel](graupel.md) that completes its signatures even when some parties cheat. Its requirements are that fewer than one third of the parties be corrupt and that the coordinator be honest and want a signature.

In Graupel all parties compute the same ciphertexts and send noisy shares of their decryptions. One false share is enough to spoil an attempt, and the resulting failure is indistinguishable from an ordinary rejection. [Gyre](../test-opened/gyre.md) signs by MPC on Shamir shares and discards false shares after the message. However, each of its attempts multiplies [137,000 pairs](../../code/calc/gyre/circuit.py) of shared values. Graupel needs no multiplications at all after its homomorphic evaluation. Robust Graupel retains this property while also achieving Gyre's robustness, because it deals all of the noise beforehand as Shamir sharings. As a result, every decryption share lies on a low-degree polynomial, and decoding can remove the false shares. We refer to the parties of a batch as its *members*, and to everything one member shares out for the batch as its *dealing*.

## Setting

The $`N`$ parties hold shares of degree $`f`$, and every decision requires $`T \ge 2f + 1`$ members. A member refuses a batch of more than $`T + f`$ members. Under this cap any two sets of $`T`$ members share an honest one. A longer list could let one set commit to a batch while another opens it, or let two sets agree on two messages for one nonce, and either reveals the key. For a signature to be produced while $`f`$ cheaters are present, each batch must contain $`T`$ honest members. This gives $`N \ge T + f \ge 3f + 1`$, and the coordinator must also be honest. Verification uses unmodified ML-DSA-65 under one long-term key.

## Decryption shares with dealt noise

Both the opening key and $`\mathbf{s}_1`$ are shared at degree $`f`$, so that $`\mathbf{z}`$ opens from plain shares. Because decryption is linear in the opening key, the parties' shares of a decryption all lie on a single polynomial. A member takes the value of a robust opening once $`2f + 1`$ points, its own among them and each tagged by its sender for this step and batch, lie on a polynomial of degree $`f`$, because $`f + 1`$ of those points come from honest parties and determine the polynomial. Graupel, by contrast, has each party hide its share under a separate Gaussian draw, and shares hidden this way lie on no polynomial. For this reason every member of a batch in Robust Graupel draws its noise beforehand and Shamir-shares it. Gyre's honest-majority MPC verifies that these sharings are of degree $`f`$ (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-decode-dark.svg">
  <img src="../../figures/graupel-decode.svg" width="640" alt="Decryption shares of seven parties, two of them corrupt. Above, each party adds noise of its own, so the points lie on no polynomial and a false point looks like noise. Below, the noise is dealt ahead as a sharing, so the five honest points lie on one polynomial of degree two, the false points fall off it, and its value at zero is decoded.">
</picture>

**Figure 1.** Decryption shares for $`N = 7`$ and $`f = 2`$, plotted over the reals. If every party adds separately drawn noise, no polynomial passes through the shares. If the noise is dealt beforehand as a sharing of degree $`f`$, the honest shares fall on a single polynomial and decoding discards the false ones.

## Exact division for the nonce

The nonce needs exact shares modulo $`q`$ of a value encrypted with an error. Graupel rounds each share using a private draw, and doing so here would push the shares off the polynomial again. Robust Graupel performs an exact division instead. The parties add a shared mask, then open the masked value modulo the divisor. Once the opened residue is subtracted, the shared value left over is a multiple of the divisor. The last step multiplies each share modulo $`q`$ by the inverse of the divisor. The mask ensures that the opened residue leaks nothing. A dealt mask is good for one opening in one attempt and no more, and the same holds for a dealt noise sharing. When two residues are opened under one mask, they differ by a value that the mask no longer hides, which puts an exact equation on the opening key in the cheaters' hands. The dealt values behind a mask in use never open, since together with the opened residue they give such an equation too. A batch whose dealing fails may be opened to name a cheater, so a member either commits to using a batch or votes to discard it, and never does both. Before any nonce is converted, $`T`$ members agree on the ciphertexts, which each of them computed itself from a table that it hashed itself.

The divisor is a 42-bit prime $`M_1`$. The nonce's ciphertext is rounded to the modulus $`qM_1`$, and each value is held as a pair of sharings, one modulo $`q`$ and one modulo $`M_1`$. The decryption is an integer $`\pmb{\varphi} = M_1\kappa\mathbf{x} + \text{error}`$, in which $`\kappa\mathbf{x}`$ denotes the encrypted nonce at the scale of $`q`$. The parties add to it a dealt Gaussian mask $`\pmb{\rho}`$, many times wider than $`M_1`$. They open the sum modulo $`M_1`$ only, and finally subtract and divide:

```math
\pmb{\nu} = \pmb{\varphi} + \pmb{\rho} \bmod M_1, \qquad [\bar{\mathbf{y}}] = ([\pmb{\varphi}] + [\pmb{\rho}] - \pmb{\nu})/M_1 \bmod q.
```

The mask has two roles (Figure 2). The low part makes the opened $`\pmb{\nu}`$ uniform. The high part persists through the division and becomes the nonce's [dither](open-commitment.md): given $`\pmb{\nu}`$, the whole nonce $`\bar{\mathbf{y}} = (\mathbf{y}, \mathbf{y}')`$ is a discrete Gaussian around $`\kappa\mathbf{x}`$. This is the extra spread that allows $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$ to be opened in full. Masks dealt by corrupt parties shift the nonce only by an amount those parties know.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-mask-dither-dark.svg">
  <img src="../../figures/graupel-mask-dither.svg" width="640" alt="A number line cut into cells of width M1. A dealt Gaussian mask, many cells wide, moves the phase of the nonce's ciphertext to a new point. The position inside the cell is opened and is uniform. The index of the cell stays shared, and is a discrete Gaussian around the scaled nonce plus a known shift.">
</picture>

**Figure 2.** The low part of the dealt mask hides the opened residue modulo $`M_1`$, and its high part is the nonce's dither.

## Testing that dealt masks are short

A large mask leaks nothing, but it drives $`\mathbf{z}`$ over its bound and ruins the attempt. Random projections bound a long vector's norm too loosely to detect one large entry, and opening a sample of entries misses it just the same. The test gets round this by first spreading out each entry:

1. Parties deal narrow values.
2. A coin drawn later shuffles them, flips their signs and splits them into polynomials.
3. Each polynomial is multiplied by a public ring element whose energy is distributed evenly over the 128 pairs of coefficients that lie 128 places apart, and over its Fourier coefficients, so that one large entry ends up as 128 large pairs.
4. Three of these pairs in the product are opened, and the 250 coefficients left over become masks.

A dealer is barred if its opened coefficients are too large. Batches are tested sequentially, to keep a cheater from gambling in many batches before it is barred. A mask that is put to use is a sum of polynomials. An honest dealer fails the test only with negligible probability, so at most $`f - j`$ cheaters remain once $`j`$ dealers have failed. The polynomials of a sum come from $`f - j + 2`$ distinct dealers, so that two honest ones are among them, and these are multiplied by ring elements with coprime algebraic norms. Since each element divides its norm, the two together reach all integer vectors, in the way that multiples of 3 and of 5 sum to all integers. If the draws are wide enough, the sum is a full Gaussian. The number of gambles a cheater gets before it is barred is small. A gamble, in this sense, is any dealing, long masks among them, that fails the test with chance $`1/4`$ or more. A batch may be lost if a gamble in it passes.

## Opening the verdict

Graupel adopts [conditional release](graupel-lock.md) because its coordinator may lie about the scalar $`v`$ and in doing so release a rejected response. Since an opened value in Robust Graupel cannot be misreported, the parties open $`\mathbf{w}`$, then $`v`$, then the reject bit, and they open $`\mathbf{z}`$ only if that bit is 0. Each member decodes every opening itself, and sends no share for a step before it has decoded the step before. The dealers also supply the noise that hides decryption errors in $`v`$ and in the bit, and a range test on blinded random sums checks that noise. Here size bears on secrecy, because large noise could flip the bit and release a rejected response. One extra round goes to opening the bit. Another round, at the very start, lets $`T`$ members agree on the message. A member agrees only once for each message index, and sends no share of $`\mathbf{w}`$ before the agreement has ended. This matters because one honest share and the $`f`$ shares the cheaters hold reveal $`\mathbf{w}`$ to them, and two challenges on one nonce reveal the key.

The unforgeability argument is a sketch modelled on Graupel's. It is made for a dealt key, static corruption of the coordinator and $`f`$ parties, and classical queries, and the problem that conditional release addresses does not arise in it. A message counts as signed from the moment it is agreed. [Graupel's notion](../../proofs/graupel.md#1-the-model) is stronger, since there a message becomes signed only when a response on it is released.

## Cost and limitations

In place of Gyre's multiplications, Robust Graupel has one homomorphic evaluation and dealt masks. It loses to [robust Frazil](frazil-robust.md), which sends less and needs nothing beyond the standards, with all parties present or $`f`$ left out. Robust Frazil does, however, detect false noise only by chance. Both designs need timely links for progress. Robust Graupel inherits Graupel's machinery, circular security (rung 4b in [the ranking of assumptions](../ground/assumptions.md)) and a large evaluator, and adds weaknesses particular to the robust version:

- $`f + 1`$ stored shares taken from any committee that ever held the key reveal it. Graupel needs $`T`$. A resharing needs all newcomers, and a rule for absent ones is open.
- If one honest party receives a wrong challenge, the cheaters learn an equation on the opening key, or all of $`\mathbf{s}_1`$.
- If $`T = 2f + 1`$ and $`f`$ cheaters are present, one cloned process among $`3f + 1`$ members reveals the opening key. Two honest dealers that fail the shortness test because of a fault have the same effect.
- Progress depends on an honest coordinator, private links to it, timeouts being met, and either agreement among honest parties on each message or approvals signed one round in advance. In the dealing, Gyre's MPC runs in three fields, on values chosen by dealers, and the claim that batches make progress on it in this form is a sketch. Robust key generation for the table is also sketched. [Graupel's protocol](graupel-keys.md) runs on Gyre's MPC and has $`f + 1`$ parties upload the table. A failed run is opened in full so that a cheater is named, but a run can also fail without a cheater being named.

## Related work

Bendlin and Damgård ([ePrint 2009/391](https://eprint.iacr.org/2009/391), section 5) correct errors in decryption shares when the noise is shared and $`f \lt N/3`$, and Gordon, Liu and Shi ([2015/371](https://eprint.iacr.org/2015/371), section 1.2) secret-share the noise. The opening and division mirror the truncation of Frederiksen et al. ([ePrint 2024/035](https://eprint.iacr.org/2024/035)), in which the overflow is error. Urban and Rambaud ([2024/1285](https://eprint.iacr.org/2024/1285)) share smudging noise before it is needed, for robust threshold BFV. Pelican ([2024/959](https://eprint.iacr.org/2024/959)) deals short vectors and tests them, for a verifier of its own.
