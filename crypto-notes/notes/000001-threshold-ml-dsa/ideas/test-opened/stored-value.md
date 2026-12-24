# Staged openings: the stored value from helpers

The method described here lets helpers outside the signing group, who prepare the signers' nonces, also supply the stored value that an honest dealer keeps, even though none of them knows the masks inside it. With helpers supplying that value, a signer sends its share in small stages and never its response. The method is layered on [Nunatak by three helpers](nunatak-wider.md#nunatak-by-three-helpers) and [helped Gyre](gyre-helped.md). An honest dealer runs the same wrapped design in [the dealt wrap](dealt-wrap.md).

## Setting

There are two designs in which helpers outside the group prepare every signer's nonce before the message is known. Nunatak by three helpers has three helpers back any group of signers. The key is kept among them in pieces, and one of them may be corrupt. In helped Gyre the work is done by a committee of 13 or 25 helpers, 4 or 8 of whom may be corrupt, and the committee keeps no key once key generation ends. Both compute the response modulo $`q`$, where it can wrap, and test it in the open. Neither needs to program the challenge hash $`H`$. The text calls these two the base designs and adds one technique to each. In both, any $`T`$ of $`N`$ signers sign, and $`T - 1`$ of them and the coordinator may be corrupt as well. The signers are named before the batch on three helpers and at the hand-off in helped Gyre. The three helpers refuse a set of fewer than $`T`$ signers, since such a set and one helper would read the key from the hand-off.

With the nonlinear work left to the helpers, a signer has only linear values to open. For every attempt (one nonce, used with one challenge), the signer opens its share of the low part $`\psi'`$, which consists of the six polynomials the tests read. On a pass, the signer next opens its share of the wrapped response $`\psi`$. These two shares are long and make up the bulk of what a signer sends.

## The dealer's two techniques and their conflict

Where an honest dealer prepares the nonces, as in the dealt wrap, a signer can send less by two means.

One is to lead with top bits. Signers release the top bits of their shares of $`\psi'`$ in stages. Most attempts already fail at the top bits, and their remaining bits are never sent.

The other is a stored value. A public equation links the low part to the response: $`\psi'`$ equals $`2\mathbf{A}\psi`$ (the public matrix applied to the response), plus public terms, plus a vector $`\mathbf{V}`$ of masks. The dealer stores $`\mathbf{V}`$. With $`\mathbf{V}`$ known, the response follows from the low part and does not have to be sent.

The two techniques clash. Anyone holding both $`\mathbf{V}`$ and the top bits of $`\psi'`$ learns where the response wrapped, so the dealer must keep the two apart. (The dealer's response is taken modulo some other prime, and a wrap modulo that prime does not cancel out of the equation.)

With helpers, the conflict goes away when one more term is added to $`\mathbf{V}`$: the secret low digit of the nonce. The protocol that results, staged openings, comes in two forms. One uses three helpers, and the other uses the packed committees of helped Gyre. Neither makes the helpers send more per attempt than the base designs do.

## Including the low digit in the stored value

In the base designs, a wide nonce $`\xi`$ is drawn modulo $`q`$ and its three low bits are stripped off. These bits make up a digit $`\mathbf{u}`$ that is secret until an attempt passes. Masked by $`\mathbf{m}`$, the short nonce equals $`(\xi - \mathbf{u})/8 - \mathbf{m}`$ plus public terms, an expression linear modulo $`q`$. For the rounding there is a second mask $`\mathbf{m}'`$ and a second digit $`\mathbf{u}'`$. This makes it possible for the stored value to contain the low digits as well as the masks:

```math
\psi' = 2\mathbf{A}\psi - 16c\mathbf{t} + \text{public terms} + \mathbf{V}, \qquad \mathbf{V} = 16\mathbf{m}' + \mathbf{u}' - 2\mathbf{A}(8\mathbf{m} + \mathbf{u}) \pmod q .
```

Every response satisfies the equation, wrapped or not: a wrap moves $`\psi`$ by $`q`$, and the equation is taken modulo $`q`$. The one trace a wrap leaves is in $`\mathbf{u}`$. Since the shift $`8c\mathbf{s}_1`$ is a multiple of 8 and $`q`$ is not, the digit, read alongside $`\psi`$, indicates whether the sum wrapped. Yet $`\mathbf{V}`$ takes the form of an MLWE sample and keeps $`\mathbf{u}`$ hidden. Nothing then stands in the way of publishing the high bits $`\mathbf{w}_1`$ along with $`\psi`$, $`\psi'`$ and $`\mathbf{V}`$.

One can also solve the equation for the response. In ML-DSA-65, $`\mathbf{A}`$ is six rows by five columns. Because of this, $`\mathbf{V}`$ and five of the six polynomials of $`\psi'`$ are enough to determine $`\psi`$, by inverting five rows. Once a signer has sent top bits of $`\psi'`$, the rest of what it sends is the remaining bits of those five polynomials, and the response is never sent.

By the same token, the nonce can be derived from $`\mathbf{V}`$ and the low part. The release of $`\mathbf{V}`$ must therefore wait until the nonce is spent, which here means excluded from all other attempts.

## Staged openings on three helpers

If there are three helpers, any given piece of $`\mathbf{V}`$ is known to two of them. In each attempt, signer $`j`$ shares a fresh short secret, known as a subkey, with each pair. The sum of the hashes of its three subkeys is its share $`\mathbf{V}_j`$.

In Nunatak by three helpers, the published correction brings the signers' shares to the low part. The correction published here brings them to $`\mathbf{V}`$ instead. A signer whose share of the response is $`\psi_j`$ is left with $`2\mathbf{A}\psi_j + \mathbf{V}_j`$ as its share of $`\psi'`$.

In this way the correction has two uses. Until the subkeys are opened, $`\mathbf{V}_j`$ is a pad, and bits of $`\psi'`$ can be sent under it. Opening the subkeys takes the pads away and makes $`\mathbf{V}`$ known.

An attempt has four steps, which [the specification](../../specs/stored-value.md#6-signing) fixes in bytes.

1. Opening the high bits. On taking an approved message for an unused attempt on a free nonce, each signer sends its shares of three seeds, under which the helpers have masked $`\mathbf{w}_1`$. The seeds unmask $`\mathbf{w}_1`$, which each signer hashes to get the challenge $`c`$. It records $`c`$ once and takes it from this record in all later steps, since two challenges on one attempt give the key.
2. Sending the top bits. Each signer sends the top bits of its share of $`\psi'`$ in stages, at the coordinator's request. With two stages and 17 signers ([the plan](../../code/calc/variants/stored_value_costs.py), [a toy run](../../code/calc/variants/stored_value_toy.py)), a signer's first stage carries the top 6 bits of each coefficient and its second carries the top 18 bits of the coefficients still undecided after the first. About three quarters of attempts end here ([computed](../../code/calc/variants/stored_value_costs.py)), and their nonces are used again under fresh masks.
3. Spending the nonce. The signer marks the nonce spent, then sends its subkeys and the rest of the bits of five polynomials. Next the coordinator solves for $`\psi`$.
4. Releasing. Once it has $`\psi`$ and $`\psi'`$ for the attempt on which it spent the nonce, the signer runs all tests and, only if they pass, sends the values that open its masks, in the way the base design does. These values are locks: they open the masks only if the seeds of step 1, the $`\psi`$ and the $`\psi'`$ that the signer was shown are the true ones.

No check is made on the top bits or on $`\mathbf{V}`$. Because the mask openings of step 4 already cover the true low part, a false bit throws away an attempt and leaks nothing.

An early mode gets by with the fewest rounds. In this mode $`\mathbf{V}`$ is opened with $`\mathbf{w}_1`$ in step 1, under the same seeds, and each nonce is used once.

## Staged openings on packed helpers

Packed sharing underlies Helped Gyre. Each share point encodes values for several attempts, which prevents any seed from opening it for one of those attempts in isolation. This explains why the helpers, instead of giving out the low part, send their points of $`\mathbf{V}`$ before the message, unmasked and with no MAC attached. In this scheme the share of $`\psi'`$ that a signer holds reduces to $`2\mathbf{A}\psi_j`$. With $`\mathbf{V}`$ public from the outset, a nonce may be used only once. The key declares this form. Helpers of such a key admit no old nonce into a batch, and helpers of a key that reuses nonces do not send points of $`\mathbf{V}`$ at all. The only vectors whose bits a signer sends are its masked share of $`\psi`$ and $`2\mathbf{A}`$ times that share ([steps and inputs](../../proofs/stored-value.md#3-three-helpers-with-the-stored-value-late)). A signer fixes the challenge $`c`$ of an attempt one time and keeps it in its memory. It bases the bits it is asked for on what it has stored and not on the request. Failing that, a coordinator obtains the response on one nonce under two challenges, from which the key follows.

## Rules for protecting the key

In the variant with three helpers, a signer sends its subkeys or mask openings only after it has marked the nonce spent for the current attempt, and never for a closed attempt. A signer closes an attempt in step 4, whether it releases or refuses, or on accepting a message for another attempt that uses the same nonce. Absent this rule, the subkeys would disclose the response under two challenges, and the mask openings would let it be assembled piece by piece. Either one leaks the key, and a cloned signer has the same effect. A signer files the spent mark under the batch that created the nonce instead of under the batch that refers to it. If the mark sat under the batch that refers to the nonce, a later batch referring to it again would take step 3 a second time, and the response under two challenges would determine the key.

A batch's request names the mode, early or staged, and each party takes the mode from that request, which it hashes itself to get the batch's name. A nonce stays in the mode of the batch that made it. Running one batch in both modes reveals the key: the early pad opens $`\mathbf{V}`$ on a nonce that is still free ([the attack](../../proofs/stored-value.md#4-rules-and-what-breaks-without-them)).

## Security

The argument below is a sketch. In the three-helper setting, staged openings are the base protocol with relabelled messages and two modifications. The high bits are opened by seeds, and a signer proceeds to step 3 without any test of the low part. A simulator for Nunatak by three helpers can already reveal a signer's shares of $`\psi'`$ and $`\psi`$ each time an attempt opens, regardless of the test's outcome. The pad $`\mathbf{V}_j`$ is the first minus $`2\mathbf{A}`$ times the second; the key cancels in this difference. The simulator programs the hash of a subkey, an oracle distinct from $`H`$, so that it matches the pad. As a result, the bound of the base design should carry over unchanged, for every function $`H`$: a forgery against the standard signer with $`\mathbf{t}`$ public, three MLWE terms per attempt, a term on $`\mathbf{A}`$, the engine's error and symmetric terms. A message is deemed signed when every honest signer of a single attempt has accepted it.

With packed helpers, $`\mathbf{V}`$ is already visible before the simulator calls its signer. For that reason the simulator first draws true masks and then makes the signature consistent with them. The base design has three MLWE terms per attempt, and this adds a fourth, counted, like the others, over all attempts that helpers pass to signers, a step that needs no approval.

When interpreted on the very lattice problems of ML-DSA-65 (rung 2 of [the ranking of assumptions](../ground/assumptions.md)), these MLWE terms lose around 66 bits at $`2^{64}`$ attempts, as they do in the base designs ($`\log_2(3 \cdot 2^{64}) \approx 65.6`$ with three terms in each attempt, and 66 with four). If one uses the widths of the masks instead (rung 3, MLWE at other sizes), the instance for the masks is harder than the one for the key. At that same number of attempts, the estimates leave the masks a margin of 22 bits in core-SVP, 18 in gates and 9 in quantum gates with packed helpers, at [the price of Gyre's masks](../../security/margins.md#instances). For three helpers the margin comes to [10.6 bits in core-SVP and 7.0 in gates](../../proofs/nunatak.md#14-the-theorem). For three helpers, in quantum gates the estimate falls 0.3 bits short.

## Costs and limitations

Staged openings bring the amount a signer sends well below that of either base design, while the argument still holds for every hash function $`H`$. Fewer bytes mean more rounds. Every named signer has to be online. An abort does not identify anyone, so a single cheater can waste attempts without being detected. The packed form gives up two properties of helped Gyre, namely tolerance of adaptive corruption and the ability to reuse nonces. If the parties that prepare also act as signers, the stored value brings only a small saving.

When the proof is allowed to program $`H`$, the main designs communicate less. [Frazil for outside signers](../test-hidden/outside-tables.md) needs many fewer bytes from a signer, in many fewer rounds, but its helpers hold the key. [Helped Moulin](../test-hidden/moulin-helped.md) with 25 helpers demands less of each helper than the packed form, in fewer rounds, and slightly more from a signer. The benefit of staged openings lies in leaving $`H`$ unprogrammed.

The helpers are trusted. The key falls to two of the three helpers, or to one more than the committee's bound of 4 of 13 or 8 of 25. A theft at any later point achieves the same, since old nonces can be rebuilt from the long-term seeds of the helpers and the pairwise keys they share. [Key-holding servers that count approvals](nunatak-wider.md#comparison-with-three-signing-servers) resist the same corruptions while sending fewer bytes over direct links. Helpers, unlike such servers, never see a message, and signing happens while they are offline. $`T`$ corrupt signers can also read the key. It can be recovered from the seeds of $`T`$ signers that were once listed together if those seeds are stolen at a later date. No signed output records which parties approved. The argument holds under static corruption and classical queries to all oracles except $`H`$. It is stated for one run of key generation. Each time the number of runs doubles, one bit is lost, or two on the ML-KEM terms with three helpers. Like [Gyre's bound](gyre-reduction.md#from-the-game-to-fips-204), this bound reaches only as far as an idealized signer that is given $`\mathbf{t}_0`$, the low bits that ML-DSA drops from the public key. These signatures can be told apart from single-signer ones.

## Related work

The dealt wrap sketches both forms using a dealer, a lock or check on $`\mathbf{V}`$ (which is not needed here), and one extra round. Through the verifier's equation, [Azouaoui et al., 2022](../../references.md#abc22) (section 3.2) show that the low part becomes public as soon as a signature passes. Sending the top bits first is found in [Brassard, Devroye and Gravel](../../references.md#bdg16). [Katz, Kolesnikov and Wang, 2018](../../references.md#kkw18) have a share opened from its seed.

[Trilithium](../../references.md#trilithium) supports two signers with a single randomness provider, which must not collude with either of them. Per signature, its Table 3 lists as much as 653 kB from a signer and 380 MB from the provider. In [Kao's](../../references.md#kao) scheme, profile P3+ is stated to withstand $`T - 1`$ corrupt signers plus one of the two computing parties, which do their testing online, and the combiner is trusted for privacy ([a remark on this](../published/published-stock.md#testing-in-secret-on-summed-nonces)).
