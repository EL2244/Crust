# Silent norms: binary adders with all but one signer corrupt

Silent norms is a proposal for a preprocessing mechanism that derives AND gates over a binary field from short seeds. It is accompanied by a variant of Nunatak's signer that uses this mechanism and targets the setting in which all signers except one may be corrupt. The work draws on [Nunatak on oblivious transfer](nunatak-ot.md) and [silent squares](../test-hidden/silent-squares.md).

Nunatak is a signer whose security argument reduces to a standard ML-DSA signer (unmodified FIPS 204) without ever programming the hash. Its cost comes from a circuit of binary additions. The signers' points are summed modulo $`q`$, with the group requiring the high bits of the result. Each carry of that addition needs the AND of two shared bits. In [Nunatak on oblivious transfer](nunatak-ot.md), every AND requires a message to each partner; these messages account for most of the traffic.

Silent squares supplies products more cheaply. A generator built on ring-LPN expands short seeds into shares of many hidden values and of their squares, modulo a prime, and shares of a square suffice for multiplication. This breaks down over a binary field. In silent norms, each hidden value's square is replaced by its norm from a quadratic extension field.

## AND triples from norms

Each hidden value is a sum $`a = \sum_j a_j`$ with one share per party. Squaring it yields a cross term $`2a_ia_j`$ per pair of parties, and a single set of seeds splits that term into shares held by the pair. Because these cross terms vanish in characteristic two, every party can square its own share, and $`a^2`$ offers nothing new.

For this reason the hidden values live in a field $`\mathbb{K}`$ of degree two over $`\mathbb{F} = \mathrm{GF}(2^{20})`$. Each value has the form $`a = x + \theta y`$, with $`x`$ and $`y`$ in $`\mathbb{F}`$ and $`\theta^2 + \theta = \nu`$ for a fixed constant $`\nu`$ in $`\mathbb{F}`$. The equation's second root is $`\theta + 1`$, and replacing $`\theta`$ with it produces the conjugate $`\bar{a}`$. The elements fixed by conjugation are precisely those of $`\mathbb{F}`$. Expanding the norm $`a\bar{a}`$ exposes the product $`xy`$:

```math
a\bar{a} = (x + \theta y)(x + (\theta + 1)y) = x^2 + xy + \nu y^2 .
```

Both squares are local, because squaring in characteristic two is additive. A party holding shares of the norm squares its own shares of $`x`$ and $`y`$, subtracts, and obtains a share of $`xy`$.

For $`\mathrm{GF}(4)`$, with $`x`$ and $`y`$ bits and $`\nu = 1`$, every bit equals its own square, and the norm becomes $`x + xy + y`$, which is the OR of the two bits. This is consistent with every nonzero element having norm 1. Subtracting $`x`$ and $`y`$ produces their AND.

Shares of the norm come from the seeds. For a sum, the norm contains two cross terms per pair of parties, $`a_i\bar{a}_j`$ and $`a_j\bar{a}_i`$, which are conjugates of one another. A single set of seeds shares the first term, and both parties conjugate their shares of it to obtain shares of the second. Consequently, as with a square, a pair is covered by one set of seeds, whereas a product of two independent values would need two sets.

## Packing seven ANDs into a field product

Beaver's multiplication takes as input a multiplication triple over $`\mathbb{F}`$: values $`x`$, $`y`$ and $`xy`$. Nunatak already has [an embedding](nunatak-ot.md#selective-failure-and-the-packed-adder) that packs bits into field elements so that one product in $`\mathbb{F}`$ computes seven ANDs. Of its two maps, the first places seven bits in an element and the second extracts the seven ANDs from a product. Both being linear on bits, each party applies them to its XOR shares without interacting.

A gate is evaluated by Beaver's multiplication. The parties embed their shares of the two inputs, add their shares of $`x`$ and $`y`$, and send both resulting values. The message from each party is two elements of 20 bits: 40 bits for seven ANDs. The embedding would work in a field of 17 bits. Our choice of 20 comes from the checks below, which need the field to be large enough for the ring.

In a smaller field, $`\mathrm{GF}(4)`$ for instance, a gate would cost about two bits. But some parameter sets of ring-LPN over $`\mathrm{GF}(3)`$ and $`\mathrm{GF}(4)`$ in many variables are reported broken ([Bouillaguet et al., 2025](https://eprint.iacr.org/2025/892); [Joux, 2026](https://eprint.iacr.org/2026/1126)).

## Communication in the adder tree

Residues modulo $`q`$ lie on a circle cut into intervals. The private index of a signer is the interval containing its point, and the group needs the top bits of the sum of the indices. Summation of the $`T`$ indices is arranged as a tree. The members of a node are the signers below it, and only they share its wires. In a group of four signers, each pair sums the indices of its two members, and then the root adds the two pair sums, with all four taking part.

A gate built on oblivious transfer needs one message for each partner. With seeds, each member sends one message for a gate regardless of how many members the node has, the coordinator summing the members' messages and sending the total back. This leaves each signer with the cost of $`\log_2 T`$ adders, one on each level. The number of partners matters only for the seeds, of which a node has one set per pair of members.

## Verification without per-wire MACs

The customary defence attaches to each share a MAC held by partners. Silent squares protect each party's polynomials with MACs on the noise. Here the only parties able to hold these MACs would be a node's members. But a node may have no honest member, while every party must still rely on the node's sum. The checks are therefore made on commitments, which parties outside the node can test too. One check concerns the norms, a second the openings, and a third the link to values modulo $`q`$. Their points and weights come from coins tossed only after the values under test are fixed. Values that follow the coin of their check are added by each party itself, since a sum from the coordinator could set the check to zero.

**Norms.** A party's hidden values are the evaluations of its polynomials at the roots of $`\Phi = Y^n + 1`$, which equals $`Y^n - 1`$ in characteristic two, with $`n`$ the length of the ring. From the evaluations a polynomial is known only modulo $`\Phi`$, and its quotient by $`\Phi`$ fills in the rest. A party commits to three lists with a hash tree: its shares of every value, the quotients of its polynomials, and its shares of every norm.

The norms are tested before the first gate opens, by the quotient check taken from silent squares. To conjugate a polynomial, one conjugates its coefficients. The seeds deliver, for each polynomial, its unreduced product with its conjugate, and the quotient of that product by $`\Phi`$ goes into the parties' commitments too. One evaluation at a random point then tests the committed lists for consistency.

The check multiplies the polynomials themselves, but the gates use their values at roots. Check and gates agree only at roots that conjugation leaves fixed, and at those the conjugated polynomial takes the conjugate value. Conjugation fixes the elements of $`\mathbb{F}`$ and no others, so the roots must lie in $`\mathbb{F}`$; equivalently, $`n`$ divides $`2^s - 1`$ when the field has $`s`$ bits. The field therefore puts a ceiling on the length of the ring, and we go to 20 bits because a longer ring shares its seeds among more signatures. A ring in two variables, the kind silent squares use, gets 33 values from each root in [the base plan](../../proofs/silent-norms.md#1-plans), one for each root of unity of the second variable.

**Openings.** After the masked inputs of a gate become public, its output is linear in its triple, and any opened value is then a linear function of committed bits. All the openings of a batch are tested by one random linear combination over them, each party proving its part of it against its commitment under a mask. A false opening fails for any hidden values. A cheater should also learn no bit of any wire from the verdict, as is required of the verdict on [a false transfer](nunatak-ot.md#selective-failure-and-the-packed-adder); this page gives that step only in sketch form.

The test follows the openings. By the time a batch fails, it may already have opened false outputs, and these depend on honest inputs. This dictates the rule: a failed batch passes nothing on to any later step, and the key never enters it.

**Link to residues.** The index each signer holds must agree with the value modulo $`q`$ that it opens later. The bits are tied to these residues [by parity](nunatak-ot.md#consistency-of-bits-and-residues), and MACs from the seeds authenticate the residues.

## Opening the response in two stages

After the message, the group applies ML-DSA's rejection tests to values that must stay hidden unless they pass, and it opens these values under masks. A sum of short masks from many signers narrows the test and costs MLWE terms with each attempt. A wide mask on a known interval has neither drawback. Each signer holds a uniform residue. When [the top digits of their sum are opened](nunatak-plain-cores.md), that sum becomes a wide mask: it is now known to lie in a public interval. On a wide subinterval of it, the sum is uniform even to a party that lacks only one summand, an honest one. A value opened under such a mask lies in a public window as wide as this interval. The *band* is the set of places where the window does not settle the test. Until both tests have passed, a mask is opened on its band and nowhere else, and only if the band is within its cap.

A small example uses a modulus of 1,000 and the residues 412, 375 and 903. Of each residue only the two leading digits are added, which gives $`41 + 37 + 90 \equiv 68 \pmod{100}`$. Opening the leading digit of this result, 6, makes it public that the sum, 690, lies between 600 and 717. The sum is uniform on the 100 values from 608 to 707, even for the parties holding 375 and 903. An adder of six to eleven digits computes these digits in binary. With two signers the adder can be skipped, as each reveals the leading digits of its residue. Each signer adds up the revealed digits independently and never relies on the coordinator for the sum, since a shifted sum moves the band and leads to releases that FIPS 204 would refuse.

[Band opening](band-opening.md) opens both parts of the response in one step. Here the opening comes in two stages. A request names a message, an attempt and a response mask. A signer takes it only for a message and context approved for this key and signer set, and it locks an unread mask to this attempt before $`\mathbf{w}_1`$ opens. Each signer forms $`\mu`$, $`\mathbf{w}_1`$ and the challenge itself, since a $`\mu`$ or a challenge taken from the coordinator gives a forgery. After that the low part goes first, under its own mask. ML-DSA's second test operates on this part and on the number of hints. Most attempts go no further than this stage. An attempt is abandoned when the band of this opening is larger than its cap or when the test fails. At that point the response's mask has not yet been read, and the next attempt uses it. Once a value has been sent under that mask, the mask is [spent for good](../../proofs/silent-norms.md#4-limits) even if the attempt is refused, because a mask read a second time becomes known and unmasks refused responses. An attempt that passes moves on to opening the response under that mask, wrapped modulo $`q`$ as Gyre does. If the two bands together are over [their cap](../../proofs/silent-norms.md#3-the-signer), the attempt is dropped; otherwise the response is tested. $`\mathbf{z}`$ is the output of the last opening. Until then, each signer verifies the MACs on the shares of all partners and adds the shares itself before going any further, which guarantees that every band derives from true values. An attempt, like its response mask, comes from a batch that has passed at this signer, is taken once and runs its steps in order under these MACs. In [a toy](../../code/calc/variants/silent_norms_inputs.py), dropping any of these three rules (the last with the test of the MACs) gives the key.

## Security

The argument follows the pattern of [Gyre's reduction](gyre-reduction.md). It assumes ideal key generation and an ideal batch, meaning one whose correlations match what a trusted party would deal. The reduction calls the standard signer at most once in each attempt. If the signer returns a signature, the reduction draws masks and hidden low bits and works out what the openings would have been for that signature. If these openings pass, it presents an accepted attempt, and real accepted attempts correspond one to one with such draws. In all other cases, including the one where it makes no call, it presents a uniform failing view. Up to the final step, the view of a real attempt is, on average over matrices $`\mathbf{A}`$, close to the same view on a uniform $`\mathbf{w}`$, a view in which no key appears. This closeness is what justifies the approach.

The argument therefore terminates at the standard signer. For the signature's distribution no assumption beyond the standards is made (rung 1), and nothing programs the hash. The privacy of the preprocessing mechanism is unproved, as is its composition with the signer. That privacy would draw on the setup of silent squares, here read over another field, and that setup is also an idea.

## Comparison

Unlike Nunatak on oblivious transfer, silent norms eliminates the message to each partner: within a node, a gate costs each member one message. The larger the group, the larger the saving, since with transfers the messages for a gate scale with the number of partners.

[Unaided Moulin](../test-hidden/moulin-unaided.md) tolerates the same corruption in few rounds but programs the hash. Silent norms would gain an argument that does not program the hash, but would need many more rounds, long batches held in memory, and machinery built on ring-LPN with leakage on the places of the noise, over binary fields and again modulo $`q`$ for the residues, a problem that has been studied but is not among those underlying the standards (rung 4a). [Rime](../test-split/rime.md) sends less for two or three signers, uses no batch and is built on the very lattice problems behind ML-DSA-65 (rung 2), but it programs the hash.

## Limitations

- **The noise weight is uncertain.** The weight, [132 terms over four polynomials](../../proofs/silent-norms.md#1-plans), is that of silent squares. It is about double the weight that [Boyle et al., 2020](https://eprint.iacr.org/2022/1035) (Table 1) give for 128-bit security with four noise polynomials over a 128-bit prime field. Yet a published table for binary fields ([Li et al., 2025](https://eprint.iacr.org/2025/169), Table 4) rates our weight at 128 bits, below the level of ML-DSA-65. If someone later solves the instance of a batch, they learn its nonces and the key.
- **A batch** is bound to one signer set, is stored in memory and terminates on the first false message. The abort does not identify the culprit, and a cloned process leaks the key.
- **Downloads are larger than uploads,** because each party receives the sums of all nodes.
- **Signatures can be distinguished from single-signer ones,** and $`\mathbf{t}_0`$ and the image $`\mathbf{A}\mathbf{s}_1^{(j)} + \mathbf{s}_2^{(j)}`$ of each share are public. If the other signers all cheat, signing needs only one honest approval, and one approval can give rise to several signatures. Corruption is static.

The gates use Beaver's multiplication. We adopt the circuit, its embedding and the band from Nunatak, and the quotient check from silent squares. The signer's record and its rules are in [a file of their own](../../proofs/silent-norms.md).
