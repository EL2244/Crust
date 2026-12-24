# Packed Moulin: specification

This file specifies the batch of Packed Moulin. More parties take part in the batch than will sign, and each polynomial holds several secrets, one to a slot. The text records only where it departs from the batch of [majority Moulin](moulin-majority.md). The two batches are identical after the [commit point](../ideas/test-hidden/moulin-packed.md). The bound on corrupt parties and the rules that no test enforces are unchanged throughout. This batch, too, sits inside the [sealed layer](moulin-majority.md#15-the-sealed-layer), and [the appendix on bytes](moulin-majority-bytes.md) extends to it. The claims are stated in [the proof file](../proofs/moulin-majority.md#8-the-variants), and the reference code forms part of [code/moulin/majority](../code/moulin/majority). [The page on packing](../ideas/test-hidden/moulin-packed.md) introduces the construction.

## 1. Setting

The task names a set $`S`$ of $`m`$ parties, a packing factor $`\kappa`$ and a count $`m_W`$. The *signers* $`W`$ are the $`m_W`$ parties of $`S`$ of least index, and the others are *helpers*. $`\mathcal{D}`$ is the set of the $`2f + 1`$ least signers, who also round. Put $`\bar{f} = f + \kappa - 1`$. Beside the tests of Admit, each party refuses the task unless $`\kappa \ge 2`$, $`2\bar{f} + 1 \le m`$ and $`T \le m_W \le m`$, with $`T`$ and $`f`$ from its stored share. A helper needs its stored share too.

The *slots* are the points $`\mathsf{sl}_0 = 0`$ and $`\mathsf{sl}_h = 128 + h`$ for $`1 \le h \lt \kappa`$, which are no party's index. A *packed value* $`\langle x \rangle`$ is a polynomial modulo $`P`$ of degree at most $`\bar{f}`$ with one secret in each slot, and each party of $`S`$ holds its value. Sums, and products with a public factor that is the same in all slots, are local. Working values are now packed values on $`S`$. Output values $`[x]`$ have degree $`f`$ and are held by $`W`$.

In this file $`\kappa`$ is the packing factor, $`\varsigma`$ a coin and $`Z`$ a mask. The quotient mask and the cube root of unity of the signing layer do not occur, and neither does the variable $`Z`$ of majority Moulin's fields. Each pair in $`S`$ derives a [run key](moulin-majority.md#2-messages-keys-and-tests), drawn for the batch from the pair's pairwise key. As in majority Moulin, each stream of a run key for a deal or for full-degree masks is named by its label, the ordered pair (dealer, receiver), the deal and the modulus, and each stream of a pad by its label, the pair in rising order and a number. Echoes go from all of $`S`$ only to the signers, so a helper tests no tag of an echo and never complains of Auth (it does test view tags under the sealed layer, section 15 of majority Moulin).

**Layout.** A *unit* is one polynomial of 256 coefficients of the circuit. It is held in $`\mathsf{c} = \lceil 256/\kappa \rceil`$ packed values, with coefficient $`\mathsf{c}h + i`$ in slot $`h`$ of packed value $`i`$. The bits of noise and masks pack across attempts: slot $`h`$ of group $`\iota`$ serves attempt $`\kappa\iota + h`$. Slots that hold no coefficient or attempt are *spare*. They run the same steps on values of their own and serve nothing.

**Choice of $`\kappa`$.** Choose (section 10 of majority Moulin) gives the signers and $`m_0`$ allowed parties. Let $`\kappa_{\max} = \lfloor (m_0 - 2f + 1)/2 \rfloor`$. If $`f \lt 3`$ or $`\kappa_{\max} \lt 2`$, the coordinator opens an unpacked batch. Else $`\kappa`$ is the least value with $`\lceil 256/\kappa \rceil = \lceil 256/\kappa_{\max} \rceil`$, and $`S`$ is the first $`\max(m_W, 2\bar{f} + 1)`$ allowed parties. The test of reach before a batch opens (section 10 of majority Moulin) covers this $`S`$, also where the coordinator then opens an unpacked batch on the signers.

## 2. The deal

All of $`S`$ deal, so each dealing has $`\mathsf{wd} = m - f`$ outputs $`\sum_{i \in S} i^h p_i`$.

**Algorithm 1 (Deal by corrections),** for receivers $`G`$ and degree $`\mathsf{dg}`$: working values ($`G = S`$, $`\mathsf{dg} = \bar{f}`$, modulo $`P`$) and output values ($`G = W`$, $`\mathsf{dg} = f`$, modulo $`P`$ and $`q`$).

1. In dealing $`\iota`$ the *open* set $`B_\iota`$ is the $`\lvert G\rvert - \mathsf{dg} - 1`$ parties of $`G`$ from position $`\iota`$ on, cyclically. Dealer $`i`$ *corrects* the set $`U = B_\iota`$ if $`i \notin G`$, $`B_\iota \setminus \lbrace i \rbrace`$ if $`i \in B_\iota`$, and else $`B_\iota`$ without its first party.
2. Dealer $`i`$ reads one stream value $`\mathsf{v}_{ij}`$ from $`\mathsf{rk}_{ij}`$ for each $`j \in G \setminus \lbrace i \rbrace`$. The $`\mathsf{dg} + 1`$ parties outside $`U \cup \lbrace i \rbrace`$ fix $`p_i`$ by $`p_i(j) = \mathsf{v}_{ij}`$. It sends the coordinator $`p_i(j) - \mathsf{v}_{ij}`$ for each $`j \in U`$, with no pad.
3. For each $`j \in B_\iota`$ and each output $`h`$, the coordinator sends $`j`$ the sum of $`i^h`$ times the corrections for $`j`$.
4. Party $`j`$ sets its share to $`j^h p_j(j) + \sum_{i \ne j} i^h \mathsf{v}_{ij}`$, plus that sum if $`j \in B_\iota`$.

**Algorithm 2 (full-degree masks).** A *full-degree mask* is a polynomial $`Z`$ of degree at most $`m - 1`$, of which each party of $`S`$ holds one value. It hides a *target* $`\mathsf{tg}_h`$ in each slot $`h`$.

1. All masks of a batch form one list of dealings (mixing, then unpacking, then zero), and value $`\iota`$ of one stream serves only dealing $`\iota`$. Dealer $`i`$ reads $`Z_i(j)`$ for each other $`j \in S`$ from this second stream of $`\mathsf{rk}_{ij}`$, and fixes $`Z_i`$ by $`Z_i(\mathsf{sl}_0) = \mathsf{tg}_{i,0}`$.
2. It sends the coordinator $`Z_i(\mathsf{sl}_h) - \mathsf{tg}_{i,h}`$ for $`1 \le h \lt \kappa`$. The coordinator keeps the extracted sums $`\mathsf{off}_h`$, with $`\mathsf{off}_0 = 0`$, and forwards nothing.
3. The dealer's targets are a linear function of its own polynomials in Algorithm 1, the same for all dealers, so extraction keeps the relation and $`Z(\mathsf{sl}_h) = \mathsf{tg}_h + \mathsf{off}_h`$. There are three kinds.

| Kind | Target of dealer $`i`$ | After extraction |
|-|-|-|
| zero | 0 | $`\mathsf{tg} = 0`$ |
| mixing | $`\mathbf{H}^{-1}`$ applied to the unit in the slots of its $`\mathsf{c}`$ working polynomials of the same dealings (spare slots unchanged) | $`\mathsf{tg} = \mathbf{H}^{-1}\hat{\mathbf{z}}`$ for a packed unit of masks $`\langle\hat{\mathbf{z}}\rangle`$ |
| unpacking | in slot $`h`$ of dealing $`\iota`$, the secret of its output polynomial in dealing $`\kappa\iota + h`$ | $`\mathsf{tg}_h = \hat{z}_h`$ for $`\kappa`$ output masks $`[\hat{z}_h]`$ |

Here $`\mathbf{H}`$ is Sylvester's Hadamard matrix of order 256 ($`\mathbf{H}_{256}`$ of the signing layer), which mixes the nonce within a unit, and $`\mathbf{H}^{-1} = \mathbf{H}/256`$. The masks $`\hat{\mathbf{x}}`$ of the [rounding pairs](moulin-majority.md) (pairs of dealt output vectors modulo $`P`$ and $`q`$) are output values under unpacking masks. Here $`\iota`$ counts from 0 within the kind. An unpacking mask that is output $`h'`$ of unpacking dealing $`\iota`$ hides output $`h'`$ of the dealings $`\kappa\iota, \dots, \kappa\iota + \kappa - 1`$. These output values stand first in their deal, one per slot, including spare slots, and are used only for their single opening (for $`\hat{\mathbf{x}}`$, also for its rounding and audit) and for [Comb](moulin-majority-bytes.md), which runs over shares with consecutive powers of $`\gamma`$. All other output values, $`\hat{\mathbf{s}}`$ among them, come after them. Mixing masks stand first in the working deal in the same way.

## 3. Openings

**PackedReveal** (one round). For a relation $`z`$ on packed values and a fresh full-degree mask $`Z`$, each $`i \in S`$ sends $`z^{(i)} - Z(i)`$, with no weight and no pad. Since $`2\bar{f} \lt m`$, the coordinator interpolates all $`m`$ values, reads the slots and adds $`\mathsf{off}`$. It gets $`o_h = z_h - \mathsf{tg}_h`$.

**Return.** The coordinator returns values as shares. For $`S`$ it takes the polynomial of degree $`\bar{f}`$ with the values in the slots, and for $`W`$ the polynomial of degree $`f`$ with one value at 0. Both vanish at $`f`$ parties of the receiving set, from position $`\iota`$ on, cyclically, for polynomial number $`\iota`$ of the reply (those for $`S`$ and those for $`W`$ are numbered apart, each from 0), and these parties take 0 with no message. Returned shares, and the sums of step 3 of Algorithm 1, travel in private parts, which enter $`\mathsf{th}`$ only by their hashes under the sealed layer. [The packed check](#5-the-packed-check) tests them in its step 5.

| Use | Mask | Reply | Result | Logged, in each slot |
|-|-|-|-|-|
| square $`a \cdot a`$ | zero | Return to $`S`$: the root $`\varrho \lt P/2`$ of $`o`$, and $`\bar{\varrho} = 1/\varrho`$ | the pair $`(\langle a \rangle, \langle\bar{\varrho}\rangle)`$ | $`(a - \varrho)(a + \varrho) = 0`$ and $`\bar{\varrho}\varrho = 1`$ |
| product $`z - \hat{z}`$ | zero | Return $`o`$ to $`S`$ | $`\langle\hat{z}\rangle + \langle o \rangle`$ | $`z`$ equals the result |
| mixed product $`z`$ | mixing | Return $`\mathbf{H}o`$ on each unit to $`S`$ | $`\langle\hat{\mathbf{z}}\rangle + \langle\mathbf{H}o\rangle`$ | $`\mathbf{H}z`$ equals the result, on each unit |
| nonce $`x`$ | unpacking, of $`\hat{\mathbf{x}}`$ | Return each $`o_h`$ to $`W`$ | $`[\hat{x}_h] + [o_h]`$ | $`x_h`$ equals the result |
| Keep $`x_0`$ | unpacking | $`o`$ in the common part | $`[\hat{z}_h] + o_h`$ | $`x_{0,h}`$ equals the result |
| bit $`[r \lt P]`$ | zero | $`o`$ in the common part | $`o`$ | the bit equals $`o`$ |

A root differs from slot to slot, so it cannot scale shares. A sign therefore enters relations as the product $`a\bar{\varrho}`$, which the two logged relations force to be $`\pm 1`$ for either root.<sup>[measured](../code/experiments/attacks-moulin-helped/variants/signs-inverse-root.out)</sup> Only the coordinator tests that an opened square is a nonzero square (a failure starts disclosure and replay), and every party tests that a revealed bit is 0 or 1. The values $`u'`$ are computed on output values by $`\mathcal{D}`$, with Reveal as in the unpacked batch.

## 4. The batch

The audit of the rounding takes $`K_a = \max(4, \lfloor K/4 \rfloor)`$ rounding pairs. From $`K = 16`$ on, a spoiled pair then passes with chance 4/5, so a cheater spoils four attempts for each time it is caught, against one in the unpacked batch.<sup>[computed](../code/calc/moulin/majority-audit.py), [measured](../code/experiments/attacks-moulin-helped/tests/rounding.rs)</sup>

| Round | All of $`S`$ send | Beside it |
|-|-|-|
| 1 | nonces | hashes of dither seeds (round 2 under the sealed layer) |
| 2 | corrections and offsets | hashes of run keys; first salt |
| 3 | squares | echo *dealt*; rounding messages; second salt |
| 4 | the nonce's two factors and last sign, and each bit, as products of pairs | audit, on shares from $`W`$ |
| 5 | the mixed product; digit products | |
| 6 | the nonce, after the Paley matrix across the 44 units of a block; Less and cells | |
| 7 | Less and cells | $`\mathcal{D}`$ reveals $`u'`$; all of $`\mathbf{w}^{\rm pub}`$ in the common part |
| 8 to 10 | Less | |
| 11 | bits $`[r \lt P]`$ and Keep | echo *held* |
| 12 to 17 | | packed check |
| 18 | echo *committed*, a helper's last message | |
| 19, 20 | | $`W`$ opens $`\tilde{\mathbf{s}} = \mathbf{s} - \hat{\mathbf{s}}`$ |

The reply of round 10 is the last that returns shares. A party sends the echo *held*, with an empty entry, once it holds all dealt and returned shares, and a party of $`\mathcal{D}`$ lists a coin only after Auth on that echo. Parties never read $`\mathbf{x} - \hat{\mathbf{x}}`$, which the coordinator folds into $`\mathbf{w}^{\rm pub}`$.

## 5. The packed check

It is the check of majority Moulin on a sum of two inner products: a *first part* $`(\vec{\mathsf{x}}, \vec{\mathsf{y}})`$ for the packed relations, on $`S`$ at degree $`\bar{f}`$, and a *second part* $`(\vec{\mathsf{x}}', \vec{\mathsf{y}}')`$ for $`u'`$, on $`W`$ at degree $`f`$. $`M`$ is the larger of the two lengths. The coins, one more coin $`\varsigma \in \mathbb{E}`$ for the slots, the masks $`\hat{h}`$ and $`(\mathsf{x}'_0, \mathsf{y}'_0)`$ are output values, and $`(\mathsf{x}_0, \mathsf{y}_0)`$ is packed. Each Comb has a blind of its own in the extension field: packed for the list on $`S`$, an output value for each list on $`W`$. $`\mathcal{D}`$ lists the coins. Every party makes every test but Auth, which signers make.

1. *Weigh.* List $`\gamma_c, \varsigma, \gamma_q`$, test Form, Own and Fit over $`\mathcal{D}`$, and test $`\varsigma \ne 0`$. Number the logged relations $`\iota = 1, 2, \dots`$, one number for each relation on each polynomial (two for a square, and consecutive numbers for the $`\mathsf{c}`$ products of a mixed unit), and then the values of $`u'`$. Relation $`\iota`$ weighs $`\gamma_c^\iota \varsigma^{h+1}`$ in slot $`h`$, and a value of $`u'`$ weighs $`\gamma_c^\iota`$.
2. *First part.* It lists the products as before, with $`\gamma_c^\iota`$ on the first factor, and $`\mathsf{c} + 1`$ more pairs for the linear terms on $`S`$. The first is $`(\sum_\iota \gamma_c^\iota \mathsf{lin}_\iota, 1)`$, where $`\mathsf{lin}_\iota`$ is the linear term of relation $`\iota`$ less its packed result ($`-1`$ in each slot for $`\bar{\varrho}\varrho = 1`$, and no result for mixed products). Pair $`i`$ of the last $`\mathsf{c}`$ is $`(-\sum \gamma_c^{\iota} \langle\text{result}\rangle_i, \Upsilon_i)`$, summed over mixed units with $`\iota`$ the unit's first number. $`\Upsilon_i`$ is the public polynomial of degree below $`\kappa`$ whose slot $`h`$ holds entry $`\mathsf{c}h + i`$ of $`\mathbf{H}^{-1}(\gamma_c^{i'}\varsigma^{h'+1})_{\mathsf{c}h' + i'}`$, divided by $`\varsigma^{h+1}`$, with spare entries left unmixed.
3. *Target.* $`[\mathsf{z}]`$ is held by $`W`$. It sums $`\gamma_c^\iota\varsigma^{h+1}`$ times each result that lies on $`W`$ or in a common part, plus the $`\mathsf{z}`$ of the second part.
4. *Folds.* At each point $`\epsilon`$ of a fold, $`\mathsf{H}(\epsilon) = \sum_h \varsigma^{h+1}\langle\vec{\mathsf{X}}(\epsilon), \vec{\mathsf{Y}}(\epsilon)\rangle_h + \langle\vec{\mathsf{X}}'(\epsilon), \vec{\mathsf{Y}}'(\epsilon)\rangle`$. Party $`i`$ forms the first inner product $`\mathsf{H}_1^{(i)}`$ on its shares and, if it lies in $`\mathcal{D}`$, the second, $`\mathsf{H}_2^{(i)}`$, and sends $`L^{\varsigma}_i \mathsf{H}_1^{(i)} + L_i(\mathsf{H}_2^{(i)} - \hat{h}_\epsilon^{(i)})`$ plus a pad over $`S`$. Here $`L^{\varsigma}_i = \sum_h \varsigma^{h+1} L_{i,h}`$, with $`L_{i,h}`$ the Lagrange weight of $`i`$ in $`S`$ at slot $`h`$. Both parts fold at the same coins.
5. *Open.* Each party lists $`\mathsf{x}, \mathsf{y}`$ and $`\mathsf{Comb}`$ over all dealt working values and all shares returned to $`S`$, which must Fit degree $`\bar{f}`$ over $`S`$. Each signer adds $`\mathsf{x}', \mathsf{y}', \mathsf{z}`$, $`\mathsf{Comb}`$ over all output values modulo $`P`$ and all shares returned to $`W`$, and $`\mathsf{Comb}`$ modulo $`q`$ on $`\gamma_q`$ over all output values but $`\gamma_q`$ itself, whose listed shares step 1 tests. No $`\mathsf{Comb}`$ counts its own blind among the values. These lists must Fit degree $`f`$ over $`W`$. Test $`\sum_h \varsigma^{h+1}\mathsf{x}_h\mathsf{y}_h + \mathsf{x}'\mathsf{y}' = \mathsf{z}`$.

The weighed error is a polynomial in $`\gamma_c`$ and $`\varsigma`$ with one monomial for each relation and slot, so errors cannot cancel.<sup>measured: [play](../code/experiments/attacks-moulin-helped/variants/signs-slot-coin.out), [toy](../code/calc/moulin/majority-engine.py)</sup> The bound of the unpacked check holds unchanged, for all shares but those of $`\gamma_q`$.<sup>[Lean](../lean/MoulinMajority/Main.lean#L24 "MoulinMajority.check_sound")</sup> No test reads a full-degree mask: a false mask, offset, sum or returned share is an error in an opened value or a share, which step 5 meets.<sup>[measured](../code/calc/moulin/majority-engine.py)</sup>

## 6. Commit point and failures

A helper waits for the reply of round 17 and makes its tests, or discloses if the coordinator asks in its place. If the tests pass, it erases all its secrets of the batch in one step with the echo *committed*, keeps its stored share, and ends, with no reply. A signer passes only on tags from all of $`S`$; without this rule and the sealed layer, one batch at 17 of 25 gives the key to two corrupt signers.<sup>[measured](../code/experiments/attacks-moulin-helped/variants/disclosure-helpers-count.toml)</sup> From round 19 on, messages, lists, tags and tests are those of $`W`$. A complaint may still name any other party of the task's $`S`$, and is a dispute pair. So a helper whose last tags are false stands in a pair.<sup>measured: [test](../code/experiments/attacks-moulin-helped/tests/blame.rs), [run](../code/experiments/attacks-moulin-helped/variants/blame-complaint.out)</sup>

The batch needs all $`m`$ parties up to round 18. A helper that misses a deadline or refuses enters $`\mathsf{Late}`$ like a signer, counts among the $`e`$ parties of the bound on failed sets, and can lower $`\kappa`$. An approval that names a signer set names $`W`$. A false sum, share or root may show as late as round 17. False sums that still fit shift a dealt value by an amount that the coordinator knows, which does no harm and need not show.<sup>[measured](../code/calc/moulin/majority-engine.py)</sup> Without the sealed layer a coordinator alone can lead a helper through all its rounds,<sup>[measured](../code/experiments/attacks-moulin-helped/tests/disclosure/main.rs)</sup> and the test Own on the helper's nonce keeps its disclosure to that run: without Own, both helpers at 3 of 5 disclose the run keys of a committed batch, and one signature of that batch gives the key to the coordinator alone.<sup>measured: [run](../code/experiments/attacks-moulin-helped/variants/disclosure-own-nonce.toml), [model](../code/calc/moulin/majority-rules.py)</sup>

## 7. Cost

Megabytes sent, with all parties available, $`m_W = T`$ and the sealed layer.<sup>[computed](../code/calc/moulin/majority-costs.py)</sup>

| | 7 of 10 | 17 of 25 | 67 of 100 | 86 of 128 |
|-|-|-|-|-|
| $`\kappa`$; $`m`$ | 2; 9 | 5; 25 | 16; 97 | 22; 127 |
| batch of 4: busiest signer; helper | 1.78; 1.74 | 0.98; 0.91 | 0.62; 0.53 | 0.60; 0.51 |
| batch of 32: busiest signer; helper | 12.67; 12.50 | 6.44; 6.12 | 2.91; 2.53 | 2.53; 2.14 |
| unpacked batch of 32, busiest signer | 19.98 | 23.77 | 26.06 | 26.29 |
| a later signature, batches of 32, $`p = 0.580`$ | 0.698 | 0.363 | 0.187 | 0.171 |

In a batch of 32 the first part of each party's check covers 3.75 million products at 7 of 10 and 1.53 million at 17 of 25. The second part adds $`2816 \cdot 32 = 90{,}112`$ at a signer (the count $`2816 K`$ of [the appendix on bytes](moulin-majority-bytes.md)), which makes 3.84 and 1.62 million, against 2.31 million unpacked.<sup>[computed](../code/calc/moulin/majority-bounds.py)</sup>
