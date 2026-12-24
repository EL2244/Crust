# Nunatak: what a digit-serial adder must send

This page gives a lower bound on the communication of adders shaped like Nunatak's. It presupposes [section 2.3](nunatak.md#23-the-adder-for-one-coordinate) and [Lemma 8](nunatak.md#28-can-a-place-cost-under-four-bits) from Nunatak's proofs.

Two signers in Nunatak hold indices $`x`$ and $`y`$, and a third party, the dealer, knows both. The signers add their own summand to $`x + y`$. With the dealer's help they learn the carries under masks, while neither signer learns the other's index. The adder in section 2.3 works digit by digit. The dealer speaks only at the start and sends each signer one message. After that, each signer locally computes its share of the masked next carry, and the two signers swap these shares. We bound the communication, counted in bits, of any adder built this way.

An adder of this form must send at least $`3.78\log_2 P - 4.8`$ bits to compute the carry out of $`P`$ cells, for all mixed radices. That comes to about four bits for each binary place. For $`P = 2^{16}`$, where every radix is a power of two, the bound rises to 59, and Nunatak's adder sends 61 bits up to its first top bit.

The bound is information-theoretic. It holds for parties that run the protocol as specified, with perfect privacy and perfect correctness. It limits the bits sent by the dealer, by each signer and by all three together. Section 1 defines the class of adders. Section 2 proves the bound and shows that, for the complete adder of section 2.3, the dealer's form of the bound holds with equality. Section 3 evaluates the bound.

## 1. The class

Fix radices $`R_0, \dots, R_{h-1} \ge 2`$ with product $`P`$. The dealer $`D`$ shares one random string with $`E_1`$, which fixes an index $`x \in \mathbb{Z}_P`$, and one with $`E_2`$, which fixes an index $`y`$. The signers share a third string, $`D`$ may draw coins, all four are independent, and both indices take all values. A signer's own coins count as a part of its string with $`D`$. Let $`a_0, \dots, a_{h-1}`$ be the digits of $`a = x + y \bmod P`$. A protocol is *digit-serial* if schedules and lengths of messages are fixed and four conditions hold.

1. $`D`$ speaks first and once, with $`M_1`$ to $`E_1`$ and $`M_2`$ to $`E_2`$. *View* means the view after this message.
2. The view of $`D`$ fixes mask bits $`m = (m_1, \dots, m_h)`$. The pair $`(y, m)`$ is independent of the view of $`E_1`$, the pair $`(x, m)`$ is independent of the view of $`E_2`$, and in both pairs $`m`$ is uniform and independent of the index.
3. For each digit $`i`$, each $`r \lt R_i`$ and each bit $`e`$, the signers compute from their views XOR shares of $`f_{i,r,e} = [a_i + r + (e \oplus m_i) \ge R_i] \oplus m_{i+1}`$. For $`i = 0`$ there is no $`e`$, and $`f_{0,r} = [a_0 + r \ge R_0] \oplus m_1`$.
4. On each fixed summand with digits $`r_i`$, both signers learn the masked carries $`e_1 = f_{0,r_0}`$ and $`e_{i+1} = f_{i,r_i,e_i}`$ from messages between them.

The masks are *from halves* if $`m = m^{(1)} \oplus m^{(2)}`$ for uniform parts $`m^{(1)}`$ and $`m^{(2)}`$ of the two strings, independent of the indices, and the view of each signer is independent of the other's index and half together.

With uniform seeds, as in [Lemma 5](nunatak.md#27-the-adder-and-its-check-realize-the-functionality), the adder of section 2.3 is digit-serial up to its first top bit. There $`x`$ and $`y`$ are the low $`b`$ bits of $`I_A`$ and $`I_B`$, each dealt bit has its own pad, the masks of the steps are sums of halves, and the formulas of its steps hold for each $`e`$. In the bits of that section the last mask is $`m_h = a_b`$, which the top bit $`A_b`$ or $`B_b`$ makes uniform, and $`e_h = t_b`$.

## 2. The bound

**Theorem.** In a digit-serial protocol $`D`$ sends at least $`R_0 - 3 + \sum_{i \ge 1}(2R_i - 2)`$ bits and each signer at least $`h`$. So the three parties send at least

```math
R_0 - 1 + \sum_{i \ge 1} 2R_i \ \ge\ \theta_3\log_2 P - 4.8, \qquad \theta_3 = 6/\log_2 3 = 3.7855\ldots
```

bits. With masks from halves $`D`$ sends at least $`R_0 - 1 - [P \text{ even}] + \sum_{i \ge 1}(2R_i - 2)`$ bits, and a protocol meets this bound.<sup>proof</sup>

*Proof.* Let $`f(a, m)`$ list all $`n = R_0 + \sum_{i \ge 1}2R_i`$ functions of condition 3.

*The form of a sum.* For $`i \ge 1`$ put $`v = R_i - 1 - r`$. Then $`f_{i,r,e} = [a_i \gt v] \oplus [a_i = v]\,(e \oplus m_i) \oplus m_{i+1}`$. Take as a basis for digit $`i`$ the functions $`f_{i,r,0}`$, with coefficients $`\lambda_{i,v}`$, and $`f_{i,r,0} \oplus f_{i,r,1} = [a_i = v]`$. Let $`\Lambda_i`$ be the sum of the $`\lambda_{i,v}`$, and $`\Lambda_0`$ that of the coefficients of the $`f_{0,r}`$. A sum of components of $`f`$ is

```math
\sum_{i=1}^{h} m_i w_i(a) \oplus \varphi(a), \qquad w_i(a) = \lambda_{i,a_i} \oplus \Lambda_{i-1} \ (i \lt h), \qquad w_h = \Lambda_{h-1}, \qquad \varphi(a) = \sum_{i \lt h}\varphi_i(a_i) .
```

Given the $`\lambda_{i,v}`$ and $`\Lambda_0`$, the other coefficients are in bijection with the lists $`(\varphi_i)`$ that have $`\varphi_0(0) = 0`$, since the thresholds $`[a_0 \ge v]`$ for $`1 \le v \lt R_0`$ are a basis of the functions that vanish at 0, and $`f_{0,0} = m_1`$. If $`\varphi(x + y)`$ has the form $`g_1(x) \oplus g_2(y)`$, then $`\varphi(x + y) = \varphi(x) \oplus \varphi(y) \oplus \varphi(0)`$. So $`\varphi \oplus \varphi(0)`$ is a homomorphism from $`\mathbb{Z}_P`$ to $`\mathbb{F}_2`$, which is zero or, for even $`P`$, the parity. It fixes $`\varphi_0`$, and each other $`\varphi_i`$ up to a constant. The parity is a sum of functions of single digits. Hence such $`\varphi`$ leave $`[P \text{ even}] + h - 1`$ free bits.

*The dealer.* Fix the signers' common string, and let $`v_1, v_2 \in \mathbb{F}_2^n`$ be their shares. By condition 2, given $`(x, y, m)`$ the distribution of $`v_1`$ reads $`x`$ alone and that of $`v_2`$ reads $`y`$ alone, while $`v_1 \oplus v_2 = f(x + y, m)`$. As in the proof of Lemma 8, the distribution of $`v_1`$ is then invariant under each $`f(a, m) \oplus f(a, m')`$ and each second difference in $`x`$ and $`y`$. A vector of coefficients annihilates all these only if $`w = 0`$ and $`\varphi`$ is as above. If $`w = 0`$, the bit $`\Lambda_0`$ fixes all $`\lambda_{i,v}`$, so the annihilator has dimension $`h + 1`$ at most. Given $`(x, y, m)`$ either view fixes $`v_1`$, so the views share $`n - h - 1`$ bits of information at least. Given $`(x, y)`$ the signers' strings from $`D`$ are independent, so the views share at most $`H(M_1) + H(M_2)`$, and the condition on $`m`$ adds $`h`$ at most. So $`H(M_1) + H(M_2) \ge n - 2h - 1`$.

*The signers.* Each $`e_i`$ is $`m_i`$ plus the true carry, which $`x`$, $`y`$ and the summand fix. So $`(e_1, \dots, e_h)`$ is uniform given the view of $`E_2`$, while this view and the messages of $`E_1`$ fix it. The same holds with the signers exchanged. Over integers $`R \ge 2`$ the ratio $`2R/\log_2 R`$ is least at $`R = 3`$, where it is $`\theta_3`$, and $`R - 1 - \theta_3\log_2 R`$ is least at $`R = 5`$, where it is $`-4.79`$.

*Masks from halves.* Apply Lemma 8 with $`\alpha = (x, m^{(1)})`$ and $`\beta = (y, m^{(2)})`$. The annihilator of its space $`\mathcal{S}`$ holds the sums of the form $`g_1(\alpha) \oplus g_2(\beta)`$. A second difference in $`m_i^{(1)}`$ and $`y`$ shows that each $`w_i`$ is constant, which leaves $`h`$ free bits: $`\Lambda_0`$, and one common value of the $`\lambda_{i,v}`$ for each $`i \ge 1`$. Then $`\varphi`$ is as above. So $`\dim\mathcal{S} = n - 2h + 1 - [P \text{ even}]`$. The dealer meets this by dealing one bit, under a pad of its own, for each function in a basis of the components modulo such sums. $`\square`$

For many coordinates, let the lists of indices jointly take all values, and let condition 2 hold for the lists of all indices and all masks. Then the same proof gives the sum of the bounds. The new nonces of a batch meet this.

**Corollary (the whole adder).** Let $`P = 2^b`$ and $`\nu \ge 2`$, and let $`x`$ and $`y`$ take all values in $`\mathbb{Z}_{2^{b+\nu}}`$, with the digits $`a_i`$ read from the low $`b`$ bits of their sum. Let conditions 1 and 2 hold for these indices and for $`m_1, \dots, m_{h-1}`$, and condition 3 for $`i \lt h - 1`$. Let the signers also compute shares of each top bit $`s_j`$ by the formulas of item 4 of section 2.3, for each summand, each $`e`$ and each value of the bits $`t_j`$. Then $`D`$ sends at least $`R_0 - 2 + \sum_{i \ge 1}(2R_i - 2) + \nu`$ bits. The adder of section 2.3 meets these premises and deals exactly this number in each mix of steps, $`2b + \nu`$ in the specified one (a first digit of three places, then binary steps).<sup>proof</sup>

*Proof.* The formulas for $`s_{b+1}`$ at $`t_b = 0`$ and $`t_b = 1`$ differ by the carry into place $`b`$ and a public bit. So by local sums the signers hold shares of all functions of condition 3 with $`m_h`$ left out, and of the $`\nu`$ top bits of $`x + y`$. Take the dealer's step on this list of $`n + \nu`$ functions. In the annihilator $`\Lambda_0`$ again fixes all $`\lambda_{i,v}`$, and the rest is a constant or a constant plus the parity, so the top bits have coefficient zero. Its dimension is $`h + 1`$ at most, and the condition on masks adds $`h - 1`$, which leaves $`n + \nu - 2h`$. In the adder $`E_1`$ gets no bit, and each bit to $`E_2`$ has its own pad. It deals $`b + \nu - 1`$ carries, one or four products for the first digit, and one or four for each step. $`\square`$

## 3. What it says

With masks from halves, there is a protocol that sends at most two bits more than the bound in the first display. A digit of radix $`R`$ beyond the first therefore costs $`2R`$ bits. Normalised to one binary place, this is 4 for $`R = 2`$ and for $`R = 4`$. For $`R = 3`$ it is 3.786, the smallest value.

Up to its first top bit, Nunatak's adder sends $`4b - 3`$ bits, which comes to 61 when $`b = 16`$. With $`2^{16}`$ cells every radix is a power of two, so each digit after the first needs no fewer than 4 bits per place, and taking $`2^k`$ as the first radix yields $`2^k - 1 + 4(16 - k) \ge 59`$, attaining equality for $`k = 2`$ and 3. Whenever there are at least $`2^{16}`$ cells, the theorem demands 56 bits, because $`16\theta_3 - 4.8 \gt 55.7`$; its sum reaches 56 with $`R_0 = 5`$, eight radix-3 digits and one radix-2 digit (65,610 cells). Once the top bits are included, the adder's dealer sends $`2b + \nu`$ bits in the specified mix of steps, the least the corollary permits.

The bound concerns the adder and does not extend to the check of section 2.6. It is limited to parties that run the protocol as specified. Its assumptions are perfect privacy and correctness, no message within a digit, and formulas valid for all values of $`e`$ and $`t_j`$, whether or not those values occur. For adders outside this class, [the bound for free seeds](lower-bounds/joint-seeds.md#1-helpers-with-free-shared-seeds) is the only one that we know.
