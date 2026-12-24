# Dealing random values in a stateless threshold signer

The subject here is a sufficient condition under which a stateless threshold signer may generate random values afresh for each request, and two consequences drawn from it. There is no cheap way to replace the seeds of such a signer with a long-term shared key. The only seedless construction we sketch leans on learning with rounding, another studied problem (rung 4a on our ladder of assumptions), and sends 22 to 27 times the bytes of checked seeds. The setting is the one used in [Signers that keep no state](stateless.md) and [stateless signing on checked seeds](stateless-seeded.md).

## Dealing and re-dealing

A stateless party remembers nothing across requests. Its answer to a request is a fixed function of its keys and that request, with the consequence that a coordinator may repeat any request at any point. Still, such a signer needs random masks, and it can obtain them in one of two ways. They can be taken from seeds fixed in advance and checked by their holders, which is how [the stateless signer on checked seeds](stateless-seeded.md) works. Alternatively, the parties can *deal* them: each party computes a random part from its keys and the request at hand, including the messages exchanged in it so far, and the parts are combined into one shared value.

Dealing has a flaw. A repeated request makes every honest party deal the very part it dealt the first time, while a corrupt party may change its part and knows the difference it introduced. We speak of *re-dealing* when this happens. Some openings are secure even under re-dealing, and some are not. Roughly speaking, an opening is secure if its two runs differ only by values the corrupt parties already know, or by a fresh mask. Three cases make this concrete.

## Three cases

### Squares of additively dealt values

The [Gyre circuit](wrapped-response.md) generates shared random bits by opening $`a^2`$ for a shared random $`a`$. Opening publishes the square, but not which of its two roots is $`a`$, and that choice is the bit.

Suppose $`a`$ is the sum of the dealt parts and the request is repeated. The honest parts do not change, a corrupt party adds $`\delta`$ to its part, and the parties open $`(a + \delta)^2`$. The two openings differ by $`2a\delta + \delta^2`$. Knowing $`\delta`$, the corrupt party can solve this difference for $`a`$, and the bit follows. A small-scale test found the bit at 300 of 300 positions.<sup>[measured](../../code/calc/variants/stateless_dealing_rule.py)</sup>

### Squares of multiplicatively dealt values

Multiplicative dealing behaves differently. If $`a`$ is the product of the dealt parts, re-dealing multiplies $`a^2`$ by a factor known to the corrupt party, and the square reveals nothing. None of this protects the bit. A corrupt party that negates its part flips the bit and leaves the square unchanged. Opened twice, a mask built from such bits reveals them. In a small-scale test the squares were equal across the two runs and the bit was obtained from them at only 166 of 300 positions; the value masked by a *slot* of such bits (a uniform residue and its binary digits, each secret-shared) was recovered at 300 of 300.<sup>[measured](../../code/calc/variants/stateless_dealing_rule.py)</sup>

### Masks dealt too early

The third case is one of timing. The parties compute on the bits of a shared value by opening the value minus a slot. Every value on which the masked value depends must be fixed before the slot is dealt. Otherwise, by returning a false earlier value, a coordinator makes one mask cover two different values, and their difference can be read off the two openings. In a test at small scale, without any check between runs, 27 runs with a coordinator returning false values revealed all 1,280 coefficients of a nonce.<sup>[measured](../../code/calc/variants/stateless_dealing_rule.py)</sup>

## A sufficient condition

Re-dealing changes the opened value in each case. The next condition says when that change is harmless.

**Rule.** An opening is secure under re-dealing if its change is fixed by public values together with the changes the corrupt parties themselves make, or if the two runs have already diverged when its mask is dealt.

The square of an additively dealt value breaks the first condition, because its change, $`2a\delta + \delta^2`$, depends on $`a`$. The early slot breaks the second. The rule splits the steps of the circuit that open a structured value, among them the opening of a square above, into two groups:

- Passing: additive masks, whose change is the change the corrupt party made; the opening of a square or of a multiplicative mask whose dealt parts are multiplied; slots that each dealer deals in full, bits and all, with the residue formed from the bits, the bits checked to be bits and the dealers' slots afterwards added together by binary adder circuits. Any of these passes only if it is dealt after the masked value and the coefficient of the mask are fixed.
- Failing: squares and multiplicative masks of values whose parts are added; bits that are combined by XOR, or obtained from dealt squares, and read as the binary digits of one number; any mask that is dealt before the value it covers has been fixed.

The condition is sufficient. The argument for it is written up as a [sketch](../../proofs/stateless-dealing.md#the-rule), and [a test script](../../code/calc/variants/stateless_dealing_rule.py) runs through each case, those that pass and those that fail, with a control.

## A long-term key does not replace seeds

For a signer that produces one signature per message, the values going into the signature need to be *canonical* (determined by the keys and the message, independent of which parties take part). Dealt values are not, because what gets dealt depends on which set of parties does the dealing. The values in a signature come from elsewhere: from seeds, from proofs, or from a pseudorandom function evaluated inside the signer, the three sources we know of. A value whose only use is to feed a step that opens a structured value may come from these sources or, alternatively, be dealt under the rule.

At first sight, a Shamir-shared long-term key $`\mathbf{k}`$ is a cheap source of canonical values. From a label $`\ell`$ and a hash function $`G`$, each party computes its share of $`\zeta = \langle G(\ell), \mathbf{k} \rangle`$, with no message and no dealing involved. The value is canonical, and because the shares outnumber those that reconstruction requires, the redundant points of the sharing check it. One key would do the job of the seeded signer's hundred seeds.

The difficulty is that $`\zeta`$ is linear in $`\mathbf{k}`$ and that on every attempt the Gyre circuit opens $`\psi = \xi + 8c\mathbf{s}_1`$, with $`\xi`$ the mask and $`c`$ the challenge. Once the mask is set to $`\xi = \zeta`$, linear algebra extracts $`\mathbf{k}`$ and $`\mathbf{s}_1`$ from about three attempts for a key of 1,536 coefficients. In a full-size test, three attempts produced all 2,816 values.<sup>[measured](../../code/calc/variants/stateless_dealing_rule.py)</sup> Linearization extends this to any opening that is a fixed polynomial of low degree in $`\zeta`$.<sup>[sketch](../../proofs/stateless-dealing.md#the-rule)</sup>

Rounding, the device used by the key-homomorphic pseudorandom functions of [Boneh, Lewi, Montgomery and Raghunathan, 2013](https://eprint.iacr.org/2015/220), would make $`\zeta`$ pseudorandom. Rounding needs slots, and of these only the ones that each dealer deals in full and that adder circuits combine satisfy the rule. [Escudero et al., 2020](https://eprint.iacr.org/2020/338) make edaBits in this way. Such a slot costs between 610 and 760 multiplications, depending on the adder circuits.<sup>[computed](../../code/calc/variants/stateless_dealing_costs.py)</sup>

## A seedless construction

Seeds checked by their holders continue to cost the fewest bytes, and [Frazil with no state](../test-hidden/frazil-stateless.md) is constructed from them. Canonical values can also be obtained without seeds. They can come from a pseudorandom function on a committed key with a proof accompanying every dealt value, as bits proved from committed keys do, or from a pseudorandom function inside the signer, evaluated on the shared $`\zeta`$ of the previous section. We sketch a construction of the second kind. It forms the nonce by rounding $`\zeta`$ on slots to $`(q - 1)/8`$ values, and it runs the rejection tests in secret. When 25 parties take part, eight of them statically corrupted and all of them responding, a party sends 22 to 27 times as many bytes as checked seeds cost, excluding headers and tags. The exact factor depends on the adder circuits.<sup>[computed](../../code/calc/variants/stateless_dealing_costs.py)</sup>

The construction exists only as a sketch, and [a test](../../proofs/stateless-dealing.md#what-dropped-rules-give-away) that runs its input tables comes with it. The problem assumed hard is learning with rounding from $`q`$ to $`p`$ values, where $`q/p \approx 8`$. That factor of eight is the one used in the rounding above. On our ladder of assumptions, rung 1 holds the standards themselves and rung 2 the lattice problems of ML-DSA-65. Learning with rounding sits on rung 4a, being a different problem that has been studied. In this construction a key share has [61 ring elements](../../proofs/stateless-dealing.md#limits-and-attacks), or 45 kB when each coefficient is stored in 23 bits. The weakest point is the checks. Over a field of degree 8 their security comes to [about 162 bits per hash query](../../proofs/stateless-dealing.md#limits-and-attacks), short of the level of a stock key. A field of degree 16 closes this gap. The assumption then binds, at [about 192 bits](../../proofs/stateless-dealing.md#limits-and-attacks) under the attack of Arora and Ge, 11.5 bits short of a stock key counted in gates.<sup>estimated</sup>

Under one version of the rules, the construction gives one signature per message, the same one however often it is asked. Key generation is idealised: a trusted dealer performs it and also samples the long-term key $`\mathbf{k}`$.<sup>[sketch](../../proofs/stateless-dealing.md)</sup> Because checked seeds play no part in the construction, [the bound on seeds](stateless-seeded.md#smaller-signing-quorums) does not exclude it for 17 live parties. Whether it tolerates parties that stop responding is an unanswered question. If some party disputed a dealing, that dispute would need resolving, and a stateless signer lacks the memory to resolve it. The set of dealers would also have to enter the history before they deal, since a set named after the dealing reveals the masked value.<sup>[measured](../../code/calc/variants/stateless_dealing_rule.py)</sup>

## Related work

Re-dealing suffers from the reset problem known from [resettable protocols](../../references.md#cggm00). Here the problem appears in the dealing of masks.

Masked-opening evaluations of residue symbols ([Grassi et al., 2016](https://eprint.iacr.org/2016/542); [Cascudo and Schnyder, 2021](../../references.md#cascudo-schnyder)) open a value hidden by a shared random mask. A stateless signer that deals this mask as a sum of parts breaks the rule, as the additively dealt square also does. If the parts are multiplied instead, the opening still reveals whether the value is zero, a case that both papers handle.

The lemmas, the attacks, the seedless construction and its security claim are collected in [the proof notes](../../proofs/stateless-dealing.md).
