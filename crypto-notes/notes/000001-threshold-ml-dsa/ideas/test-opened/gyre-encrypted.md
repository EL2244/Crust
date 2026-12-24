# Encrypted Gyre: the public test on an encrypted seed

Encrypted Gyre enables $`T`$ of $`N \le 128`$ parties to sign for the stock ML-DSA-65 verifier under a single long-term key, tolerating $`T - 1`$ static corruptions and a corrupt coordinator. The security argument, a sketch, does not program the hash. Gyre's circuit is evaluated on Graupel's FHE preprocessing, and a dealer sets up the key in a single deal. The construction draws on [the wrapped response](wrapped-response.md) as well as [Graupel](../test-hidden/graupel.md).

In Gyre, the response is opened wrapped modulo a public number $`M`$, and ML-DSA's rejection test is carried out publicly. Its proof transforms any forger into a forger against a stock signer (one following FIPS 204 without modification), for every hash function. Gyre's expense lies in its circuit. An attempt, that is, one nonce used with one challenge, requires many secure multiplications. All of them precede the message, and most merely generate random integers along with their bits. With a dishonest majority and no helpers, each such multiplication requires communication, which makes [Gyre in that setting](../test-hidden/moulin-steps.md) heavy.

Graupel obtains its randomness without communication. Every party evaluates one circuit under threshold FHE on an encrypted seed, and the only messages are decryption shares. Encrypted Gyre applies the same approach to the Gyre circuit.

## Values drawn for each attempt

For every attempt, the preprocessing samples four kinds of secret values, all built from uniform integers on exact ranges.

- A value $`\mathbf{y}_0`$, uniform below $`M = 2^{20} - 2^{10}`$, which gives the nonce $`\mathbf{y} = \mathbf{y}_0 - M/2 - \mathbf{m}`$ with the mask $`\mathbf{m}`$ below. Since the response $`\psi = \mathbf{y}_0 + c\mathbf{s}_1 \bmod M`$ wraps, it can be opened. Because this $`M`$ is within 0.1% of the range of the signature's $`\mathbf{z}`$, no low bits need to be dropped.
- A dither $`\mathbf{u}`$ made of secret digits smaller than 16. Gyre operates on the commitment multiplied by 16, $`\mathbf{x} \approx 16\mathbf{w}`$, whose low bits are filled by the dither.
- A mask $`\mathbf{R}`$ for $`\mathbf{x}`$, uniform modulo $`q`$. The parties open the difference $`\mathbf{D} = \mathbf{x} - \mathbf{R}`$, and an encrypted comparison of the bits of $`\mathbf{R}`$ against the public $`\mathbf{D}`$ produces $`\mathbf{w}_1`$, the portion of the commitment that enters the hash.
- Two short masks $`\mathbf{m}`$ and $`\mathbf{m}'`$ that keep rejected attempts from leaking the key. The response has $`\mathbf{m}`$ subtracted from it at the end.

Hence the circuit requires integers below $`M`$ (20 bits) and below $`q`$ (23 bits), each accompanied by its bits, whereas the seed supplies residues modulo a small prime.

## Random integers with their bits

Each plaintext slot (one position of a packed ciphertext) receives from the seed six pseudorandom residues modulo the plaintext prime $`P = 769`$. The conversion from these residues to the integers above proceeds in three steps. Bits are first extracted from the residues. These bits are then lifted to a modulus at which their weighted sums are exact integers. Finally, the integers are rescaled to the moduli in use.

### Bit extraction

The range from $`0`$ through $`768`$ is split into 32 intervals of 23 consecutive values, with $`769 - 32 \cdot 23 = 33`$ values left over. Which interval a residue falls in determines five uniform bits, each of which a polynomial computes as a sign $`\pm1`$. For the sixth residue, which supplies the masks, the split is into 36 intervals, with 49 values remaining. Residues falling among the leftover values cannot be used. The same holds for an integer equal to or above $`M`$ or $`q`$, which is possible because $`M`$ and $`q`$ sit just under $`2^{20}`$ and $`2^{23}`$. Each slot carries one flag marking these cases, and the flags are opened publicly. The parties skip flagged slots (roughly a quarter of all slots) and assign the remaining ones to attempts. The values held in a flagged slot depend on ciphertext noise. Such a slot must never be opened.

The leftover range is deliberately wide. Intervals of 24 would leave just one residue over. If each residue were then flagged individually, every flag would amount to an exact equation on the seed (read at 48 entries). A flagged range of at least 33 residues sidesteps this.

### Lifting

A 20-bit integer does not fit in a sum modulo 769. Signs, however, can be transferred to a larger modulus. If $`\sigma = \pm1`$ modulo $`P^e`$, then $`\sigma(3 - \sigma^2)/2`$ is the same sign modulo $`P^{2e}`$, a step also used in [digit extraction](https://eprint.iacr.org/2022/1364). Analogously, a degree-five polynomial triples the exponent. Three short polynomials lift signs from $`P`$ to $`P^3`$, $`P^6`$ and $`P^{11}`$, and weighted sums of signs taken modulo $`P^{11}`$ are exact integers. The plaintext space is defined modulo [an ideal](https://eprint.iacr.org/2024/1587) dividing $`P^e`$. In the ring, this ideal is a power of one prime factor of $`P`$, of size about $`\sqrt{P}`$. Since the factor is small, the noise added by each lift is low.

### Rescaling

A ciphertext encodes the integer $`x`$ as the fraction $`x/P^{11}`$ of its modulus. Multiplication by a public integer $`k_m`$ converts it to a fraction with denominator $`m`$, and this works for any $`m`$ coprime to $`P`$. $`m`$ equals $`M`$ for the response and $`q`$ for the commitment. Toy numbers make the mechanism concrete. Replace $`P^{11}`$ by 1,000, set $`m = 7`$ and multiply $`x = 3`$ by $`k_m = 857`$. The fraction is then $`2{,}571/1{,}000`$, equal to 0.571 modulo 1 and very close to $`4/7`$. In $`4/7`$ the numerator 4 equals $`3 \cdot 6`$ modulo 7. Because 6 is public and invertible modulo 7, this numerator identifies $`x = 3`$ modulo 7.

More generally, choose $`j_m`$ such that $`j_mP^{11} \equiv 1 \pmod m`$ and define $`k_m = (j_mP^{11} - 1)/m`$, so that

```math
\frac{xk_m}{P^{11}} = \frac{xj_m}{m} - \frac{x}{mP^{11}} .
```

Reduced modulo 1, the first term encodes $`xj_m \bmod m`$, from which $`x \bmod m`$ follows. The second term is negligible. To keep its decryption share from leaking anything further, each party adds smudging noise to it. That noise also covers the second term and the error in the ciphertext.

Rescaling lets the response wrap modulo $`M`$ and the commitment be computed modulo $`q`$, and comparisons continue to be made modulo $`P`$. Each circuit evaluation, known as a *group*, handles four attempts. The figure below depicts the three steps. In the drawing, the gap between the rescaled value and the nearest multiple of $`1/m`$ is exaggerated; in reality it is much smaller than the noise.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-gyre-lift-dark.svg">
  <img src="../../figures/side-gyre-lift.svg" width="640" alt="An encrypted residue modulo 769 falls in one of 32 intervals, which gives five bits, or in the leftover range, which is flagged and skipped. The bits are lifted and add up to an exact integer x. Rescaling puts x beside a multiple of 1/m for any modulus m, and smudging noise covers the gap.">
</picture>

## Signing

This protocol adopts two rules from Graupel. A party never decrypts anything it has not computed itself. Each decryption share carries a zero-sum mask keyed by the party's *view* (its transcript of the session), so that nothing but sums is revealed. Hashing the message into the view is mandatory, since otherwise $`\mathbf{w}_1`$ is opened on split messages.

1. **Coin** (two rounds). The parties commit to their shares of a coin and open them. Next they evaluate the groups selected by the coin.
2. **Flags.** The flags are opened, and attempts receive the slots that carry no flag.
3. **Masked commitment.** Each party sends its share of $`\mathbf{D}`$, masked by its token (described below). The first check coin is then opened.
4. **Flag check.** A party proceeds only if its token comes back to it. After that, it compares $`\mathbf{R}`$ with the public $`\mathbf{D}`$ under encryption.
5. **After the message** arrives, a party goes on only if its application approves this message for this key and signer set. Then $`\mathbf{w}_1`$ is opened, and hashing it in the clear gives the challenge $`c`$.
6. **Opening $`\psi`$ and $`\chi = \mathbf{R} - 16c\mathbf{s}_2`$.** Combining $`\chi`$ with $`\mathbf{D}`$ produces Gyre's second wrapped value $`\psi' = \mathbf{x} - 16c\mathbf{s}_2`$. Every party runs the test itself, on the values in its own view. A failure sends the protocol back to step 5 with the next attempt. A party marks an attempt as used in the act that sends its share in step 5, and never reuses it, since two challenges on one $`\mathbf{y}_0`$ give $`\mathbf{s}_1`$.
7. **On a pass,** the masked shares of $`\mathbf{m}`$ are sent by each party, and the second check coin is opened.
8. **Claim check.** Each party tests the opened shares of the coin against their commitments, computes the check described below on the claims in its own view, and sends the string that masks its share under it. The coordinator unmasks $`\mathbf{m}`$ and outputs $`\mathbf{z} = \psi - M/2 - \mathbf{m}`$ along with the hints of the signature.

The coordinator's honesty is verified in steps 4 and 8.

## Checking the coordinator

The coordinator sums the shares, and it may report false values. For that reason the values it returns are treated as *claims*. The opening that puts the key at risk is the last one, in step 7, where the masks $`\mathbf{m}`$ of rejected attempts reveal the key. No party should release its share of $`\mathbf{m}`$ unless every claim for that attempt was correct.

The mechanism comes from Graupel's [conditional release](../test-hidden/graupel-lock.md), an LWE mask that is computed under encryption and vanishes only if an encrypted error is zero. Each party masks its share of $`\mathbf{m}`$ with a short string that is new to every session, and sends that string under the conditional release. Were a string reused, a release opening in one session would unmask the share of $`\mathbf{m}`$ in a second session, one whose release had stayed shut because of a false claim on a rejected attempt.

The error here is built from four linear identities modulo $`q`$ that bind the claims to ciphertexts held by the parties. One of them is $`\psi = \mathbf{y}_0 + c\mathbf{s}_1`$. If the flags are correct and the claims lie below $`q`$ and pass the test, the identities hold if and only if the claims are correct. The release combines the errors of the identities into sixteen random weighted sums. These fill the slots of one [packed](https://eprint.iacr.org/2020/015) ciphertext, so one secret multiplies all sixteen. If even one sum is nonzero, the primality of $`q`$ makes the mask a module-LWE sample, which hides the string. Graupel works modulo a prime power and needs as many secrets as there are digits.

If the coordinator knew the weights, it could pick false claims with cancelling errors, and such claims would pass. To stop this, the weights come from a *check coin*. Each party commits to one string as its share, and the shares are opened only after the claims have been made, following the MAC check of [SPDZ](https://eprint.iacr.org/2012/642) (section 5.1, Figure 10). The release of a secret under a random combination of encrypted errors is conditional disclosure of secrets, in the form given by [Laur and Lipmaa, 2007](https://eprint.iacr.org/2005/378) (section 5). The test is public, and so the release runs once for every signature. The release checks the claims of the continuing attempt and of no other. With a false claim, the coordinator can make a passing attempt fail, and in this way it can pick which passing attempt signs. Graupel keeps its verdict secret and needs a release for every attempt.

The flags have to be checked separately. Under a false flag an attempt would be assigned invalid values, part of which shows in $`\mathbf{D}`$. If an unusable interval yields a constant, the responses of such attempts give $`\mathbf{s}_1`$. For this, another conditional release, modulo $`P`$, checks the flags once for each batch of groups. Correct flags make it release a *token*, a fresh string contributed by each party. Each party sends its share of $`\mathbf{D}`$ masked with its token and proceeds only if that token comes back to it.

A party also rejects values of $`\mathbf{D}`$ or $`\chi`$ that are $`q`$ or more, and values of $`\psi`$ that are $`M`$ or more. If a party accepted every reply, a value $`D + q`$ would make the release reveal a sign that depends on $`c\mathbf{s}_2`$.

## Security

We sketch the argument. It removes the FHE evaluation along the lines of Graupel's. The zero-sum masks leave only sums visible, and with smudging each sum is a plaintext plus fresh noise. As in [Graupel's theorem](../../proofs/graupel.md#3-the-theorem), this step puts all later terms under the power $`1 - 2^{-12}`$. Ring-LWE and circular security then replace the public table by uniform values. After a false flag the conditional releases keep the token hidden, and after any false claim on an attempt they keep the $`\mathbf{m}`$ of that attempt hidden. The interval indices are uniform under LWE on the seed.

Those steps are meant to bring the game down to that of [Gyre with helpers](gyre-helped.md), in which an honest majority preprocesses for the signers. There the simulator [obtains each accepted attempt](gyre-reduction.md) from a stock signer, while rejected attempts and false claims are left to MLWE.

Assumptions are placed on [a ladder](../ground/assumptions.md) that runs from the standards themselves (rung 1) down to assumptions with no known reduction (4b). The distribution of the signature is argued from the unforgeability of the stock signer with all of $`\mathbf{t}`$ given, for every fixed hash $`H`$ (rung 1) and from three MLWE terms for each attempt, on the same MLWE problem as ML-DSA-65 (rung 2), with one small term bounded for a uniform matrix and taken as [a premise](gyre-reduction.md) for SHAKE128. The mechanism that computes it makes assumptions of the same kind as Graupel's:

- LWE and module-LWE at other sizes, one new instance of which comes from the conditional release modulo $`q`$ (rung 3);
- ring-LWE (4a);
- circular security for the chain of FHE keys, shorter here than in Graupel (4b);
- random oracles for the protocol's own hashes;
- a premise that this circuit is evaluated correctly.

The key is the output of one deal, but a cheater can force new deals, and the bound is multiplied by the number of such deals. Each deal takes a seed of its own: two tables from one seed share keys and errors, and the difference of their rows reveals the signing key. Attempts are limited to $`2^{60}`$ and groups to $`2^{64}`$. A message is considered signed after every honest signer has begun signing it.

The security margin is set by the short masks, [as in Gyre](gyre.md#short-masks): a reduction to the MLWE problem of the key pays for every attempt, and one to MLWE at the masks' own widths (rung 3) pays less.

## Comparison and limitations

Relative to Gyre against a dishonest majority without helpers, the multiplications no longer cost communication. Set against [Graupel](../test-hidden/graupel.md), the argument leaves the hash $`H`$ unprogrammed, though only that one: the coins, the generator and the conditional releases continue to program the protocol's own random oracle, and security against quantum queries to it is an unanswered question. A public test here also succeeds less often than Graupel's does, and signing accordingly takes more attempts and more FHE evaluation. [Nunatak for two signers](nunatak-two.md) does without FHE when two parties sign.

This design shares Graupel's limitations.

- The conditional release fails open. An empty secret, a leaked one, or an incorrect row in the public table that the FHE evaluation uses will release masks undetected.
- Correct evaluation is taken as a premise and is not proved. It covers only ciphertexts whose certified noise bounds lie under fixed thresholds, and, as in Graupel, a party refuses any other, since its error could show the decryption key. The signers' evaluators need to agree bit for bit, and the rate at which a group is refused is not bounded.
- A single cheater forces every attempt to fail and remains unidentified.
- The state is brittle. A batch does not survive the loss of its signer set, copied state reveals the key, and no tally is kept towards the caps.
- Adaptive corruption is open. Key generation without a dealer is unspecified, as is resharing, and the former would need new steps for the table rows that depend on the key.

Moreover, signatures are distinguishable from ones made by a single signer, and accepted attempts expose $`\mathbf{t}_0`$, the low bits absent from a stock public key.

## Variants

When the majority is honest and cheaters are few, the shared seeds of [seeded Graupel](../test-hidden/graupel-seeded.md) supersede the tokens, the conditional releases and the zero-sum masks. From each seed, its holders get a share of the decryption key and of all the noise. Every opening is then a codeword of an error-correcting code, and as long as $`T \le N - f`$ that code decodes even when the shares of $`f`$ cheaters are among its inputs. The variant is stateless. For that reason each group is named by a hash that covers the approved message: with groups prepared ahead, two messages could meet one attempt and give $`\mathbf{s}_1`$. Its argument takes a dealer, single messages with no checked opening, correct evaluation, and the same bits at all parties in the evaluation and in every step around it. The variant is subject to the limitations of seeded Graupel: one wrong response accompanying the correct one can leak a share of the key.

A second setting is an honest majority (eight cheaters at 17 of 25) in which an abort is acceptable, and there [packed points](gyre-packed.md) are even lighter. Were the hash programmed, the masks could be drawn locally, though only with a different test, and Graupel gets to the same game for less. This variant has only been sketched.

## Related work

[*THED*](../../references.md#thed) signs for the stock verifier using threshold FHE. It evaluates the hash in the clear, and its security is proved against passive parties. It also moves bits to a larger plaintext modulus, though over the reals. In section 4.1 it cleans bits of an encrypted PRF, interprets them as BFV plaintexts, recombines them exactly and floods them with noise. The lifting in this design is the exact analogue of that procedure, modulo $`P^e`$.

*Quorus*, one of the [published signers](../published/published-stock.md) for the stock verifier, likewise scales $`\mathbf{w}`$ by 16 in advance. In the ML-DSA-44 case it opens the scaled value under a mask and compares that value with the mask's bits (section 4.3), as this design does. *TALUS* resolves carries ahead of time, while *Beskar* releases under a masked verdict.

The flag, the masked opening and the wrap on encrypted bits are those of [Schoenmakers and Tuyls, 2006](https://www.iacr.org/archive/eurocrypt2006/40040529/40040529.pdf) (section 5), where they run under threshold Paillier. Integers supplied with their bits are [edaBits](../../references.md#edabits), and a bit held modulo several primes is a [maBit](../../references.md#mabits).

The lifting of signs from $`P`$ to $`P^{11}`$ is based on the lifting polynomial of [Halevi and Shoup, 2015](https://eprint.iacr.org/2014/873) (section 5.3), taken in stages as [Geelen et al.](../../references.md#gikv23) do. Over the reals, the cubic and quintic used here are the first two sign polynomials of [Cheon, Kim and Kim, 2020](https://eprint.iacr.org/2019/1234) (section 3.1), and [Drucker et al.](../../references.md#bleach) use the cubic to clean bits, pushing approximate signs back to exact ones. In BFV, [Wahyudi, Solihin and Lou, 2026](https://arxiv.org/abs/2604.19890) take a bit from $`p`$ up to $`p^r`$, and [Choe et al., 2025](https://eprint.iacr.org/2025/1786) square the scale from one cleaning to the next.

The rescaling multiplies by $`k_m`$, i.e. by $`-1/m`$ modulo $`P^{11}`$, which is the folklore passage from low bits to high bits ([Alperin-Sheriff and Peikert, 2013](https://eprint.iacr.org/2013/372), Appendix A). In CKKS, [Kim and Noh, 2025](https://eprint.iacr.org/2024/1638) use rescaling to reduce modulo an arbitrary number. [Lee, Min and Song, 2024](https://eprint.iacr.org/2024/181) give a related construction, changing the plaintext modulus through a prime power and clearing the error by a look-up in bootstrapping (section 3.1).

A secret is released conditionally, under one random combination of several identities, by the technique of [Laur and Lipmaa](../../references.md#cds), which at prime order needs nothing more. The coin opened after the claims is borrowed from [SPDZ's](../../references.md#spdz) MAC check.
