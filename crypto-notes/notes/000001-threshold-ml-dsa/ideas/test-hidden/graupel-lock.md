# The Graupel lock: an LWE mask that vanishes on a true pass

Here we explain how a party in [Graupel](graupel.md) sends its share of the response before the verdict of the rejection test is known, and how that share stays hidden when the attempt is rejected or when the coordinator reports a false opening. The page goes through how the mask is built, how its terms are chosen, where its secrets are stored, the case of an empty or leaked secret, and four variants.

## Setting

Because a rejected response is a noisy linear equation in the key, it must never be revealed. Graupel condenses the rejection test into a single number, which the parties open only under a mask $`r`$. Denote the opened value by $`v`$. The attempt passes when $`v - r`$ lies in a window. Since the accept bit is computed from $`v`$ under encryption, no party knows the verdict when it sends its share of the response.

Opening $`v`$ goes through the coordinator, which may report a false sum $`v'`$. When there are exactly $`T`$ signers and $`T - 1`$ of them are corrupt, there is no spare share with which to check the report. That gives an attack. A false $`v'`$ moves the window and lets rejected attempts pass, with responses biased toward the key.

We use the following notation:

- $`v`$ denotes the true opened value and $`v'`$ the value reported by the coordinator;
- $`\delta = v - v'`$ is the reporting error, which is zero for a true report;
- $`b'`$ is the accept bit evaluated at $`v'`$, and $`1 - b'`$ is the reject bit.

By a *true pass* we mean the case $`\delta = 0`$ and $`b' = 1`$, in which the report is true and the attempt passed.

We aim for a conditional disclosure of secrets (Gertner, Ishai, Kushilevitz and Malkin, STOC 1998), in which the response $`\mathbf{z}`$ is revealed on a true pass and in no other case. The construction computes, under encryption, a mask that equals zero on a true pass and is indistinguishable from uniform under module-LWE in every other case. For this, the mask's secrets must be *sound*, meaning neither *empty* (all zero) nor leaked, and one honest party must add noise. Parties do not have to learn the verdict before sending.

## Construction

On a true pass both $`\delta`$ and $`1 - b'`$ vanish, while in every other case at least one of them is nonzero. The mask is built from the product of each of these values with a secret.

Covering $`\mathbf{z}`$ itself with the mask is not possible. $`\mathbf{z}`$ must be recovered exactly, and an LWE sample modulo a small prime carries noise too wide to round away. Instead, each party $`i`$ hides its share of $`\mathbf{z}`$ under the hash stream of a fresh 32-byte *unlock string* $`\mathsf{uk}_i`$, and the mask covers only the strings.

We refer to this mask as the *lock* $`\Lambda`$. It is a vector of fractions modulo 1, computed under encryption, in which some coordinates are reserved for each signer. By local conversion each party gets a share of every coordinate, namely its partial decryption of $`\Lambda`$ plus noise. The party then adds its string to the top bits of the coordinates reserved for it, where small noise is harmless. These shares and the shares of $`\mathbf{z}`$ are hidden under zero-sum masks. The coordinator therefore sees just two sums: $`\Lambda`$ plus the strings plus noise, and $`\mathbf{z}`$ under the streams of all the strings. If $`\Lambda = 0`$, the coordinator reads the strings and unmasks $`\mathbf{z}`$. In any other case every coordinate is indistinguishable from uniform, and the coordinator cannot read the strings.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-lock-dark.svg">
  <img src="../../figures/graupel-lock.svg" width="640" alt="What the coordinator sees in the summed lock shares. If the report is true and the attempt passed, the lock value is zero, each coordinate sits on one of a few levels, and the unlock strings can be read. If the attempt was rejected, or the report is false, one term is a module-LWE sample and every coordinate looks uniform.">
</picture>

Figure 1: the summed lock shares, drawn as a dot per coordinate. The strings are readable on a true pass and nowhere else, so whether the lock opens tells the coordinator the verdict. This is a schematic drawing. At 17 signers, each signer has 86 coordinates. Each coordinate carries 3 bits of a string and hence sits on one of 8 levels.

## The terms of the lock

The coordinator chooses $`v'`$, and with it $`\delta = v - v'`$. The value $`v`$ is a residue modulo $`P^4`$, where $`P = 769`$, and $`\delta`$ is written with four digits in base $`P`$. The mask must be indistinguishable from uniform for any pattern of nonzero digits in $`\delta`$.

Two simple choices fail. With a uniform secret $`a`$, the mask $`a\delta \bmod P^4`$ has only 769 possible values if $`\delta`$ is a multiple of $`P^3`$, which is the case when the top digit is the only nonzero one. MACs modulo a prime power share this weakness, the small-subgroup problem of prime-power moduli. An LWE mask fails at the other end. An example is $`\mathbf{B}\mathbf{g}\cdot\delta/P^4`$, where $`\mathbf{B}`$ is a public matrix with entries below $`P`$ and $`\mathbf{g}`$ is a short secret. When $`\delta = P^3`$, the mask becomes $`\mathbf{B}\mathbf{g}/P`$, a proper sample modulo $`P`$ in each coordinate. At $`\delta = 1`$ the product is a small fraction, too small to wrap modulo 1, and masks nothing.

To handle both extremes, the lock has a term for each digit of $`\delta`$. Term $`j`$ comes with a public matrix $`\mathbf{B}_j`$ and a short *lock secret* $`\mathbf{g}_j`$, and no two terms share either one. Each term multiplies $`\delta`$, not just one digit of it. Through the scale $`P^j`$, term $`j`$ corresponds to digit $`3 - j`$, with $`\mathbf{g}_0`$ going to the top digit and $`\mathbf{g}_3`$ to the lowest. A fifth pair, the matrix $`\mathbf{B}_4`$ and the secret $`\mathbf{g}_4`$, multiplies the reject bit. That makes five lock secrets, $`\mathbf{g}_0`$ to $`\mathbf{g}_4`$, and the lock is defined as

```math
\Lambda = \sum_{j=0}^{3} P^j(\mathbf{B}_j\mathbf{g}_j)\frac{\delta}{P^4} + (\mathbf{B}_4\mathbf{g}_4)\frac{1 - b'}{P} \pmod 1 .
```

A false report means $`\delta \ne 0`$. Factoring it as $`\delta = P^k\delta'`$ with $`\delta'`$ prime to $`P`$ puts the lowest nonzero digit of $`\delta`$ at position $`k`$. Relative to $`k`$, the terms are of three kinds:

- for $`3 - k \lt j \le 3`$ the term is an integer and is zero modulo 1;
- the *leading* term, at $`j = 3 - k`$, is $`\delta'\mathbf{B}_j\mathbf{g}_j/P`$, a unit multiple of a module-LWE product modulo $`P`$;
- the remaining terms, those with smaller $`j`$ and the fifth, are made from other secrets, which leaves them independent of the leading term and unable to cancel it.

With $`\delta = 5P^2`$, say, the terms in $`\mathbf{g}_3`$ and $`\mathbf{g}_2`$ drop out, $`5\mathbf{B}_1\mathbf{g}_1/P`$ is the leading term, and the $`\mathbf{g}_0`$ term is added on top of it. A true report on a rejected attempt gives $`\delta = 0`$: all four digit terms vanish and the fifth term leads. Either way, the error of the sample is the noise that one honest party adds to its share.

If one secret covered all of $`\delta`$, the leading product would be a sample modulo $`P`$, $`P^2`$, $`P^3`$ or $`P^4`$, according to which digit of $`\delta`$ is the lowest nonzero one, and the proof would need four moduli. With a secret for each digit, one LWE instance, modulo $`P`$, suffices.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-digits-dark.svg">
  <img src="../../figures/graupel-digits.svg" width="640" alt="A false report differs from the true value by delta, written in base P with four digits. The lowest nonzero digit picks the term of the lock that leads. That term is an LWE sample modulo P in its own secret. Terms to its right are integers and vanish modulo 1, and terms to its left come from other, independent secrets.">
</picture>

Figure 2: which term leads depends on the lowest nonzero digit of $`\delta`$.

### Binding the matrices to the report

The leading term is a sample multiplied by $`\delta'`$, a quantity the coordinator controls through its report $`v'`$. If $`\mathbf{B}_j`$ were known before $`v'`$, the coordinator could choose $`\delta'`$ with the matrix already in view. We have no attack for that case, but the multiplier scales the product and leaves the error as it is, so a reduction must account for it when it embeds its sample. The one reduction we know of guesses the multiplier and rewinds, an approach that breaks down under concurrent sessions.

The answer is to hash the reported digit into the matrix. $`\mathbf{B}_j`$ is a hash of the attempt, of the challenge and of digit $`3 - j`$ of $`v'`$, the digit to which term $`j`$ corresponds. Each digit the coordinator might report leads to a different matrix. Knowing the true value $`v`$, the reduction can prepare all of these matrices. For the 768 false digits, it programs the hash to return, in each case, a fresh LWE matrix divided by the difference between the true digit and the false one. At the lowest false digit, this difference equals $`\delta'`$ modulo $`P`$ and thereby cancels the multiplier. Whichever digit the coordinator reports, the leading term then comes out as an unused sample.

A hybrid over the five lock secrets then shows that a lock which does not open keeps the unlock strings hidden. This forms games 8 and 9 of [Graupel's proof](../../proofs/graupel.md#55-the-lock-games-8-9). [Lean](../../lean/Graupel/Statement/LockHides.lean#L203 "Graupel.Lock.Hides") checks it from the mask onward, assuming four facts about the protocol.

### Assumption and parameters

The hardness assumption is module-LWE modulo 769 for $`2^{83.6}`$ samples, [the count in the proof](../../proofs/graupel.md#55-the-lock-games-8-9). A secret has rank 4 over degree 256, and each of its four polynomials has 240 ternary unknowns. The lock takes values in fractions modulo 1, which is why the errors are real numbers, with deviation 1.5. Their Gaussian density is reweighted to make the fractional part uniform. Without the reweighting, a test on the fractional parts would tell the samples apart from uniform ones with an advantage of about $`2^{-23}`$, according to [the formula for this test](../../proofs/rime-variants.md#5-estimates-of-the-share). Our [estimates](../../security/margins.md) place the instance at $`2^{265}`$ or more under each of their five cost models, compared with $`2^{181}`$ to $`2^{204}`$ for ML-DSA-65. [An idealized count of coded BKW](../../security/generator-lock.md#1-the-problem-behind-the-lock), more favourable to the attacker, estimates it at $`2^{262}`$, or $`2^{252}`$ with the last step free.

## Storage of the lock secrets

No multiplicative depth may be spent on multiplying the encrypted $`\delta`$ by a secret $`\mathbf{g}_j`$. To that end, Graupel's public table stores each $`\mathbf{g}_j`$ as a GSW ciphertext under the opening key $`\mathsf{ok}`$, the shared key from whose shares the parties compute their partial decryptions. The five ciphertexts total 8.8 MB.<sup>[computed](../../code/calc/graupel/costs.py)</sup> A GSW ciphertext is a matrix of encryptions (its *rows*). It multiplies the plaintext of another ciphertext by the plaintext it encrypts, needing no further key and adding little noise. Shamir shares of the secrets would also do, but the stored share and a resharing would then be about six times the size (2.3 times on ciphertexts that have no junk).<sup>[computed](../../code/calc/graupel/variant_sizes.py)</sup>

Half the rows encrypt $`\mathbf{g}_j\mathsf{ok}`$ under $`\mathsf{ok}`$. On the surface this forms a key cycle, but circular security is not needed. Each such row satisfies $`\mathsf{ct}_0 + \mathsf{ct}_1\mathsf{ok} = \gamma\mathbf{g}_j\mathsf{ok} + e`$, with $`\gamma`$ a public constant and $`e`$ a small error. Moving $`\mathbf{g}_j`$ into the uniform component $`\mathsf{ct}_1`$ gives $`\mathsf{ct}_0 + (\mathsf{ct}_1 - \gamma\mathbf{g}_j)\mathsf{ok} = e`$, a regular ring-LWE sample whose uniform component is shifted by a value that does not depend on $`\mathsf{ok}`$. This is why [a version of Graupel that avoids key cycles](graupel-seed.md#assumptions-closer-to-ml-dsa) keeps these rows as they are.

The lock's size on the wire goes up with $`T`$: the unlock strings of different signers use different coordinates, and each party sends all of them. A coordinate is 11 bits long and encodes 4, 3 or 2 bits of a string, fewer the more signers there are, because their noise builds up. For 17 signers, a 32-byte string spans 86 coordinates at 3 bits each, for a lock of 2,011 bytes. With 128 signers and 2 bits in each coordinate, the lock grows to 22,528 bytes.

## Unsound lock secrets

A true pass has $`\Lambda = 0`$ regardless of the secrets. A valid signature therefore cannot vouch for the soundness of the secrets, and the lock fails open. If all five secrets are zero, no step refuses, and rejected attempts also open. [A test](../../code/graupel/core/tests/cheating.rs) confirms this.

No corrupt party is needed. One empty or leaked secret is all it takes, because from it the coordinator can recover the secrets of the higher digits step by step. Take the case where $`\mathbf{g}_1`$, the secret for digit 2, is empty or known.

1. The coordinator reports $`v' = v - P^2`$. This makes $`\delta = P^2`$, whose lowest nonzero digit is digit 2. The $`\mathbf{g}_3`$ and $`\mathbf{g}_2`$ terms drop out, and the leading term, from $`\mathbf{g}_1`$, is zero or known.
2. Next comes the $`\mathbf{g}_0`$ term, $`\mathbf{B}_0\mathbf{g}_0/P^2`$. At about 17 units on a grid of 2,048, it is too small to wrap. When an attempt passes, its strings still decode: it ends in a signature, and no party notices.
3. The term shows through the noise. Least squares recovers $`\mathbf{g}_0`$ from 48 attempts with 17 signers, or from 51 to 80 with 3.<sup>[measured](../../code/calc/security/attacks-graupel-cascade.py)</sup>
4. Now that it knows $`\mathbf{g}_0`$, the coordinator shifts the top digit until a rejected attempt passes, then reads the response of that attempt.

Starting from a known $`\mathbf{g}_3`$, the same procedure finds $`\mathbf{g}_2`$, $`\mathbf{g}_1`$ and $`\mathbf{g}_0`$ one by one. A known $`\mathbf{g}_4`$, the secret for the reject bit, opens every rejected attempt directly. A secret also leaks through [repeated noise](../../proofs/graupel-variants.md#the-lock-fails-open), at the one honest signer of a set or, in plays at 2 to 7 signers with nobody corrupt, when noise and strings repeat on every attempt; through [known or narrow noise](../../specs/graupel.md#13-duties-that-no-check-enforces); and through a last round cloned or reset at every honest signer.

In unaided Moulin the [cover](cover.md), a mask made from one-time MAC keys, vanishes on success in the same way. Those MAC keys are each used once, but lock secrets live as long as the key.

The tests give only partial protection. At start-up a party can run known-answer tests and recompute ciphertexts by a different path. The group can also, one time, open the products of each secret with fresh multipliers hashed from a joint coin toss, and confirm for each secret that its products are not all small: in [the trial](../../proofs/graupel-variants.md#what-no-test-sees), every party adds the listed entries itself, and two or more of the 24 sums of each secret must lie far from zero. If the coordinator set the multipliers itself, the opened products could leak a lock secret, and that secret would then open rejected attempts as described above. No test detects a leaked secret, or a fault on inputs that the test does not exercise. A test on sums that lacks MACs will not catch an empty secret if one cheater adds its own term, nor, when $`N \gt T`$, if the coordinator adds a term to the entry of a party that it later omits.

When a party tests itself, it must read only public values. Imagine a variant whose self-test checks secret sums for zero. If $`T - 1`$ cheaters took part in a resharing, a zero afterwards signals that some short combination of the coefficients of the opening key is zero. That lets the cheaters make an honest party stop at a rate that depends on that key.

## Variants

The lock is weak in two ways: a party sends more as $`T`$ grows, and one empty secret opens it. Five other forms change what the release is based on or what messages are sent:

- a **paired lock** does not open when one secret is empty;
- under **one unlock key** and a **shared check key**, a party's message does not grow with the group;
- the **checked form** has no lock and runs the test in the open, with one-time MACs;
- **two-round Graupel** uses garbled tables to save a round.

### Paired lock

In the lock, each term is $`\delta`$ times one secret stored in the table. A paired lock assigns two secrets to each digit and two to the reject bit, and keeps each secret in two forms: encrypted in the rows of the table, and as Shamir shares that the parties hold.

The rows multiply $`\delta`$ shifted by a public offset. Within the pair for digit $`k`$, one secret multiplies $`\delta + 2P^k`$ and its partner $`-\delta + 5P^k`$. The offset contributes a known multiple of $`\mathbf{B}\mathbf{g}/P`$ to the term. Since $`\mathbf{g}`$ is shared among the parties, they cancel that multiple in their shares. A release is possible only when rows and shares agree, and a signature that succeeds is now a test of the rows.

Because the signs on $`\delta`$ are opposite in the two secrets of a pair, one fault common to both cannot clear both terms. This holds whether the fault is in the offset or in a scale that leaves rows or shares nonzero. No rejected response is released when one half of a pair holds an empty or leaked secret, or a secret scaled by a small integer in its rows and by any integer in its shares. A secret whose rows are all empty, while its shares are sound and hidden, halts signing altogether. The security page on [the lock's faults](../../security/generator-lock.md#2-fault-tolerance-of-the-paired-lock) sets this out for the lock, and for the form as a whole the argument is [a sketch](../../proofs/graupel-variants.md#a-paired-lock). In exchange, the table and each party's share take on a second set of secrets.

The coverage has gaps. A false nonzero ciphertext of $`v`$ still slips through, as in all forms, and a false nonzero one-hot vector is not caught either. A dropped ciphertext of $`v`$ is caught only because each party refuses $`v' = 0`$ and the public constant of $`v`$; without this test it passes for a true report, and rejected responses open. The argument also says nothing about a secret whose rows are empty only in part. A lone corrupt dealer can leave a key that fails to sign, and how to generate and reshare keys for this form is an open problem.

### One unlock key

The lock grows with $`T`$ because each of the $`T`$ signers contributes a string to it. In this variant, Graupel's generator produces, for each attempt, one encrypted vector $`\mathsf{uk}`$ of 2,816 signs that nobody knows. A true pass reveals it, so no other attempt may use it. The mask on the sum $`\mathbf{z}`$ is $`\mathbf{M}\cdot\mathsf{uk}`$, for a public matrix $`\mathbf{M}`$. A party gets its share of this mask by converting locally, and the lock carries $`\mathsf{uk}`$ and nothing else.

This mask is itself an LWE sample, with the smudging noise already in $`\mathbf{z}`$ as its error. The key is long because that noise must be narrow enough to vanish in rounding once the mask comes off. The proof must now assume one more module-LWE instance, and a hybrid over the $`2^{60}`$ attempts takes 60 bits off it. A fault that empties the ciphertext of $`\mathsf{uk}`$ is one more way to open this form.

### Shared check key

The first round after the message is flattened in the same way. In that round, the approval check on the commitments the parties make to the sum $`\mathbf{w}`$ occupies 32 bytes for each other signer. In place of that check, a *shared check key* of 42 residues, new for each attempt and known to nobody, masks $`\mathbf{w}`$ by way of a public matrix. Because Graupel's dither already leaves $`\mathbf{w}`$ uniform, the mask calls for no assumption, and the only demand on the key is that it be hard to guess. The masked sum is fixed before the message, and opening the key falls to the first round. A party refuses that round until it holds the masked sum, since a sum that arrives after the key has opened lets the coordinator choose the challenge. It sends its share of the key only for a message that it has approved, under a pad on a view that holds the message and the masked sum. The coordinator could report a false key, so the lock gets one more term, and that term stays shut whenever the reported key is false. It multiplies the error in the reported key by $`\mathbf{g}_4`$, on matrices that, like $`\mathbf{B}_4`$ in this form, are hashed from the reported key. A party refuses a reported key that is zero or has an entry of $`P`$ or more. The shared check key thus takes the place of the approval check. This does away with the commitments to $`\mathbf{w}`$, their openings and the approval check.

With both keys in use, a party's traffic grows only slightly as the group gets larger. Other signers no longer each add a string's worth of coordinates and a gate share. The limit of $`2^{60}`$ is now measured in prepared attempts. The argument mirrors Graupel's and adds two module-LWE instances and the correct-evaluation assumption (that the evaluator computes correctly) on 22 more ciphertexts. For this form, [Lean](../../lean/Graupel/Flat/Main.lean#L8 "Graupel.Flat.unforgeable") gives a bound with a dealer, static corruption and classical queries, provided that state is never copied and random strings never repeat. The bound's premise of correct evaluation is wider than Graupel's, and no theorem supplies the error of the circuit's added stages. The bound [also holds](../../lean/Graupel/Flat/Main.lean#L16 "Graupel.Flat.as_written") with LWE, MLWE and SelfTargetMSIS in place of the terms for the generator and for key-only forgery. The instance on the last lock secret has [no cap on samples](../../lean/Graupel/Flat/Statement/Problems.lean): its solver takes $`2^{139.6}`$ scalars at $`2^{128}`$ calls, a count that no table prices. The bound does not treat adaptive corruption, quantum queries, resharing, erasure, identifiable abort, strong unforgeability or a table with no key cycle. Cloning or resetting state is more dangerous in this form, since a false key pairs one nonce with a second challenge: if all honest signers are restored to their state after the first round, two runs on two reported keys give $`\mathbf{s}_1`$. As with the lock, one empty secret opens this form.

### Checked form

The checked form uses no lock. Following [SPDZ](https://eprint.iacr.org/2011/535), the test can be run publicly provided the MAC keys remain hidden until neither the cheaters nor the coordinator can change their errors. Spare outputs of Graupel's generator supply fresh MAC keys per attempt. Parties commit to MAC shares of the opened value $`v`$, open them once the report $`v'`$ is fixed, and check $`v'`$ against them. Only after this check do they open and check the verdict by the same method, since the chance of a pass at a false $`v'`$ depends on the key. They send $`\mathbf{z}`$ after a pass and not before. The verdict shows before the response, so a message counts as signed once the verdict is opened.

Because release is built on one-time MACs, there is no long-lived secret that could leak, although empty MAC keys still open it. In exchange for sending fewer bytes, the form spends rounds, received bytes and [an extra prime of roughly 26 bits](../../security/generator-lock.md#circuit), which enlarges the table by over a quarter or makes the FHE key denser. It depends on a circular instance peculiar to this form, and no estimate exists of that instance's hardness. The argument is [a sketch](../../security/generator-lock.md#changes-to-the-games), and [the same security page](../../security/generator-lock.md#3-the-checked-form) works through the checks themselves.

### Two-round Graupel

Here the final two rounds of an attempt are merged into one. Each party holds a long-lived MAC key, and every such key is also shared among all parties. Alongside $`v`$, the parties open the tag of each key on $`v`$, hidden under a fresh mask that only that key's owner knows.

Every party additionally sends a garbled table with as many levels as $`v`$ has digits. The levels start at the lowest digit. The tag at a given level opens the row of the true digit and no other row, and from that row comes the tag for the following level. Evaluation stops at one of 32 rows, each associated with a range of values: the row whose range contains $`v`$.

This final row contains a fresh key added to the reject bit times the MAC key. Hence the fresh key, which unmasks the party's share of $`\mathbf{z}`$, can be recovered only when the attempt passes. The sketched protocol spares one round but requires a garbled table from each party. With release tied to long-lived MAC keys, an empty key is enough to open it. A MAC key serves one party of one committee: a key that serves two parties gives the signing key away, and whoever has read a key opens all rows of its owner. Tags are opened only for the signers of the batch, since a tag for another party has no mask and shows its key. Masks and table keys are uniform, each from a draw of its own and new for each attempt, and each hash input names the attempt, sender, level and row, or one query tests all rows at once. Each sender covers its shares for a range under its own key of that row, on a stream that also names the owner, or verdicts at false ranges show. The shares of $`\mathbf{z}`$ keep their zero-sum pads, without which one signature shows a part of $`\mathbf{s}_1`$. How to bound the noise in the 32 new ciphertexts underlying these rows is unresolved.

### Other forms

Three further forms are described on separate pages. [Smooth Graupel](graupel-smooth.md) draws fresh multipliers under CKKS, and its lock is meant to need no dedicated assumption; the argument is a sketch. Replacing strings with [tokens](graupel-turns.md) allows a party to hold back its response until the lock has opened. A [second lock](graupel-cheaters.md) that opens on a true rejection tells an honest rejection apart from sabotage.

## Related work

The same structure, with a key per share of $`\mathbf{z}`$ added to a masked reject bit, is published in [Beskar](https://eprint.iacr.org/2026/3023). Beskar operates with an honest majority and, as we read it, verifies its openings through redundancy, which is why it needs no term for a false report. [Triptych](https://eprint.iacr.org/2026/3084) releases under a garbled label. All such mechanisms are compared in [Conditional release](../across/conditional-release.md).

The idea of protecting a short key rather than a long value comes from Krawczyk (Crypto 1993). [SPDZ2k](https://eprint.iacr.org/2018/482) runs into the small-subgroup problem of prime-power moduli and fixes it by lengthening the modulus. The same problem confronts [Laur and Lipmaa, 2007](https://eprint.iacr.org/2005/378) (section 4) in release under a check at composite order, and they handle it with a randomized encoding. [Damgård et al., 2021](https://eprint.iacr.org/2020/1110) hash the adversary's choice into a commitment key, which parallels the way the lock hashes the reported digit into its matrix $`\mathbf{B}_j`$. For labels derived from MAC shares and for garbled tables over $`\mathbb{Z}_m`$, see [Wang, Ranellucci and Katz, 2017](https://eprint.iacr.org/2017/189) and [Ball, Malkin and Rosulek, 2016](https://eprint.iacr.org/2016/969).

Details are in the [specification](../../specs/graupel.md), the [proof](../../proofs/graupel.md#55-the-lock-games-8-9) and the [code](../../code/graupel/core).
