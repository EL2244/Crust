# What a stateless signer may deal, and what a lasting key costs in place of its seeds

Stated here is a rule that makes an opening of a stateless threshold signer safe when a cheater can repeat a request with changes. The page also explains how a Shamir-shared long-term key breaks the rule and sketches a seedless form that obeys it. It starts from [Signers that keep no state](../ideas/test-opened/stateless.md).

The rule appears as Lemma 1, a sufficient condition under which a cheater learns nothing new from putting the same question twice to a stateless party. Claim 1, a sketched theorem, accompanies the seedless form, and its model is as follows:

- 25 parties; as many as 8 of them, plus the coordinator, are corrupted statically at the start;
- honest parties that the adversary may clone and rewind as it pleases;
- ideal key generation that gives one dealt record, with all copies running one version;
- $`G`$, a hash that the parties of the engine each compute in the clear, apart from the hash of FIPS 204, modelled as a random oracle; the engine is the joint computation that evaluates the signing circuit.

The claim reduces to a strong forgery against stock ML-DSA-65 (unmodified FIPS 204), where nonces are fresh and all of $`\mathbf{t}`$ is given. Either of two signatures supplies one: a signature on a message that no honest party approved, or a signature on an approved message other than the signature of its first attempt that passes on true values. One premise is new in this form: module learning with rounding, at parameters chosen for it. On our ladder of assumptions, where rung 1 is the standards and rung 2 ML-DSA-65's lattice problems, it sits at rung 4a as another studied problem. The busiest party sends from 97 to 115 MB for one signature, depending on how its adders are wired. That traffic is 22 to 27 times what the signer on checked seeds sends.<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup>

*Words.* A *lasting* key is a long-term key.

## The problem

A stateless signer stores its keys and nothing more, and draws no random bytes. Its answer to a request is a fixed function of its keys and that request. Each message must also have just one signature. That forces every value reaching the signature to be *canonical*: the keys and the message fix it, whichever parties take part.

The signer on checked seeds obtains such values at 25 parties with eight corrupt. It uses 283 seeds of a covering design, about 102 held by each party, and every party answers. An attempt, in which one nonce meets one challenge, expands 27 MB of pseudorandom stream from these seeds. It costs 805 kB as stated in [its file](stateless-seeded.md#what-it-costs), with one digit of $`\mathbf{E}`$ to an element. At its pass rate of 0.185, a signature costs 4.3 MB before tags.<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup>

A Shamir sharing of one lasting key looks far cheaper. Let each party store a share $`\mathbf{k}^{(i)}`$ of a uniform key $`\mathbf{k} \in R_q^{L}`$ at degree $`f`$. For a label $`\ell`$ (message, attempt, index) it computes $`\zeta^{(i)} = \langle G(\ell), \mathbf{k}^{(i)} \rangle`$, its degree-<i>f</i> share of

```math
\zeta(\ell) = \langle G(\ell), \mathbf{k} \rangle ,
```

with no communication between the parties. Here $`G`$ is an engine hash, not the hash of FIPS 204, and is modelled as a random oracle. The value is canonical and is determined by any $`f + 1`$ shares. With all 25 parties live, any share that a cheater alters is caught at the next checked opening, as the 17 honest points already determine the polynomial.

The nonce would be $`\zeta`$ rounded much as Gyre forms its nonce, $`\mathbf{y} = \lfloor p\zeta/q \rfloor - p/2`$ where $`p = (q - 1)/8`$. Module learning with rounding at $`q/p \approx 8`$ (rung 4a) makes this a pseudorandom function of the message. The parties would deal all other random values of the circuit (masks, slots, bits, digits) afresh for each history, as the signer on checked seeds deals its masks. Each party would hold one key, some 4 kB, in lieu of about a hundred seeds.

The plan breaks in three ways, all with one cause, which Lemma 1 below states. One seedless form that obeys the lemma survives, and its sketch comes after the lemmas.

## Three attacks on the plan

**Exact linear openings.** The Gyre circuit's public test opens $`\psi = \xi + 8c\mathbf{s}_1 \bmod q`$ on each attempt, pass or fail. Since $`\xi = \zeta`$ is linear in $`\mathbf{k}`$ and $`c`$ is public, every attempt supplies 1,280 exact linear equations in $`(\mathbf{k}, \mathbf{s}_1)`$. The unknowns number 2,816 (1,536 coefficients of the key, 1,280 of $`\mathbf{s}_1`$). Three attempts or so then determine both, assuming the hashed rows are independent.<sup>sketch</sup> In [a play](../code/calc/variants/stateless_dealing_rule.py) with ideal sharings, all 2,816 values came out of three attempts, at full size.<sup>measured</sup>

The fix is to refill the three low bits of $`\xi`$ with fresh values in each view, so that $`\mathbf{k}`$ enters an opening only through the rounded value. In the same play, three attempts with fresh low bits turned up nothing. The fix needs the three low bits of a given shared $`\zeta`$, and the next attack bears on obtaining them.

**Dealings a cheater repeats with changes.** A stateless party has no memory of what it sent: asked twice under one label, it deals identical values both times. A cheater may instead deal different values the second time, no less well-formed. Between two such runs, each dealt value keeps its honest part, while its cheaters' part shifts by an amount they know.

When the dealers' parts are added and the dealt value is a uniform additive mask, this is innocuous: an opening $`x - r`$ becomes $`x - r - \delta`$, with $`\delta`$ known. The three other constructions below do not survive it.

- *A bare nonlinear opening.* The bit gadget opens $`a^2`$ for a dealt $`a`$. The two runs open $`a^2`$ and $`(a + \Delta)^2`$, so $`a = ((a + \Delta)^2 - a^2 - \Delta^2)/2\Delta`$, and with it the bit.<sup>proof</sup> With an input fixed by the label, as co-held seeds give, both runs open the same square, which shows nothing new. In [a play](../code/calc/variants/stateless_dealing_rule.py) the bit came out at 300 of 300 places with added parts, and at 165 of 300, a guess, on an input fixed by the label.<sup>measured</sup>
- *A multiplicative mask.* A residue test or a zero test opens $`x r`$ for a dealt $`r`$. The runs give $`x r`$ and $`x(r + \delta)`$, and their difference $`x\delta`$ shows $`x`$, at 300 of 300 places in [a play](../code/calc/variants/stateless_dealing_rule.py).<sup>measured</sup>
- *A mask built from bits.* The low bits of $`\zeta`$ come from opening $`D = \zeta - R`$ for a slot $`R = \sum_i 2^i b_i`$ with shared bits. Even bits made without any bare opening, as XORs of bits that several dealers deal and check, move when a cheater flips its own part: $`R`$ changes by $`\sum (1 - 2b_i)2^i`$ over the flipped places, and $`D - D'`$ shows those $`b_i`$. With $`R`$ dealt whole as one residue, the shift is known.<sup>proof</sup> In [a play](../code/calc/variants/stateless_dealing_rule.py), a flip of all 23 places gave the value under the slot at 300 of 300 places, and at none for values dealt whole.<sup>measured</sup>

**Values algebraic in a lasting key.** $`\zeta`$ is beyond a cheater's power to shift, but it cannot feed the gadgets either. Each bare opening of $`\zeta^2`$ is a polynomial equation of low degree in $`\mathbf{k}`$; an opening of $`\zeta`$ under a multiplicative mask drawn from two or three values is no different. Labels are easy to come by: after a modest number of attempts the equations outnumber the monomials, and linear algebra solves for $`\mathbf{k}`$.

The same failure strikes masks of products drawn as $`\langle G(V), \mathbf{k}' \rangle`$ for a view $`V`$: two views that open $`xy - l_V`$ and $`xy - l_{V'}`$ give between them a linear equation in $`\mathbf{k}'`$. The plays ran on [keys of 6 to 32 values](../code/calc/variants/stateless_dealing_rule.py):

- 78 squares determined a key of 12 values up to sign;
- masks drawn from two or three values were broken by 56 to 90 openings;
- with key-linear masks, 33 histories sufficed to learn a product.<sup>[measured](../code/calc/variants/stateless_dealing_rule.py)</sup>

**Almost key-homomorphic PRFs.** Each party could instead round its share locally, leaving the public test to absorb the error; [Boneh et al., 2013](https://eprint.iacr.org/2015/220) do so for distributed PRFs.

Shamir shares leave the error $`\sum_i \lambda_i e_i`$. For general sets the Lagrange coefficients $`\lambda_i`$ are of full size, and clearing them takes a $`q/p`$ far beyond the factor 8 that ML-DSA leaves.

If all 25 parties hold additive shares, the error stays small, but rounding strips out the redundancy a share check would need, leaving a cheater free to shift its rounded share at will. Under a second challenge, a nonce shifted by a known $`\delta`$ gives $`\mathbf{z} - \mathbf{z}' = -\delta + (c - c')\mathbf{s}_1`$. In [a play](../code/calc/variants/stateless_dealing_rule.py), one shift that passed exposed all 1,280 coefficients of $`\mathbf{s}_1`$.<sup>measured</sup>

With the shares held by $`f + 1`$ parties who check each other, this becomes the seeded route. A proof of each party's rounded share, built from a linear relation and a 3-bit range on each coefficient, makes it instead a route of proofs, which is the second source in the corollary below.

## The rule

One cause lies behind the attacks, and we state it in the stateless signer's model:

- each party takes all its randomness from its keys and the label of the current history;
- histories form a tree;
- the adversary may extend any history any number of times.

**Lemma 1 (re-dealing).** Fix a history $`V`$. In any two extensions of $`V`$ in which only corrupt parties change their messages, every honest dealing made under $`V`$ repeats, and each cheater's dealing may change. An opening of values dealt under $`V`$ shows nothing new across such extensions when its change is fixed by the cheaters' own changes and public values (an opening under a mask dealt after the extensions part shows nothing either, being fresh). Two conditions give this:

1. *Timing.* A dealt value masks one value, and is dealt under a history that already fixes that value. A mask dealt earlier, before an opening that the masked value reads, covers two different values in two extensions, and their difference shows.
2. *Combination.* The opening is affine in dealt values whose dealers' parts are added, with public coefficients that $`V`$ already fixes (the masked value may be secret, and is fixed by $`V`$). Or it is a monomial in dealt values whose dealers' parts are multiplied, times a value that $`V`$ fixes. A coefficient hashed later, from all headers say, differs in two extensions, and $`x - \alpha r`$ beside $`x - \alpha' r`$ gives $`r`$ and $`x`$. A joint test may take such coefficients only because each of its terms may be shown alone.

By Lemma 1, three kinds of value are safe when they are dealt as the two conditions ask:

- additive masks;
- slots dealt whole by each dealer, as a residue equal to the sum of its own shared bits, tested to be bits, and combined by adders under masks dealt after their inputs;
- squares and multiplicative masks of values whose dealers' parts are multiplied, as a re-dealing moves them by a known factor.

Unsafe are a bare square or a multiplicative mask of a value whose parts are added, and bits combined by XOR and read as a number.

The lemma speaks of one opening at a time, and anything derived from an opening can also move. For a value whose parts are multiplied, the square opens safely, but its bit is the XOR of the dealers' signs. By negating its part a cheater flips the bit without changing the square, and this breaks any slot built from such bits.<sup>sketch</sup> In [a play](../code/calc/variants/stateless_dealing_rule.py), the squares did not change while the slot leaked the value under it at 300 of 300 places.<sup>measured</sup>

Each side of the two conditions is visible in plays of variants.<sup>[measured](../code/calc/variants/stateless_dealing_rule.py)</sup>

- Without a check between $`D`$ and the slot, and with the slot dealt before the opening of $`D`$ comes back, a coordinator returning $`D + 8t`$ for a binary search reads all 1,280 coefficients of $`\zeta`$ in 27 lying runs: 20 on $`D + 8t`$ and 7 on $`D + 1`$ to $`D + 7`$. The search fails if the slot is dealt for the new history, or behind a check.
- Without a test of $`\mathbf{E}`$, the openings under an arc slot dealt before $`c`$ leak all of $`\mathbf{s}_1`$ with one false challenge. Under a slot dealt after $`c`$, they leak nothing.
- A slot whose residue is dealt separately from its bits lets a cheater learn one coefficient of the nonce, $`\lfloor \zeta'/8 \rfloor`$, over 20 histories (40 successes in 40 trials). Checking the bits for consistency with the residue, or deriving the residue from the bits, blocks this.
- With multiplied parts, a guess at the square's bit succeeds half the time (166 of 300), and $`x`$ stays hidden in $`x r`$. A slot built from such bits still betrays the value under it, but a slot dealt whole does not.
- Hashed after $`V`$, a coefficient leaks $`x`$ at 300 of 300 places. Fixed by $`V`$, it does not.

**Lemma 2 (algebra).** If an opening is a fixed polynomial of degree $`d`$ in a value that is linear in a lasting key of dimension $`n`$ over $`\mathbb{F}_q`$ (a bare opening; a mask drawn from $`m`$ values multiplies the degree by $`m`$), then about $`\binom{n + d}{d}`$ equations fix the key by linearization, up to a symmetry of the polynomial such as the sign. Each opened ring element gives 256 equations, which we take to be in general position, since labels are hashed. At $`d = 2`$ and $`n = 1{,}536`$ that is about $`1.2 \times 10^6`$ monomials, some 4,600 ring openings. A uniform multiplicative mask shows only whether the value is zero, which is still a linear equation on the key.<sup>sketch</sup>

**Corollary (where canonical values can come from; sketch).** With one signature per message, values that reach the signature are fixed by the label and the stored keys, and by Lemma 2 they must be pseudorandom rather than algebraic of low degree in them. The structured values that gadgets open (bits, trits, residues, squares) are canonical too, or dealt for each history in a way that meets Lemma 1, which is the only safe way that we know. Lemma 1 is sufficient and not shown necessary, and the list below is the sources that we know:

1. pseudorandom functions on keys held by subsets of parties and checked by co-holders, under the covering bound of the signer on checked seeds;
2. a pseudorandom function on a key that each party has committed to, with a proof that each value it deals comes from it;
3. a pseudorandom function evaluated inside the signer, on inputs that a lasting key fixes linearly, with products under masks and the openings that Lemma 1 allows.

Pseudorandom correlation functions deliver labelled correlations statelessly. A party's own output can still be forced only by a check or a proof, so these functions reduce to the first two sources. Key-linear values meet the first half of the corollary but fail the second, which confines them to the third source.

To evaluate residue symbols, Grassi et al. and Cascudo and Schnyder use a masked opening. In our setting the dealers' parts of each mask would have to be multiplied. Besides, the opening would still reveal whether the input is zero, a case that both papers take up (sections 4.3 and 4 respectively).

Without structured randomness, the only way for a circuit to round would be to evaluate a polynomial of degree near $`q`$. With the method of Paterson and Stockmeyer that means about $`\sqrt{2q} \approx 4{,}100`$ products per coefficient. The practical tool is therefore slots with bits.

## A seedless form that obeys the rule

*Keys.* Each party stores a degree-<i>f</i> share of the ML-DSA key, as in the specification of majority Gyre, a degree-<i>f</i> share of a nonce key $`\mathbf{k} \in R_q^{61}`$ (45 kB; the length is explained under Limits), a private seed, from the dealer, for the values that it deals whole, pairwise keys and a key for cookies. All 25 parties take part, and any failure aborts. The checks and rules are those of the signer on checked seeds: the history starts from the version, the name of the record, the message and the attempt; each level's dealing is tested before anything multiplies it; each phase is checked at all 25 points under a zero dealt after the phase, before any bare opening that reads it; tags cover the history, each party tests with its own header and point, pads read the group, a pass or a failure counts only after a check, and a release follows only checked rejections of every earlier attempt.

*Slots that meet Lemma 1.* A *slot* is a uniform residue with shared bits. For each slot a list of $`f + 1 = 9`$ distinct dealers, which the slot's place fixes, each deals 23 shared bits, and its residue is the sum of $`2^i`$ times its bits, never a value dealt apart (as [edaBits](https://eprint.iacr.org/2020/338) are made). An honest dealer deals the bits of a uniform value below $`q`$, drawn from its seed under the present history and the slot's place; a cheater's bits may encode up to $`2^{23} - 1`$, which the reduction absorbs. Each dealer's bits are tested to be bits before the adders read them; a non-bit would otherwise move the low bits of the nonce by amounts that honest bits decide. Dealer $`i`$ deals with its bits a zero $`Z_i`$ of degree 16 over the extension field, its test is $`Z_i + \sum_{\iota \ge 1} \gamma_i^\iota (b_\iota^2 - b_\iota)`$ for the challenge $`\gamma_i`$ of its own header, and one joint combination of these tests, with weights hashed from all headers, opens at all 25 points beside the degree test and must fit degree 16 with 0 at 0. The header fixes $`Z_i`$ first, so it cannot cancel a non-bit, and each square reads one dealer's points alone, so it may precede the degree test. One challenge hashed from all headers would meet the same honest zero many times, and weights fixed before the headers would let two cheaters cancel (Table 2). The slot is the sum of the nine residues modulo $`q`$: a tree of full adders (161 of them, at two products each for bits held in $`\mathbb{F}_q`$), one final adder, and a reduction by comparisons with the multiples of $`q`$ up to $`9q`$, 613 products in all with rippling adders or 756 with prefix adders, in 58 or 28 levels, each opened under a mask dealt after its inputs. A cheater who deals again moves the slot by the known sum of its own change, which Lemma 1 allows. By the timing condition, the slot of the nonce can be dealt at the start of the attempt, since $`\zeta`$ is fixed by its label; the slots of the rounding only after all products that fix $`\mathbf{y}`$ have returned; and those of the arc and low-part tests only after $`c`$ and the rounding.

*The nonce.* For attempt $`a`$ each party forms its share of $`\zeta = \langle G(\mu, a, j), \mathbf{k} \rangle`$ for $`j = 1, \dots, 5`$, where each label also holds the digest of the rules and the name of the record, which covers the public key. Put $`p = (q - 1)/8`$ and $`\zeta' = (\zeta - 1) \bmod q`$. The parties open $`D = \zeta' - R`$ for a slot $`R`$, and compare $`R`$ with $`q - 1 - D`$ by products. This gives the carry $`[R \gt q - 1 - D]`$, and from it the three low bits $`\ell_3 = \zeta' \bmod 8`$, with one borrow. It also gives the bit $`b_0 = [R = q - 1 - D]`$, which is 1 exactly when $`\zeta = 0`$, as the last prefix product of the comparison, or by 22 more products, under 1% of an attempt. Then $`\mathbf{y} = 8^{-1}(\zeta' - \ell_3 + b_0) - p/2`$ is a shared nonce fixed by the keys and the message. It equals $`\lfloor p\zeta/q \rfloor - p/2`$, so it depends on $`\mathbf{k}`$ only through this rounded value, whose cells hold eight residues each, and nine in the lowest.<sup>[computed](../code/calc/variants/stateless_dealing_nonce.py)</sup> By module learning with rounding it is pseudorandom (rung 4a). The bit $`b_0`$ never opens. Without it one residue has a cell of its own, which voids the premise (see Limits).

*Secret tests.* The commitment is rounded as in the [textbook exact circuit](../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box), with slots. Its carry is exact and reads no random digit, so $`\mathbf{w}_1 = \mathsf{HighBits}(\mathbf{A}\mathbf{y})`$ in every history. The Gyre circuit's rounding, with a digit and a slot drawn for each history, would give one nonce two values of $`\mathbf{w}_1`$, so two challenges, in more than one attempt of a hundred: 47 of 3,000 (1.6%) in [a play](../code/calc/variants/stateless_dealing_rule.py), and none with the exact rounding.<sup>measured</sup> Every comparison is made by products, not by residue tests, whose masks, dealt by sums, would fail Lemma 1. The test on $`\mathbf{z}`$ is an *arc test*: open $`\psi - R'`$ for $`\psi = \zeta + 8c\mathbf{s}_1`$ and a slot $`R'`$, and compare $`R'`$ with a public arc. The rounded nonce takes $`p`$ values, fewer than the standard's $`2^{20}`$, so the box is narrowed to $`\lvert z \rvert \le 523{,}579`$ in each coefficient, which is the arc $`1{,}577 \le \psi \le 8{,}378{,}848`$. For every shift the passing values lie among those of eight residues, and the lowest value, with its nine, never passes, so the number of passing residues, 8 × 1,047,159, is independent of $`c\mathbf{s}_1`$: the arc equals the box at all 393 shifts.<sup>[computed](../code/calc/variants/stateless_dealing_nonce.py)</sup> The low part takes arc tests too, whose verdict on a coefficient is a failure, a pass, or a pass with a hint, as in that circuit. What opens bare, each after the check of what it reads, is each value under its slot, the digits of the rounding, which give $`\mathbf{w}_1`$, and the verdicts. The verdicts are checked in their turn, and each party counts the hints, before a pass releases the response $`\mathbf{z}`$. A verdict announced falsely would release a rejected response. So would an attempt with more than $`\omega`$ hints, about one in 260 of those that pass both norm tests.<sup>[computed](../code/calc/bounds/reductions.py)</sup> $`\psi`$ never opens, since its low bits show $`\zeta`$. The first accepted attempt in a fixed order is released, so the form is **unique**.

**Claim 1** (sketch). *Let an adversary corrupt up to 8 of the 25 parties, chosen at the start, and the coordinator, and copy and rewind honest parties, as in the theorem on checked seeds. Let key generation be ideal and give one record, and let all copies run one version. For every fixed hash function, a valid signature on a message that no honest party approved, or one on an approved message other than that of its first attempt that passes on true values, gives a strong forgery against stock ML-DSA-65 with fresh nonces and $`\mathbf{t}`$ given in full, at one call at most per attempt in reach (up to 1,024 per message) and about 3.5 calls per signature (4.8 at six passes of the stock loop), up to the pseudorandomness of the rounded inner products (module learning with rounding, for the rounding $`\lfloor p\zeta/q \rfloor`$ at $`p = (q - 1)/8`$, told from the same rounding of uniform residues, with one sample for each query of $`G`$; rung 4a), the statistical terms of the exact tests, with their premise on the matrix for the statistic $`\varepsilon'`$ below, the pseudorandom function for the private seeds, and the terms of the theorem on checked seeds for pairwise keys, tags, cookies, equal histories, tests and checks, the test of bits among them, at up to $`2^{22}`$ values, with $`G`$ a random oracle, and $`2^{-25{,}586}`$ per call, at 6 to 13,107 passes of the stock loop, for a forgery that equals a dropped answer.* The last term is $`13{,}107 \cdot 2^{-25{,}600}`$, since an answer fixes the nonce of its pass, which is uniform on $`2^{20 \cdot 1280}`$ values. The low bits of $`\zeta`$ enter only $`D = \zeta' - R`$, $`\psi - R'`$ and masked products, under slots and masks dealt after the history fixes what they cover, so by Lemma 1 every opening over all histories is canonical ($`\mathbf{w}_1`$, a verdict, the released signature), uniform under a fresh mask, fixed up to shifts that the cheaters know, or a function of these, as the digits of the rounding are. The outputs read $`\mathbf{k}`$ only through $`\lfloor p\zeta/q \rfloor`$, since the verdict of the arc test is a function of $`\mathbf{y}`$ and $`c\mathbf{s}_1`$, so a reduction that holds the ML-DSA key replaces each $`\zeta`$ by a uniform value. It plants a sample in every answer of $`G`$, since it cannot know which labels will be signed. What is left is an exact signer with a narrowed box, whose accepted attempts come from stock signatures that land in the box, which 29% of them do ([computed](../code/calc/variants/stateless_dealing_costs.py)).<sup>sketch</sup>

[The proof of the exact tests](exact-tests.md#4-one-view) takes a nonce uniform on $`2^{20}`$ values, and it carries over to this one, uniform on $`1{,}047{,}552`$ values but for the lowest, which has weight $`9/8`$. Whatever $`c\mathbf{s}_1`$ is, the passing values form one interval of $`1{,}047{,}159`$, and the failing ones weigh $`393 + 1/8`$ in at most two short intervals. So at frequency $`\nu`$ the moduli sum to at most $`3/\sin(\pi\nu/q) + 1/8`$. From $`\nu = 15`$ to $`0.47q`$ this is at most $`3q/2\nu`$, which over the weight $`q/8`$ is that proof's envelope $`12/\nu`$, and the envelope also holds at the frequencies up to 14. Above $`0.47q`$ the sum can pass it by 3.2% and the bound by 4.2%. So we raise the envelope there to $`12.5/\nu`$, since $`3/\sin(\pi\nu/q) + 1/8 \le 25q/16\nu`$, and call the statistic $`\varepsilon'(\mathbf{A})`$. The raise adds 0.062 to $`\Lambda_y(1) \approx 326.9`$, the sum of the envelope over all frequencies, and at most $`2^{-21.4}`$ to each sum $`\Lambda_y(m)`$ of a higher power, so each term of [the mean over matrices](exact-tests.md#5-the-mean-over-a-uniform-matrix) grows by at most 0.35 bit, and the mean is at most $`2^{-400.2}`$.<sup>[computed](../code/calc/variants/stateless_dealing_nonce.py)</sup> The call is tuned as in [Gyre's proof](gyre.md#4-proof-of-theorem-1), with the same factor $`\kappa = (2^{23}/q)^{1280}`$, so a simulated attempt lies within $`(\kappa + 1)\varepsilon'(\mathbf{A})/2 + 2^{-298}`$ of a real one. Attempts after the first accepted one are simulated with no call.<sup>sketch</sup>

## Tables of inputs

Tables A to C list what the seedless form adds to [the tables of the signer on checked seeds](stateless-seeded.md#tables-of-inputs), or change in them, in [the readings of the definitions](../specs/definitions.md#descriptions-inputs-and-parameter-sets). That file is *the base*. Its row inputs falls away, and so do the words on blocks, seeds and moves in its other rows. Table 1 takes the place of its rounds. **All its other rows, its paragraphs on keys, on labels and histories and on restarts, its five rules, its steps 2 and 4, the groups and pads of its step 3 and the two paragraphs above its Table 1 hold at each round, from the first on, the range of each value included.** Table C takes the place of its rows circuit and end, of A.7 in its row on $`\mathbf{E}`$, and of its step 6. Round 33 there is the last round here, rounds 1 to 32 are the rounds before it, and a transcript in a rejection is read by these tables. A refusal is one fixed word and closes nothing, and the claim bears each refused try. The plan that fails and the lemmas have no steps, so they have no table.

**Table 1.** The order of steps. A *level* is a dealing of masks and then the parts of its products with a point of the test, and a *check* is a dealing of zeros and then its points, as in the base.

| Steps in order |
|-|
| slots of the nonce (Table B); $`D`$ with the levels of adders, comparisons and $`\ell_3`$; check 1; slots of the rounding; their $`D`$ with its levels; check 2; $`\mathbf{E}`$; slots of the tests; the values under them with their levels; check 3; verdicts; check 4; the share of $`\mathbf{z}`$, or the cookie *rejected* |

Seven [duties of the exact circuit](../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box) are met in another way. The nonce serves on each branch of its attempt, no echo spends an attempt, and a failed check voids nothing and allows a replay, since each slot holds an honest residue that is drawn under its history, and $`\mathbf{E}`$, the verdicts and $`\mathbf{z}`$ open only on checked values. Tags and pads that read $`V`$ take the place of echoes. Products read values that only the next check tests, since their masks are fresh under $`V`$. A mask enters the parts of its own level, a zero its own check, and bits the points of their two tests, before their test has passed. All shares of an attempt, those of the nonce among them, can be formed again from the store and a transcript, so they are not erased. The other duties stand.

**Table A.** Keys and labels.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal, take a record, take a key | the form | trusted | the caller, and at "take a key" the dealer's string; it takes the place of the blocks in $`\mathsf{kid}`$, $`\mathsf{ver}`$ and the copies that must be equal |
| deal | fresh bytes | trusted | they also give $`\mathbf{k}`$, uniform and apart from all else, its sharing of degree 8 and one seed for each party, apart from all else; a second deal shares none of these |
| take a record | share of $`\mathbf{k}`$ | trusted | this dealer, with the share of $`\mathbf{s}_1`$; its length is formed |
| | seed | trusted | this dealer, with the shares; a party does not draw it, since two takes of one record would deal two values on the same streams, and the corrections would show their bits |
| load | share of $`\mathbf{k}`$, seed | as the base | the digest of the store covers both |
| | none | formed | $`\mathsf{ver}`$ also digests the rules of this file: the length of $`\mathbf{k}`$, the adders, reductions, comparisons and chains of products, the level and place of each value, and all constants |
| start an attempt | none | formed | the first $`V`$, as in the base; the share of $`\zeta`$ for the label $`\ell = (\mathsf{ver}, \mathsf{kid}, \mu, a, \iota)`$, where $`\iota`$ is $`j`$; the vector is uniform values, by rejection, from $`G(\ell, 0), G(\ell, 1), \dots`$ under a kind of its own; these calls count in $`Q_h`$, and the first call on a label fixes its sample |

**Table B.** A dealing of slots, in two rounds.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | none | formed | places $`0, 1, \dots`$, one for each slot of this dealing, with the low part before the arcs; the dealers of place $`\pi`$, the 9 parties from number $`1 + (\pi \bmod 25)`$ on in cyclic order; its values, uniform below $`q`$, from the seed under the present $`V`$ and $`\pi`$; for each bit a polynomial through the bit at 0 and the streams of the 8 parties after it; $`M_i`$ as in the base; $`Z_i`$ as a zero of the base; a role for bits and one for $`Z_i`$; one header |
| take a dealing | headers | as the base | a list; a body holds 16 hashes, or a root |
| | correction of dealer $`i`$ | tested | as the base; it holds values for bits, $`M_i`$ and $`Z_i`$ unless $`j`$ is $`i`$ or among the 8, 9 or 16 after $`i`$; 23 values for each place whose list holds $`i`$, in order; the hash covers all |
| | $`\gamma_i`$, $`\theta`$ | formed | as the base, apart for the two tests; $`T_i`$ covers all bits of $`i`$; the first power is $`\gamma_i^1`$ |
| take the tests | points of both tests, as one item | tested | a list, in which the first fits degree 8, and the second fits degree 16 and is 0 at 0 |
| use a slot | none | formed | $`R`$ as the sum of $`2^i`$ times all dealt bits; its bits by adders, reduced by the multiples up to $`9q`$; the first masks under a history that holds the headers; one value under each slot |

**Table C.** The seedless form, at a party and at the coordinator.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| open under slots | none | formed | $`\zeta'`$; $`s`$ of Algorithm 4; $`v = s - \mathbf{w}_1 + 16c(\mathbf{t} - \mathbf{A}\mathbf{s}_1)`$, with the stored $`\mathbf{t}`$, and $`\psi`$; each opens as $`o`$, the value less its $`R`$, a plain value of the base |
| take an opening | values under slots, masked products, verdicts | free | counts are formed, with 14 or 22 verdicts to a value |
| compare | thresholds | formed | from the values of its own transcript, $`c`$, $`\mathbf{w}_1`$, the stored $`\mathbf{t}`$ and the constants of the arc and of Algorithm 5; for $`\vartheta_x = (x - o) \bmod q`$, $`[x \le v \lt x'] = [R \ge \vartheta_x] - [R \ge \vartheta_{x'}] + [\vartheta_x \gt \vartheta_{x'}]`$, since the rule of the linked file is for $`v + R`$ |
| circuit | none | formed | carry, $`\ell_3`$, $`b_0`$ and $`\mathbf{y}`$ as under *The nonce*; $`\mathbf{E}`$ by lines 6 to 8 of Algorithm 4, five digits to a value; the verdicts by lines 4 to 7 of Algorithm 5 and by the arc, sent as plain values after check 3; nothing else opens |
| checks, $`\mathbf{E}`$, cookies | points, cookies | as the base | $`\mathbf{w}_1 = (D + \mathbf{E}) \bmod 16`$, with the $`D`$ of the rounding |
| end | verdict | formed | once check 4 has passed: a pass if no verdict is a failure and at most $`\omega`$ are hints; else the cookie *rejected*, which comes at no other step; no attempt is void |
| release | rejections | as the base | the share of $`\mathbf{z}`$ takes the place of the share of $`\mathbf{m}`$ |
| coordinator, last round | shares of $`\mathbf{z}`$ | free | from 9 parties or more; it forms the hints from $`\mathbf{z}`$, and the signature leaves only if the stock verifier accepts it |

*Free fields.* A history fixes all lists, places and honest values, and a header fixes the bits of its dealer. Once both tests have passed, a cheater has dealt any 23 bits for each of its places, and the sum of nine values lies under $`10q`$, which the reduction bears. An honest test $`Z_i + \dots`$ is a uniform zero under one challenge, and a cheater knows all points of its own, so the points and a refusal show nothing. A false value under a slot or a false product moves only masked products and values under slots that are dealt later, until the next check fails. $`\mathbf{E}`$ and verdicts open only on checked values, and a verdict opens nothing and ends nothing before its own check. A false share of $`\mathbf{z}`$ fails at the verifier. Versions add their counts, and each has its own signature, as [for the stateless signer](stateless.md#4-theorems).<sup>sketch</sup>

## What they cost

The busiest party is costed with the model of the signer on checked seeds, counting 23 bits to an element. The unit costs are:

- a dealt value, $`(N - f - 2)/(N - f)`$ elements;
- an opening, $`(2f + 1)/N`$;
- a bit that one dealer deals alone, $`(N - f - 2)/N`$;
- a chosen bit, $`(N - f - 1)/N`$.<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup>

The seedless form is priced at its own pass rate of 0.195. Only bytes sent are counted, including tests and checks. Headers and tags are not counted; tags add 0.9 to 1.6 MB. As a control of the model, the same unit costs put the signer on checked seeds at the 805 kB per attempt that [its file](stateless-seeded.md#what-it-costs) states with one digit of $`\mathbf{E}`$ to an element (801 with five), and at 4.3 MB per signature for its pass rate of 0.185. They give majority Gyre 617 kB per attempt, beside 621 in [its runs](../benchmarks/designs/gyre.md#bytes-attempt-t17-n25-f8-batch32-at-once1).<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup>

| Form at $`N = 25`$, $`f = 8`$, all parties live | MB per signature, busiest party | Keys per party | Rung | Unique |
|-|-|-|-|-|
| seedless form: rounded nonce, dealt slots, secret tests | 97 with rippling adders, 115 with prefix adders (tags add 1.6 and 0.9) | a share of 15,616 coefficients | 4a | yes |

A slot costs 613 products with rippling adders or 756 with prefix adders. An attempt uses 5,632 slots, for the low bits of the nonce, the rounding of the commitment and two arc tests. With 31 to 65 products beside each slot, that is 3.7 or 4.5 million products per attempt, in 399 or 219 rounds, with three slot dealings in sequence. Attempts can run in parallel, at a cost in bytes beyond what the table counts.<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup> The form needs no subset keys, so the bound on seeds checked by their holders does not apply to it. Whether it can go on with $`2f + 1 = 17`$ live parties is open. It would need a proof from each party, as [the stateless signer](stateless.md) has with $`2f + 1`$ live parties, and a way to settle disputed dealings with no state. The set of dealers would have to enter the history before they deal: in a play, sets of 17 named after the dealing gave the masked value at 50 of 50 places in 30 runs, and at none when the history held the set.<sup>[measured](../code/calc/variants/stateless_dealing_rule.py)</sup>

## What dropped rules give away

[A toy](../code/calc/variants/stateless_dealing_inputs.py) runs through the moves of Table 2. Seven parties take part, two of them corrupt, with three dealers to a slot. It works on two coefficients and uses an extension field $`\mathbb{K}`$ of degree 2, a key of 81 values, narrower windows and $`\omega = 1`$. It decides whether a signature is valid by running the steps of FIPS 204 on two coefficients. Its key dealer is ideal. No play tries keys.

Its 37 moves were each run twice. A move succeeded in both runs when its rule was dropped, and never when all rules were in place.<sup>[measured](../code/calc/variants/stateless_dealing_inputs.py)</sup>

[The same parties at full size](../code/calc/variants/stateless_dealing_full.py), with $`\mathbb{K}`$ of degree 8 and a key of 61 ring elements, signed twice. The stock verifier accepted both signatures, and rejected both for another message. After all parties restarted, and after a second dealing by a cheater, signing gave the same signature again.<sup>[measured](../code/calc/variants/stateless_dealing_full.py)</sup>

**Table 2.** Moves of a lying coordinator beside two cheaters, each with its rule dropped, at the size of the toy. Semicolons part the moves. A check that is dropped leaves its values to the next one. "The key" means that the play computed $`\mathbf{s}_1`$ from what the cheaters saw.<sup>[measured](../code/calc/variants/stateless_dealing_inputs.py)</sup>

| Table | Rule dropped | What showed or passed |
|-|-|-|
| A | the seed comes from the dealer; it is apart from the pair keys; the digest covers it; $`\mathsf{ver}`$ or $`\mu`$ in labels; $`\mathsf{ver}`$ in the first $`V`$ | the key |
| A | the place in labels | [at full size](../code/calc/variants/stateless_dealing_full.py), $`\mathbf{s}_1`$ up to one polynomial from one signature, which leaves module LWE of rank 1 (block size 50 or less by the core-SVP method, against 624; estimated, not solved) |
| A | the attempt in labels | no signature in five attempts |
| B | formed dealers; $`V`$ or the place in a value; the present $`V`$ in values and streams of the later slots, while headers and challenges keep it; one place for each slot of a dealing | the key |
| B | a role for $`Z_i`$ | the first two bits that each honest dealer deals, as many as the degree of $`\mathbb{K}`$ (8 of one value at full size) |
| B | the header covers $`Z_i`$; $`\gamma_i`$ reads this header; it reads no other; $`\theta`$ reads all; the first power is $`\gamma_i^1`$; the degree of the test of bits; its value at 0; the degree of the bits | the key |
| B | $`Z_i`$ | $`fe`$ equations modulo $`q`$ on the bits of an honest dealer, for $`f`$ cheaters and $`\mathbb{K}`$ of degree $`e`$. In the toy these are 4 equations on 23 bits, which give the key. At 25 parties they are 64 equations on 10,557 bits or more, and we know no move from them to the key |
| B | honest values lie below $`q`$ | a value under the slots of $`2^{22}`$ histories, within 16, by a count in the clear, for a slot with one honest dealer |
| B | $`R`$ is formed from the bits; the last multiple of $`q`$; masks follow their values | the key |
| C | one value under a slot; $`\psi`$ opens under its slot; the range of $`D`$; check 1 together with late slots; check 2; the degree of $`\mathbf{E}`$ | the key |
| C | check 3 | $`\psi`$ |
| C | check 4 | a second signature; the response of a failed attempt |
| C | thresholds for $`v - R`$; the count of hints | the response of a failed attempt |

Four rules gave the toy no move when each was dropped with the rest in place: with only one of them missing, its moves gained nothing (0 of 11 runs).<sup>[measured](../code/calc/variants/stateless_dealing_inputs.py)</sup> The claim counts on two of these, late slots and the bit $`b_0`$. It does not count on check 1, a second guard added to late slots, or on $`\mathsf{kid}`$ in labels, which is there for a second record.

Once late slots are dropped, the values, streams, headers and challenges of the later slots all take as input the first $`V`$ and the number of their round. This drop, the row on the present $`V`$ and the row on masks each change the history read by a stream of the base.

Plays of three kinds are beyond the reach of the claim: the plays on the dealer's seed, on the digest and on $`\mathsf{ver}`$. In that order, they exploit a record taken a second time, a fault in a store, and a second version that shifts the centre of the nonce and signs validly.

In the play on the last multiple, an honest value just under $`q`$ is planted. To save runs, the plays pick messages in the clear by their verdict.

## Limits and attacks

- **Liveness of all 25 parties.** The priced form cannot sign without every party, and any party that falls silent blocks a signature.
- **Faults.** As with any deterministic signer, one fault at an honest party under a repeated request reveals that party's share. Any $`f + 1`$ stored states leak the key and all signatures.
- **The premise** is module learning with rounding over a prime modulus, at $`q/p \approx 8`$ (rung 4a).
  - *Margin.* The attack of Arora and Ge described below, priced at the square of its count of monomials, puts the key at 192.3 bits, 11.5 bits short of the 203.8 bits of a stock key in [the model Gates](../security/margins.md#five-cost-models). The checks bind first: 162 bits per hash query, at $`2^{18}`$ gates a query, lie 23.8 bits short, and a field of degree 16 removes this.<sup>estimated</sup>
  - *Reduction.* We have no reduction from LWE with Gaussian noise. The planting step of [the generator's reduction](../security/generator.md#the-reduction-to-lwe), adapted from [Bogdanov et al., 2016](../references.md#bgmrr16), does carry over. Sample for sample, the premise follows from module LWE of rank 60 with noise uniform over eight values, and over nine values at the shown places, which occur once in $`q/9`$.<sup>sketch</sup>
  - *No small cell.* The rounding must leave no small cell. With $`q = 8p + 1`$, the plain quotient $`\lfloor \zeta/8 \rfloor`$ reaches its top value only at $`\zeta = q - 1`$. One coefficient in $`q`$ would then be an exact linear equation, and a distinguisher would obtain $`\mathbf{k}`$ from about $`61 \cdot 256 \cdot q \approx 2^{37}`$ coefficients, one equation for each of its unknowns ($`2^{29}`$ queries of $`G`$, at 256 coefficients each). As far as we know, no attack on the signer follows, given that on such an attempt it shows only $`\mathbf{w}_1`$ and verdicts. Even so, the bound would be void.
  - *Reference distribution.* The comparison in the premise is between the rounded values and the same rounding of uniform residues. With the uniform distribution on $`p`$ values as the reference instead, the premise would fail, at advantage one half, from about $`2^{19}`$ queries of $`G`$. The distinguisher counts the lowest value, which has probability $`9/q`$ and not $`1/p`$.<sup>[computed](../code/calc/variants/dealing_lowest_value.py)</sup>
  - *Lemma 2 on the rounded value.* Outside the lowest cell, $`\zeta - 8\lfloor p\zeta/q \rfloor`$ ranges over the eight values 1 to 8, so each such sample is an equation of degree 8 in $`\mathbf{k}`$, as in the algorithm of [Arora and Ge, 2011](https://doi.org/10.1007/978-3-642-22006-7_34). With 1,536 unknowns the monomials of degree at most 8 number $`\binom{1544}{8} \approx 2^{69}`$, as many as the samples from $`2^{59}`$ attempts at 1,280 each. Capping attempts bounds what the signer shows, but not the samples that the reduction draws.
  - *Key length.* The key therefore has 61 ring elements. That makes $`\binom{15624}{8} \approx 2^{96}`$ monomials, whose square is $`2^{192}`$. The longer key adds no bytes to what is sent.
- **Every opening must be classified.** Any one of the following brings back the attacks above:
  - a single residue test with a mask whose parts are added;
  - a single bare square of such a dealt value;
  - a slot dealt before what it masks is fixed;
  - a slot whose bits come from dealt squares;
  - a single opening of $`\psi`$ with a key-linear $`\xi`$.

  Each opening of an implementation must be canonical, or meet Lemma 1 under a named history.
- **A narrowed box.** For each signature the reduction makes about 3.5 queries to the stock signer,<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup> or $`3.5/0.73 = 4.8`$ with six passes of the stock loop, which answer a query with chance 0.73. The distribution of the signatures differs from that of a single signer.
- **Checks.** Here the checks span up to about $`2^{22}`$ values. Over the field of degree 8, with $`q^8 \approx 2^{184}`$ elements, this leaves them about 162 bits per hash query, and on checked seeds the figure is 166.<sup>[computed](../code/calc/variants/stateless_seeded_costs.py)</sup>
- **Cost.** The dealt bits and full adders alone make up 53 MB of the cost of a signature. At this size, subset keys are still the cheaper source of canonical randomness.<sup>[computed](../code/calc/variants/stateless_dealing_costs.py)</sup>

## Neighbours

Seeds on the complements of a covering design, with false pieces weeded out by a majority or by zero-knowledge proofs, originate with [Micali and Sidney, 1995](../references.md#ms95). [Cramer, Damgård and Ishai, 2005](../references.md#pw-prss) introduced pseudorandom secret sharing, and [Benhamouda et al., 2021](../references.md#gprss) gave coverings for it. [The signer on checked seeds](../ideas/test-opened/stateless-seeded.md) notes that re-dealing does harm, and Lemma 1 gives this the form of a rule with two conditions.

Proofs that a nonce comes from a committed key appear in [MuSig-DN](../references.md#musig-dn) and in [Garillot, Kondi, Mohassel and Nikolaenko, 2021](../references.md#gkmn21). Stateless signing from pseudorandom correlation functions is due to [Kondi, Orlandi and Roy, 2023](../references.md#kor23). [Bonte, Smart and Tanguy, 2020](https://eprint.iacr.org/2020/214) evaluate a pseudorandom function inside an honest-majority computation of a deterministic signer, and [THED](../references.md#thed) derives ML-DSA nonces from a PRF on an encrypted key.

The seedless form's generator is the LWR function $`\lfloor \langle \mathbf{a}, \mathbf{k} \rangle \rceil_p`$ of [Banerjee, Peikert and Rosen, 2012](https://www.iacr.org/archive/eurocrypt2012/72370713/72370713.pdf), rounded down as their section 2 allows. Its input is hashed, $`\mathbf{a} = G(x)`$, as in [Boneh, Lewi, Montgomery and Raghunathan, 2013](https://eprint.iacr.org/2015/220) (section 1), who also build distributed PRFs from such functions (section 7.1.1). Distributed PRFs go back to Micali and Sidney, 1995, and to Naor, Pinkas and Reingold, 1999. Lattice instances are in the map as [almost key-homomorphic PRFs](../references.md#pw-lattice-dprf).

The Legendre PRF was proposed for multiparty computation by [Grassi et al., 2016](https://eprint.iacr.org/2016/542), who evaluate it under a random square. [Cascudo and Schnyder](../references.md#cascudo-schnyder) evaluate power-residue symbols by opening a random power. Both open under a shared random mask, which fails Lemma 1 if a stateless signer deals it by sums.

The way of obtaining the bits of a shared value by opening it less a residue with shared bits was introduced by [Damgård, Fitzi, Kiltz, Nielsen and Toft](../references.md#dfknt06). [edaBits](https://eprint.iacr.org/2020/338) are values shared both as a residue and bit by bit. [Baccarini, Blanton and Yuan](../references.md#bby23) let $`f + 1`$ parties each input a value and its bits, and join the values with adders. This page reduces a sum of nine such values modulo $`q`$. Randomness labelled by the transcript is the tool used in resettable zero knowledge and resettable secure computation, which the stateless signer cites.

## Evidence

The counts of products, rounds and bytes are the output of [a script](../code/calc/variants/stateless_dealing_costs.py) that evaluates each circuit in the clear and checks it. [Another script](../code/calc/variants/stateless_dealing_nonce.py) checks the identity for the nonce, the arc and the envelope on each residue. [Toy programs](../code/calc/variants/stateless_dealing_rule.py) run the other measured attacks, and [the toy behind Table 2](../code/calc/variants/stateless_dealing_inputs.py) steps through the moves listed there.
