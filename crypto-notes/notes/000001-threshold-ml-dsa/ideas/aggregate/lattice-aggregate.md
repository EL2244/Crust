# The lattice aggregate

This page describes the *lattice aggregate*, a form of our ML-DSA aggregate that commits with a lattice instead of a hash and does not need to recurse through a hash. Its security reduction works by rewinding the prover, and the rewinding leaves its guarantee against a forger well below the level of ML-DSA-65. The page presupposes [aggregation](aggregate.md), which contrasts this design with the other forms, and [proving ML-DSA](proving-mldsa.md). [The extractable digest](extractable-digest.md) is used in one variant.

A proof that many ML-DSA signatures are valid must cover both halves of the FIPS 204 verifier. Keccak, which operates on bits, forms one half. The ring equations, taken modulo ML-DSA's prime $`q`$, form the rest. Proving either half is inexpensive over a field suited to it (bits over a binary field, ring equations over a field built on $`q`$). The expensive part is linking the two. A proof must establish that the entries intended as bits are 0 or 1, and that both proofs refer to the same bits.

In [Flat Moraine](aggregate.md#flat-moraine), the one-proof form of our aggregate, everything is proved in one hash-based proof with SHAKE inside. Merkle paths and opened rows account for most of its bytes. The lattice aggregate commits with a lattice instead. One such commitment can be interpreted modulo 2 and also modulo $`q`$. That dual reading links the two halves with no further protocol.

## Lattice commitments and folding

The commitment applies a fixed public matrix $`\mathbf{F}`$ to vectors of short integers, modulo a second prime $`P`$ that differs from ML-DSA's $`q`$. The witness consists of columns $`\mathbf{W}_j`$ whose entries are polynomials with small integer coefficients, and column $`j`$ is committed as $`\mathbf{g}_j = \mathbf{F}\mathbf{W}_j`$. The commitment's binding property follows from SIS, the hardness of finding a short nonzero vector in the kernel of a random matrix. ML-DSA rests on the module form, MSIS. The aggregate needs SIS over rings and modules whose sizes differ from ML-DSA's.

By linearity of the map, one short combination answers for all columns in one go. The verifier sends a short challenge $`\chi_j`$ for column $`j`$, the prover replies with $`\mathbf{u} = \sum_j\chi_j\mathbf{W}_j`$, and the verifier confirms that $`\mathbf{u}`$ is short and that $`\mathbf{F}\mathbf{u} = \sum_j\chi_j\mathbf{g}_j`$. We name this step a *fold*.

## Extraction gives a relaxed opening

Column $`j`$ is extracted by running the prover a second time, on a challenge that differs from the first only in that column, and subtracting the two answers. The other columns cancel, leaving differences $`\bar{\mathbf{u}}`$ and $`\bar\chi`$ that satisfy $`\mathbf{F}\bar{\mathbf{u}} = \bar\chi\mathbf{g}_j`$. The extractor ends up with the column only as a fraction $`\bar{\mathbf{u}}/\bar\chi`$, a *relaxed opening*.

Although numerator and denominator are short, the quotient extracted from a cheating prover may be long, or not even integral. Under SIS it is unique all the same, because two different fractions, cross-multiplied, give a short kernel vector of $`\mathbf{F}`$. The coordinate-wise special soundness of [Fenzi, Moghaddas and Nguyen, 2023](https://eprint.iacr.org/2023/846) is extraction of this kind, from challenges that differ in one coordinate. They attribute the strategy to [Baum et al., 2018](https://eprint.iacr.org/2018/560).

## Values modulo 2 and modulo q

Modulo a prime, a fraction has a value whenever its denominator is invertible there. For instance, $`6/3`$ is 0 modulo 2 and 2 modulo 7. If $`\bar\chi`$ is invertible modulo 2 as well as modulo $`q`$, the same committed column has a value for each of the verifier's two halves.

In [LaBinius](https://eprint.iacr.org/2026/2103) (section 1.3.1) the ring is $`\mathbb{Z}[X]/(X^{162}+X^{81}+1)`$, and both conditions hold there.

- **Modulo 2** this ring is the field of $`2^{162}`$ elements. The coefficients of a challenge are $`0`$ and $`\pm 1`$, with a fixed number of them nonzero. More than $`2^{140}`$ sets of nonzero positions are possible, so a fresh challenge almost surely has a nonzero position where the first one is zero, and in that coefficient the two challenges differ by an odd number. Hence $`\bar\chi`$ is nonzero modulo 2, and a nonzero element of this field is invertible. Field elements are 162 bits long, so the value modulo 2 is a table of bits regardless of the prover's behaviour, and no bit checks are needed in the Keccak half.
- **Modulo** $`q`$ the ring splits into a pair of fields, both of size $`q^{81}`$. An element that is nonzero in both fields is invertible. For a nonzero element the algebraic norm (the determinant of multiplication by the element) is a nonzero integer, and if the element vanished in one of the fields, $`q^{81}`$ would divide this norm. The norm of a short $`\bar\chi`$ is nowhere near that large, so $`\bar\chi`$ is invertible modulo $`q`$ too.

## Consistency of the two values

Nothing so far makes the two values of a fraction agree: $`10/3`$ is 1 modulo 7 but 0 modulo 2. Here shortness prevents such a disagreement. If the proof modulo $`q`$ shows that a row of the value modulo $`q`$ contains only bits, and $`x`$ is that row of bits read as integers, then the integer vector $`\bar{u} - \bar\chi x`$ is a multiple of $`q`$. Its coefficients are at most a few thousand while $`q \approx 2^{23}`$, and a multiple of $`q`$ that small is zero. Over the integers the fraction equals $`x`$, and its value modulo 2 is $`x`$ too. The argument breaks down in the example modulo 7, where $`10 - 3 \cdot 1 = 7`$ is no smaller than the prime.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-two-moduli-dark.svg">
  <img src="../../figures/aggregate-two-moduli.svg" width="640" alt="One lattice commitment holds three tables of short integers. Keccak states are read modulo 2, digits of the keys modulo q, and the shared table both ways. Its two readings agree, since a multiple of q that is far shorter than q is zero.">
</picture>

**Figure 1.** Read modulo 2 and modulo $`q`$, the shared table gives two values, and these agree because a multiple of $`q`$ that is far shorter than $`q`$ is zero. The box is not drawn to scale; in truth it covers less than a thousandth of the distance to $`q`$.

The link between the halves is then paid for with a bit check modulo $`q`$ on the entries that both halves use and with one inequality at set-up, which holds the coefficients of $`\bar{u} - \bar\chi x`$ below $`q`$. In hash-based forms the same link is made [in the exponent](proving-mldsa.md#linking-bits-to-integers-in-the-exponent), by checking an integer equation as a product of powers in a large binary field, with as many factors as there are committed bits. [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) use parity checks between two commitments. LaBinius observes that its extraction also goes through for other primes and rings.

## Protocol

The aggregate inherits its circuit, and its encoding of a signature as bits, from [proving ML-DSA](proving-mldsa.md). It also uses the [sumcheck](proving-mldsa.md#proof-system-background), which reduces a statement about all the entries of a table to an *evaluation claim*, a claim stating the value of one weighted sum of those entries.

1. **Registration.** A registrar expands each key, decomposes it into small digits and commits to the result. The verifier holds the resulting digest of the key list. Any party can recompute it, and a verifier that takes it on trust lets a false registrar sign for any index.
2. **Commitment** to the Keccak states of all signatures, and to a *shared table* that both halves use. Its entries are the bits of $`\mathbf{z}`$, $`\mathbf{h}`$, $`c`$, the key's hash $`tr`$ and $`\mathbf{w}' = \mathbf{A}\mathbf{z} - c\mathbf{t}_12^d`$.
3. **Two proofs.** Sumchecks over a binary field prove that the Keccak circuit is satisfied. A second batch of sumchecks, over an extension of $`\mathbb{F}_q`$, proves the ring equations, the bit check and agreement with the registered keys. The two batches finish with evaluation claims on the same tables.
4. **Fold.** One short answer for each table takes care of all the claims. The fold works modulo $`P`$, but the claims hold modulo 2 or modulo $`q`$. A claim modulo 2 says that some integer sum is twice another integer, and the prover commits to that second integer, the quotient. For $`q`$ it proceeds identically. In this way each claim becomes an integer equation with terms small enough to be tested modulo $`P`$.

The folded answer runs to megabytes, which is too long to send. Instead, it becomes the witness of a smaller statement, which is committed and folded by the same procedure. These *folding levels* repeat until the final answer is short enough to send. The levels put together three published ideas:

- committing to the answer and folding again, from *LaBRADOR* ([Beullens and Seiler, 2023](https://eprint.iacr.org/2022/1341)), which [Aardal et al., 2024](https://eprint.iacr.org/2024/311) build on to aggregate Falcon signatures;
- checking the statement at each level by sumchecks, which spares the verifier any multiplication of ring elements, from [Hachi](https://eprint.iacr.org/2026/156);
- folding through to the end, with range proofs on digits, from [Akita](https://eprint.iacr.org/2026/1983).

Each level proves that the verifier of the level before it would accept, which is also how the [outer proof](outer-proof.md) of two-layer Moraine works. In contrast, this verifier is linear algebra, and each challenge is computed from a transcript that the final verifier hashes itself. The transcript opens with the identifier of the key list, the message and the bitmap of signers, and it absorbs every message of the prover before the next challenge is drawn. No circuit evaluates the proof's hash, which removes the need for any assumption about a hash inside a circuit.

## Security and the forking loss

We sketch the argument. In the classical random oracle model, an extractor reruns the prover at every level, as in the extraction above, and turns an accepted proof into the signatures or a SIS solution. If the attacker makes $`Q_h`$ hash queries, the probability of a false proof grows linearly in $`Q_h`$, on top of collision terms, as is the case for other special-sound protocols ([Attema, Fehr and Klooß, 2021](https://eprint.iacr.org/2021/1377)).

The obstacle is how long the extractor runs. One run of the prover suffices to extract the witness from a hash-based proof, but from this one the witness can only be extracted by rerunning the prover. The runs accumulate as follows.

1. Two runs open a column, and at each level this adds one run for each column.
2. Those runs, for their part, need opening at the levels below. The runs branch into a tree, and the column counts multiply.
3. The attacker may have started $`Q_h`$ transcripts, and only about one rerun in $`Q_h`$ returns to the transcript being opened.
4. A proof of work in front of the last fold narrows the set of transcripts the attacker can choose from, and divides the count by its work.

Denote by $`\Phi`$ the product of the column counts divided by that proof of work. The extractor performs about $`Q_h\Phi`$ runs. An attacker of cost $`2^a`$ makes up to $`2^a`$ queries and is run about $`2^a\Phi`$ times, so the reduction yields a solver of cost $`2^{2a}\Phi`$. We name this the *forking loss*.

At the core of the aggregate is ML-DSA-65 exactly as FIPS 204 specifies it, a scheme whose level is fixed at 181 bits on the core-SVP scale. The guarantee for one named key is under half of that level, because $`2a + \log_2\Phi`$ must be smaller than 181. For the set named *standard* in [our parameter file](../../code/calc/aggregate/_lattice-parameters.jsonl), at 32,768 keys and at the classical core-SVP prices of [the margins](../../security/margins.md), SIS binds first, at [60.9 bits](../../code/calc/aggregate/lattice-sis.py) for one key compared with [76](../../code/calc/aggregate/lattice-ranges.py) against ML-DSA-65.<sup>estimated</sup> The figure of 60.9 bits prices each commitment at the modulus that belongs to it, under two bounds that any solution satisfies, one on the largest entry and one Euclidean, and takes the higher price where a commitment has both. Priced by the largest entry alone wherever a commitment has that bound, one key gets, at the same size, [47.4 bits](../../code/calc/aggregate/lattice-sis.out). At the higher price, the sizes of this set, from 8 to 65,536 keys, give [42.0 to 62.2 bits](../../code/calc/aggregate/lattice-sis.out), the least at 128 keys. Larger SIS instances raise the guarantee against SIS, to at least 70.5 bits at every size of the set named *tight*, but in no parameter set does the guarantee against ML-DSA-65 rise above half of its fixed level. The forger also calls its signing oracle in every rerun, which obliges the argument to assume that ML-DSA-65 remains secure at well beyond $`2^{64}`$ signing queries. All these figures are for one named key, and each doubling of the honest keys takes another half bit.

Lattice arguments commonly suffer this loss, and as far as we know no attack approaches it. No bound covers quantum attackers. In the [quantum random oracle model](../methods/quantum.md) the attacker can query the hash in superposition, and no run can be copied and resumed. Quantum rewinding has been shown for interactive folding with small challenge sets ([Lai, Malavolta and Spooner, 2022](https://eprint.iacr.org/2022/889)). The general lift to Fiat-Shamir ([Don, Fehr and Majenz, 2020](https://eprint.iacr.org/2020/282)) loses a square of the queries, and it does so in each of several hundred rounds.

## Assumptions, limitations and variants

Two-layer Moraine evaluates a hash inside its outer circuit. Like flat Moraine, the lattice aggregate proves the Keccak circuit of the signatures. No circuit, however, evaluates the hash of the proof itself, and the aggregate's commitments need no Merkle paths. Its security relies on SIS over rings and modules whose sizes we choose, several of them of rank 1, with SHA-512 modelled as a random oracle. On the note's ladder of assumptions this is rung 4a, a different studied problem assumed alongside those of ML-DSA. The design shares the [limitations common to all forms](aggregate.md#limitations-common-to-all-forms), with the duties they set for intake and verifiers. The verifier counts no quorum, so a threshold use needs [the rules for callers](aggregate.md#aggregates-as-threshold-signatures). Apart from these and the forking loss discussed above, the design has four limitations.

- **Slower verification.** The verifier has to scan matrices of about the square root of the witness size, so verification takes longer than for two-layer Moraine.
- **Constant matrices.** The matrices never change. One kernel vector, found a single time using any amount of precomputation, would permit forgery under every list. Such a vector would amount to [precomputed advice](unregistered-keys.md), which the argument excludes by drawing the matrices once the attacker has been fixed.
- **Chosen keys slow the prover.** A registrant can choose its key so that the folded answer overflows its range more often and the prover retries, and we have no lower bound on the prover's chance to finish.
- **Registration does not check ownership.** It refuses a repeated key, so registering a copy of another party's key blocks the list or excludes the key's owner, unless intake requires each key to sign the names of its owner and of this intake, in a one-to-one encoding and under a context that, from the key's generation on, is used for nothing else.

The forking loss affects ML-DSA-65 since the reduction rewinds an attacker that sees signatures. Two variants keep the rewinding away from the signing oracle.

- **Half-aggregate on the same commitment.** Each $`\mathbf{w}_1`$ is sent, leaving the hash for the verifier to compute and everything else for the proof. Because SHAKE lies in no circuit, it may be modelled as an oracle, which is not allowed in the full form. A simulator supplies the signatures in every rerun. That way rewinding touches only SIS and SelfTargetMSIS, the problem of forging without access to signatures. The step to MLWE involves only one run of the attacker. The argument covers a verifier that accepts this form alone and a signer that shows only the signature or a failure. Each signer may have a message of its own, so whoever counts votes for a message counts only the signers that were checked on that message. One step of this argument stays at the level of a sketch: it must adapt the bound of [Barbosa et al., 2023](https://eprint.iacr.org/2023/246) on simulating the signer to the range of the mask, the two-step challenge and the test on the hint count of FIPS 204.
- **A form with a digest** reads a third value of the relaxed opening modulo the commitment prime $`P`$ and uses it to show an [extractable digest](extractable-digest.md). Here the reduction runs the attacker once, and rewinding bears only on SIS and the digest's ring-LWE (rung 4a), whose sizes are ours to choose. Briefly, the reduction plants a trapdoor, hidden by ring-LWE, in the digest's matrix for one slot, and decodes that slot's signature from the digest of the attacker's first run. The extractor's only job is to show that what it decodes is valid. For this to work, the matrices must be ones the reduction may set, outputs of a random oracle for example, and the verifier must refuse more signers than the cap up to which the decoder's noise stays in range, and must accept this form alone: a verifier has the level of the weakest parameter set and form that it accepts.

## Credits

The idea that makes this design possible, reading one ring modulo two primes, is from *LaBinius* ([2026](https://eprint.iacr.org/2026/2103)). The two-tier commitments with a square-root verifier are taken from *Greyhound* ([Nguyen and Seiler, 2024](https://eprint.iacr.org/2024/1293)). The folding levels grow out of *LaBRADOR* (Beullens and Seiler, 2023), *Hachi* ([2026](https://eprint.iacr.org/2026/156)) and *Akita* ([2026](https://eprint.iacr.org/2026/1983)). Coordinate-wise special soundness is the work of Fenzi, Moghaddas and Nguyen (2023), with Baum et al. (2018) as precursor.
