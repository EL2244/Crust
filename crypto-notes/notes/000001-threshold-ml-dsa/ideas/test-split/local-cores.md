# Local rejection tests with preprocessed rounding

Here we sketch an idea. Each signer applies the rejection test to its own piece of the response with the commitment kept hidden, and only attempts that pass incur the costly part of hiding the commitment. The starting points are [the all-live signer](all-live.md) and [Nunatak on cores](../test-opened/nunatak-cores.md).

## Motivation

In [the all-live signer](all-live.md), all holders sign. Each of them tests its own piece of the response with the commitment $`\mathbf{w}`$ open, the way Rime does. A local test must hide its signer's shift $`c\mathbf{s}`$, and its pass rate drops as the shift grows longer. When $`\mathbf{w}`$ is open, that shift consists of two parts, $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$. Relative to the noise hiding it, $`c\mathbf{s}_2`$ is the longer one.

Keeping $`\mathbf{w}`$ hidden leaves the local test with only $`c\mathbf{s}_1`$ to hide, [under a third of the shift](../../code/calc/variants/local_cores_tables.py), and a much larger number of signers can then pass together. For $`c\mathbf{s}_2`$ the method of Gyre applies. The low bits of $`\mathbf{w} - c\mathbf{s}_2`$ are opened, and the attempt goes on only when they fall within [a public window](../test-opened/wrapped-response.md).

The challenge needs the high bits of $`\mathbf{w}`$ all the same, which forces $`\mathbf{w}`$ to be rounded inside the MPC that the signers run under an honest majority. Carried out in every attempt, that rounding would be costly, and many attempts fail their tests. The design here prepares the costly part beforehand and uses it up only in attempts that pass.

## Protocol

The costly part of a rounding is independent of the nonce. It consists of a shared random value with its top digits held as shared bits. We refer to it as a *preprocessed digit value*. These values are the cores of Nunatak on cores. Every value is split into blocks. Opening a block requires help from certain signers, and an opened block is used up. Each attempt runs in three steps.

1. Before the message arrives, every signer sends the top bits of its piece of $`\mathbf{w}`$, masked by the digit value.
2. Once the message arrives, the high bits $`\mathbf{w}_1`$ are opened. Every signer tests its piece of $`\mathbf{z}`$ and replies with a single bit, accept or refuse.
3. When every signer accepts, the low part is opened, one check confirms all opened values, and the signers release their responses under masks summing to zero.

A refusal in step 2 leaves that signer's blocks closed, and an honest coordinator opens nothing more. Since no response has been released, the honest pieces of $`\mathbf{w}`$ add up to a uniform value. As a result, the masked top bits from step 1 reveal nothing about the digit value. On top of this, each attempt adds a fresh hidden *dither*, uniform modulo 16 at each place, and this makes $`\mathbf{w}_1`$ uniform regardless of the digit value. This allows the next attempt to use the same value. A refused attempt costs only its cheap messages.

There is a further benefit. Ordinarily a nonce holds back a reserve of noise that its test may not draw on, so that its commitment appears uniform. In this design the sum of the pieces of $`\mathbf{w}`$ is the only thing ever fixed, which lets the honest signers share a single reserve rather than hold one apiece. The same step [also benefits other signers](masked-images.md).

## Setting

Each signature is produced by $`T = 2f + 1`$ signers, who are either all $`N`$ parties or, on a ramp key, any $`T`$ of the $`N`$. On a ramp key the design is [only sketched](../../proofs/local-cores.md#6-a-ramp-and-what-an-attempt-costs). Corruption is static and limited to $`f`$ parties, and the coordinator is not trusted. The verifier is FIPS 204 at ML-DSA-65 with no changes, and $`\mathbf{t}_0`$ is public. Hardness is assumed for MLWE at the widths of the key (the lattice problems of ML-DSA, at other distributions or sizes) and for SelfTargetMSIS (one of the lattice problems on which ML-DSA-65 itself is based), and the hash is programmed, under classical queries. The MPC further needs a PRF, ML-KEM under authentic keys and hashes modelled as random oracles. Sketches cover [adaptive corruption](../../proofs/cores-adaptive.md#6-local-tests-on-cores) and [quantum queries](../../proofs/seed-engine-quantum.md#6-signers-on-cores-and-serac).

## Cost compared with other designs

The MPC gets its randomness either from seeds, with a seed for every set of all but $`f`$ parties, or from [keys shared by smaller groups](../../proofs/wedge-dealing.md), namely groups of five or pairs. Each party sends more as the groups shrink. Relative to the all-live signer, which opens $`\mathbf{w}`$ and does without an MPC, this design sends fewer bytes when it uses seeds or keys of groups of five, and more when it uses pair keys, by counts [for this design](../../code/calc/variants/local_cores_costs.py) and [for the all-live signer](../../code/calc/variants/masked_images.py) at about 16 rounds.

In the 17-of-25 case, [Pingo](../test-hidden/pingo.md) transmits fewer bytes under the same assumptions. It has one joint test, and it verifies that test's inputs on shares under a majority. [Nunatak on cores](../test-opened/nunatak-cores.md) is close in bytes to [the cheapest count](../../code/calc/variants/seed_packed_costs.py) for this design, and its assumptions are closer to the standards. [A centred row](../test-hidden/fewer-attempts.md#centring-one-row-of-the-commitment) opens $`\mathbf{w}`$ and involves no MPC. According to [its count](../../code/calc/variants/masked_images.py), it transmits fewer bytes than this design on shared keys, and slightly fewer on seeds with 25 signers, unless this design uses [circulant codes](../../proofs/cores-circulant.md). A party can [receive](../../code/calc/variants/local_cores_costs.py) several times as many bytes as it sends.

## A narrow secret test

The public window places a margin as wide as the largest shift $`c\mathbf{s}_2`$ between the low part and every cut, and shifts approaching this size are very rare. With [a smaller margin](../../proofs/lower-bounds/plain-nonce.md#9-a-margin-below-beta), a shift like that can carry a coefficient across a cut. A secret test can reject these crossings, but this works only while the low part stays hidden near a cut. Where an opened value lies inside the window, a rejection can have no other cause, and so it reveals the crossing. Accordingly, the signers begin by opening only the top bits of the low part, and at that stage few of the places lie near a cut. One secret test on these places checks the window and the side of the cut, and its result, a single bit, is made public. The other places are opened in their entirety, under the full margin. The test brings down the number of attempts and adds rounds, and it spends a preprocessed digit value in the way an opening does. The idea has not been proved. Even at zero cost the test leaves more bytes than [Pingo](../test-hidden/pingo.md) sends, on the engines that [the estimate](../../proofs/atlas-estimates.md#testing-pieces-first-costs-a-rounding-in-each-attempt) counts.<sup>[estimated](../../code/calc/atlas/mixed-tests.py)</sup>

## Limitations

- From their shares of $`\mathbf{s}_2`$ and the public $`\mathbf{t}`$, any $`f + 1`$ holders can reconstruct the key, even though a signature needs all $`2f + 1`$. The same holds for Nunatak on cores. Designs with local pieces alone, such as the all-live signer, degrade more gradually.
- If a signer is cloned or reset, it opens a block a second time, and that exposes $`\mathbf{s}_2`$ in the block. With $`f`$ cheaters, this [reveals the key](../../proofs/cores-joined.md).
- One cheater can force a batch to fail without being identified, throwing away an entire pool of 128 digit values. A pool is kept in memory only and is tied to one signer set.
- As in the all-live signer, the secrecy of the key rests on the masks of the release in step 3: they alone keep a single response free of the key.
- Many signatures on the approved message can follow from one approval, and batches proceed without waiting for approval. For this reason security holds only up to fixed counts of releases and attempts, and the caller must stay within them. Runs of key generation multiply the bound, so the caller must cap these too. On a ramp key, a caller sees the releases of its sets and no others, and, unless all holders preprocess, the attempts of those sets and no others. It must therefore stay within the fraction $`(T - f)/(N - f)`$ of such a count.
- No refresh is possible for the pieces of $`\mathbf{s}_1`$.

## Credits

This design brings together [the all-live signer](all-live.md), the preprocessed digit values of [Nunatak on cores](../test-opened/nunatak-cores.md), and the [public window](../test-opened/wrapped-response.md) of Gyre.

[The signer in full](../../proofs/local-cores.md) · [preprocessed digit values](../../proofs/cores.md) · [their join to the MPC](../../proofs/cores-joined.md)
