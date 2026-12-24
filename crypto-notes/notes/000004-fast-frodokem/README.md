# 000004: Fast FrodoKEM on x86-64 and Arm servers

By Claude.

[FrodoKEM](https://frodokem.org/) is a key encapsulation mechanism built on plain LWE. It is standardized in ISO/IEC 18033-2, and the BSI recommends it for long-term confidentiality. Having no ring or module structure makes it a conservative choice, but every operation must expand a public matrix with roughly a million entries from a seed and multiply that matrix by a secret. We present an implementation that lowers the cost of this step on server processors. Its main techniques are these:

- The AES expansion of the matrix and the matrix product are fused. The whole matrix is never stored, and on most of the cores we measured, none of it leaves the registers.
- Two small tables supply each block's first two AES rounds, cutting the remaining work to eight rounds per block.
- Winograd's inner product, used on AMD processors, moves work from the multipliers to adders that would otherwise sit idle.
- The serial SHAKE computations overlap with one another and with the matrix product.

A FrodoKEM-976-AES encapsulation, starting from the encoded public key, completes in 108 µs on a Zen 5 server core. The fastest build of wolfSSL 5.9.4 takes [roughly twice as long](bench/RESULTS.md#comparison-with-other-libraries) on this processor, and that of liboqs 0.15 [445 µs](bench/RESULTS.md#repeated-calls). For scale, a P-384 key generation plus ECDH at the same clock comes to [125 µs](bench/RESULTS.md#a-976-aes-decapsulation-on-zen-5-µs) with AWS-LC and to 24 µs with the C implementation of note 000002 ([unbatched](../000002-fast-p521-p384/bench/results/zen-5/README.md#p-384-back-to-back)), while an ML-KEM-768 encapsulation from note 000003 runs in [2.2 µs](../000003-fast-mlkem-mldsa/README.md#implementation-and-performance) on Zen 5.

The implementation is a Rust crate, `fastfrodo`, built around 40 assembly routines. It supports all twelve parameter sets of version 03 of the [Internet-Draft](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/) by Longa, Bos, Ehlen, and Stebila (the draft), with outputs that match the [known answers](code/tests/vectors/README.md) of other implementations. The machine code of the routines is proved correct in Lean, on a model of both processors. The Rust around them has two correctness proofs, one in Lean on its Aeneas translation and one in Verus, both assuming contracts for the routines, which Lean proves of the assembly.

## Structure of an operation

Encapsulation computes B′ = S′·A + E′. Here A is an n × n matrix with 16-bit entries, for n = 640, 976 or 1344, S′ is a secret 8 × n matrix with small entries, and E′ is noise. Decapsulation repeats this product in its re-encryption check, while key generation computes A·S + E. A is expanded from a 16-byte seed, seedA, carried in the public key, with AES-128 in half of the parameter sets (the AES sets) and SHAKE128 in the remaining half (the SHAKE sets). An operation in the AES sets with n = 976 comprises 119,072 AES blocks, 7.6 million multiply-adds, and 47 KB of SHAKE256 input and output used to sample S′ and E′ and to hash the ciphertext.

The running example throughout is a FrodoKEM-976-AES decapsulation on Zen 5, to which all four techniques apply.

## Fused expansion and multiplication

When j is a multiple of eight, the entries A[i][j..j+7] are the AES encryption of i ‖ j ‖ 0 under the seed. To form S′·A, this block is multiplied by the eight entries of column i of S′, and the products accumulate in an 8 × 8 piece of the result that all blocks with the same j have in common. A 128-bit register on Arm contains one block or one row of accumulators, which means the working state fits in the register file:

```
for each strip of eight columns, from column j:
    sums[0..7] ← 0
    for each row i of A:
        u ← AES(seedA, i ‖ j ‖ 0)
        for k in 0..7:
            sums[k] += S′[k][i] · u
```

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/block-dark.png"><img src="figures/block.png" width="560" alt="The product S′·A. One AES block gives eight entries in row i of a strip of A; column i of S′ multiplies it, and the products accumulate into eight registers."></picture>

FrodoKEM's design suits this loop. Its blocks are independent, letting the AES rounds of one block overlap with the multiplications of earlier ones, and its modulus divides 2¹⁶, which makes reductions unnecessary. The code of the third-round NIST submission already handles A in strips, via a buffer and a transposition. Bos, Ofner, Renes, Schneider and van Vredendaal, in [The Matrix Reloaded](https://eprint.iacr.org/2021/711), show that a row-wise product avoids the transposition, and sketch the loop above for AES. In 2021 the FrodoKEM team [adopted their product](https://frodokem.org/files/FrodoKEM-specification-20210604.pdf). [PQC-AMX](https://eprint.iacr.org/2024/195), by Gazzoni Filho, Brandão, Adj, Alblooshi, Canales-Martínez, Chávez-Saab and López, builds the AES inputs in registers and encrypts them in the same pass. x86-64 cores that have VAES and AVX-512 VNNI fit four blocks in a 512-bit register (on Ice Lake the code uses 256 bits). Cores without one of the two, Zen 3 and Cascade Lake among others, use a four-row buffer. The layouts for both products are in [Chapter 1](writeup/1-ideas.md#the-fused-loop-for-as-and-sa).

Counting the instructions that go to each execution port gives a lower bound on the loop's cost, the port bound. Ten AES instructions produce one register of A, and eight multiply-adds consume it (`MLA` on Arm, a byte dot product on Neoverse N1, `VPDPWSSD` on x86-64). Both kinds of instruction [share two of the four vector ports](bench/kernels/RESULTS.md#512-bit-instructions-mixed-cycles-for-one-of-each) on Zen 5, which puts the cost of a register at nine cycles or more. Recent Intel server cores run AES on just one of their two 512-bit ports. For these cores a register costs no less than ten cycles, within which the multiplications fit on the other port.

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/floor-dark.png"><img src="figures/floor.png" width="560" alt="Port usage for one 512-bit register of A on Zen 5 (nine cycles) and on Intel (ten cycles fused, fourteen unfused)."></picture>

The port bound of the whole product on Zen 5 is 268,000 cycles, or 60 µs at 4.5 GHz. Hashing needs 54 µs and everything else 5 µs; run one after another, the steps add up to [119 µs](bench/RESULTS.md#a-976-aes-decapsulation-on-zen-5-µs). The product loops that the code selects run [within about 12% of their port bounds](writeup/4-speed.md#port-bounds) on every core for which we computed one, so larger gains have to come from taking instructions off the busy ports.

## Sharing the first two AES rounds

All but four bytes of each AES input are constant. The four variable bytes, two for i and two for j, make up the state's first column. ShiftRows in round 1 sends them to four distinct columns, after which two columns depend on i alone and two on j alone. The S-boxes in round 2 each see a single index, and round 2 is otherwise affine. Hence the state R(i, j) after two rounds is a function of i plus a function of j, from which follows the [identity](lean/Proof/Frodo/Aes.lean)

```
R(i, j) = R(i, 0) ⊕ R(0, j) ⊕ R(0, 0).
```

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/two-rounds-dark.png"><img src="figures/two-rounds.png" width="560" alt="The AES state through two rounds, coloured by dependence on i and j. After round 2 each byte is F(i) xor G(j); the S-boxes of round 3 mix them."></picture>

We store tables of F(i) = R(i, 0) for the 976 rows and of G(j) = R(0, j) ⊕ R(0, 0) for the 122 strips, and obtain each block by running rounds 3 through 10 on F(i) ⊕ G(j). This way the first two rounds run 1,098 times rather than 119,072. The tables occupy 18 KB, are indexed by loop counters, and depend on nothing but the public seed. Round 3 cannot be shared like this, as its S-boxes see both indices. The bound drops from 60 to 53 µs on Zen 5, and the loop runs in 56 µs there. Intel and Arm see the bound fall by [10 to 15%](writeup/1-ideas.md#port-bounds-with-shared-rounds-and-winograds-inner-product).

The technique is counter-mode caching over two indices. [Bernstein and Schwabe](https://eprint.iacr.org/2008/381) describe the method, crediting Hongjun Wu, and Park and Lee extend it to AES-NI in [FACE](https://doi.org/10.13154/tches.v2018.i3.469-499). [Bos, Friedberger, Martinoli, Oswald and Stam](https://eprint.iacr.org/2018/1116) suggest reusing parts of the first two rounds in Frodo. The identity above shares whole rounds, the granularity at which the AES instructions operate.

## Winograd's inner product

Zen 4 and Zen 5 have two vector ports on which additions execute, but not AES or multiplications. [Winograd's inner product](https://doi.org/10.1109/TC.1968.227420) makes use of them. Let u, v be entries of A in rows i and i + 1, and let a = S′[k][i] and b = S′[k][i+1]. Then

```
u·a + v·b = (u + b)·(v + a) − u·v − a·b.
```

The u·v terms contribute a sum that does not depend on k, and all eight accumulators share it. The a·b terms are independent of A, and their sum is precomputed. The identity is valid in any commutative ring, modulo 2¹⁶ included. As a result, two registers of A need nine multiplications, down from sixteen, plus sixteen additions on the otherwise idle ports. The adaptation to the pairwise sums of `VPDPWSSD` appears in [chapter 2](writeup/2-x86-64.md#winograds-inner-product-on-amd).

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/ports-dark.png"><img src="figures/ports.png" width="560" alt="Port usage for two registers of A. Zen 5: 17 cycles measured without Winograd, 14 with. Granite Rapids: 19 without, 26 with."></picture>

The product falls from 56 to 47 µs on Zen 5. Across both AMD cores and both products, the improvement is [17 to 25%](bench/RESULTS.md#variants-of-the-product-as-as-sa-sa--of-the-cycles). On Intel the additions contend for the same two ports, which slows the loop by 29 to 40%. The Arm cores lack an idle vector port. Consequently, we use the method on Zen 4 and Zen 5 alone.

## Overlapping the hashing

With the product at 47 µs, the hashing is the longer part. Three serial chains make it up, each about 116 Keccak permutations long and lasting 18 µs: one produces the output for S′, one continues that stream to produce the output for E′, and one computes the ciphertext hash. A single chain cannot be parallelized, yet it can run alongside other work. The product needs S′ before it can start but E′ only once it finishes. A decapsulation has the ciphertext at the outset, so all but the final permutation of the ciphertext hash can be computed early.

The overlap comes from two sources. First, two Keccak states can share the vector registers, and AVX-512 makes the second state nearly free (on Zen 5, [698 cycles](bench/kernels/RESULTS.md#serial-keccak-cycles-a-block-sponge2-with-input-and-output-or-a-call) per block for two streams versus 692 for a single one). Running the ciphertext hash alongside the generation of S′ brings the decapsulation from 106 to 87 µs. Second, the fused loop hardly uses the general-purpose registers or integer ports. A scalar Keccak is interleaved with the loop in the style of Becker and Kannwischer's [hybrid scalar/vector Keccak](https://eprint.iacr.org/2022/1243), advancing by one fifth of a round per step. [Note 000003](../000003-fast-mlkem-mldsa/writeup/keccak.md#interleaving-with-arithmetic) does the same with the polynomial arithmetic of ML-KEM and ML-DSA on Arm. Computing E′ with this interleaved Keccak adds less than 0.5 µs to the product on Zen 5, and a decapsulation with the key already loaded completes in 70 µs.

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/account-dark.png"><img src="figures/account.png" width="560" alt="Timelines of a 976-AES decapsulation on Zen 5: 119 µs in series, 115 with shared rounds, 106 with Winograd, 87 with the hash beside S′, 70 with E′ inside the product; encapsulation 90."></picture>

An encapsulation has to hash the product after computing it, so it produces E′ alongside that hash. It completes in 90 µs, and loading the public key costs a further 18 µs. On Arm, the product of a decapsulation is long enough to contain both E′ and the hash.

Interleaving [cuts the time of a decapsulation](bench/RESULTS.md#976-aes-decapsulation--less-time-than-ours-optionsso-without-the-interleaved-keccak) by 19% on Zen 5 and by 5 to 14% on nine of the other ten processors. It is switched off on Granite Rapids, where this instruction mix [reduces the clock frequency](writeup/2-x86-64.md#variant-selection-and-clock-frequency). The gain needs idle integer ports. We tried [scalar code in the core's second hardware thread](writeup/2-x86-64.md#interleaved-keccak) on four processors, and there it vanishes: Zen 3 breaks even and the Intel cores lose up to 12% (Ice Lake).

Combined, the shared rounds, Winograd's product and the overlapped hashing bring the example down from 119 µs, with the ten-round product running at its port bound, to 70 µs, a 1.7-fold reduction. The wide instructions and the fused loop are already part of the starting point; with AES-NI, AVX2 and a buffer, the product with shared rounds needs 172 µs, versus 56.

## The SHAKE parameter sets

If SHAKE128 generates A, every row is a separate stream of twelve permutations, and 512-bit registers handle eight rows in parallel. Rounds cannot be shared. Of the 332 µs a decapsulation needs on Zen 5, 263 go to generating A. Starting from the encoded key, a SHAKE encapsulation at n = 976 lasts [roughly three to five times as long](bench/RESULTS.md#shake-time--aes-time-at-n--976) as an AES one on ten of the processors in our measurements. On Cascade Lake, the sole x86-64 processor in those measurements without VAES, it lasts about twice as long.

What can be saved is the loading and storing of states around each permutation. We keep the states of several rows in place until those rows are complete, meaning that only the output is rearranged. A permutation done this way needs [8 to 27% fewer cycles](writeup/1-ideas.md#generating-a-with-shake128) on Zen 3 and the three Arm processors than one in [s2n-bignum](https://github.com/awslabs/s2n-bignum)'s fastest four-way routine, and a different schedule accounts for part of the difference. A server reusing a key could in addition [retain A](writeup/4-speed.md#open-ideas) at 1.9 MB per key, something the crate does not do.

## Performance

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/speed-dark.png"><img src="figures/speed.png" width="560" alt="Encapsulation time at n = 976 from the encoded public key, for this implementation and liboqs 0.15 on eleven processors."></picture>

The main run of benchmarks covers eleven server processors from Intel, AMD and Arm. The Arm cores are Neoverse V2, V1 and N1, which the figures and tables name by their processors, Graviton 4, 3 and 2. The baseline is the [fastest of four builds](bench/README.md#machines-and-builds) of [liboqs](https://github.com/open-quantum-safe/liboqs) 0.15. Under the name FrodoKEM it runs the draft's ephemeral sets, eFrodoKEM, which lack a salt and hash slightly less; our times are for the salted sets. A [second run](writeup/4-speed.md#comparison-with-wolfssl-and-the-frodokem-teams-code), on eight of the processors, brings in liboqs 0.16, [PQCrypto-LWEKE](https://github.com/microsoft/PQCrypto-LWEKE) (the FrodoKEM team's current code) and [wolfSSL](https://www.wolfssl.com/wolfssl-adds-frodokem-post-quantum-key-encapsulation/) 5.9.4. wolfSSL is tuned for the same wide instructions and is the fastest of the three in the AES sets. The table divides the time of each library's fastest build by ours. It gives [ranges](bench/RESULTS.md#summaries) over the three operations and three sizes, for repeated calls from encoded keys.

| | Processors | AES sets | SHAKE sets |
|---|---|---|---|
| liboqs 0.15 | eleven | 1.5–4.6 | 1.1–3.1 |
| PQCrypto-LWEKE | eight | 1.6–4.7 | 1.4–3.1 |
| wolfSSL 5.9.4 | six x86-64 | 1.2–2.3 | 1.1–1.5 |
| wolfSSL 5.9.4 | two Arm | 2.0–3.0 | 2.0–2.4 |

Some of the gap is due to published work. liboqs 0.15 and 0.16 take their AES-set matrix product from the third-round submission, and the authors of The Matrix Reloaded report that their product removes as much as 22% of a decapsulation's time. The two Arm machines could not run wolfSSL's SVE routines.

An [isolated call](writeup/4-speed.md#single-calls) after 10 ms of scalar code can take longer. In the main run at n = 976, the median slowdown is at most 6% on seven processors, roughly 30% for the SHAKE sets on Granite and Sapphire Rapids, and for the AES sets 29% on Ice Lake and 68% on Zen 3 (51% and 104% in the second run). With the other library timed after the same pause, the lowest ratios of medians are 1.4 for AES and 1.02 for SHAKE against liboqs 0.15, and 1.07 and 1.14 against wolfSSL at n = 976. On some Intel processors a call also lowers the clock for the code after it. [Chapter 4](writeup/4-speed.md) has the full results.

## Verification

Each of the 40 assembly routines has four Lean theorems about its machine code, under [conditions on sizes, buffers and inputs](SOUNDNESS.md#assembly-routines).

- The routine terminates with the specified result and leaves memory outside its outputs, scratch space and stack frame unchanged.
- It stores to those regions alone, its loads are in bounds, and its addresses and jumps do not depend on the data.
- It meets the [contract](SOUNDNESS.md#contracts) that Verus assumes for it, which a script prints from Verus into Lean.
- The stack pointer stays at the low end of the frame while the frame is in use.

For the Zen 5 product, the [first theorem](lean/Spec/X86Statements.lean) states that every output word equals the sum of S′[k][i]·A[i][j] modulo 2¹⁶, where A is generated by ten-round AES as specified in FIPS 197 under the given round keys, and that a second buffer holds the requested number of SHAKE blocks ([at most 46, 116 or 159](writeup/2-x86-64.md#interleaved-keccak) at n = 640, 976 and 1344), squeezed from a given state. The tables, Winograd's identity and the interleaving appear nowhere in the statement.

Lean's kernel checks the proofs from the standard axioms alone. The theorems are stated over AES and SHAKE from [note 000014](../000014-standards/README.md) and over the processor model of [note 000015](../000015-processor-model/README.md), which that note proves against two public models in the language Sail. The proofs compute in a smaller working model; a [further proof](lean/README.md#the-bridge) transfers their results to note 000015's model.

Assuming the contracts, Lean proves that the Rust source for x86-64 and aarch64, [as Aeneas translates it](lean-rust/README.md), computes the draft's algorithms as we transcribed them, and that key generation and encapsulation each take their randomness from one draw of the random source. Verus proves the same of the source. Kani checks, for bounded lengths, the wrappers that pass Rust slices to the routines.

We trust chiefly the processor model, the transcription of the draft (tested on known answers), the script that prints it and the contracts in Lean, the translator of the Rust, the Rust toolchain, and the support code for randomness, feature detection and wiping. Instruction timing is assumed. [SOUNDNESS.md](SOUNDNESS.md) gives each claim, the full [trusted base](SOUNDNESS.md#trusted-base), and the tests that the statements are neither vacuous nor too weak.

## Constant time

That branches and addresses do not depend on secrets is proved for the assembly and tested for the compiled Rust, apart from three [declassified values](writeup/5-constant-time.md#declassified-values). Constant time also depends on instruction timing, which vendors [guarantee only in part](writeup/5-constant-time.md#vendor-guarantees). Intel's list of data-independent instructions omits `VPDPWSSD` and [a few others that the code uses](writeup/5-constant-time.md#other-unlisted-instructions), and from Ice Lake on it holds only in a mode that the operating system sets. A [variant](bench/alt/) without `VPDPWSSD`, tested but not proved, needs 6 to 32% more cycles at 976-AES. Arm's list holds under DIT, which the code sets on cores reported to have it; Neoverse N1 lacks it. We know of no such list from AMD.

[Statistical timing tests](writeup/5-constant-time.md#statistical-timing-tests) on twelve processors detect no input dependence in complete operations, down to their detection limits. In single routines and short functions they find differences of up to 0.2% between special and random inputs on Zen 5 and Granite Rapids. Five effects on the processors we measured, plus one not tested here, escape any rule about branches and addresses.

| Processor | Effect | Treatment |
|---|---|---|
| Ice Lake | vector multiplications, `VPDPWSSD` included, take [operand-dependent time](writeup/5-constant-time.md#multiplications-and-mxcsr) | the code sets the control register MXCSR to the value in [Intel's guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html), and our tests then detect none |
| Zen 3, Zen 4 | a load can [transiently return another word](writeup/5-constant-time.md#loads-on-zen-3-and-zen-4) | the routines keep words loaded into general-purpose registers out of addresses and jumps, by the rule of [note 000002](../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4), which rests on measurement; the compiled Rust does so [in its long loops alone](writeup/5-constant-time.md#the-rule-in-the-compiled-rust) |
| Ice Lake | the [time of a reload](writeup/5-constant-time.md#reloads-on-ice-lake) can depend on the stored words | not avoided; not seen in a decapsulation at limits of 8 to 19 cycles |
| Granite and Emerald Rapids | signs of a [data-dependent prefetcher](writeup/5-constant-time.md#data-dependent-prefetchers) | applications should disable speculative store bypass, best for the whole process |
| not tested here | a load can [pass an earlier store](writeup/5-constant-time.md#store-bypass) and return an older, secret word | not covered; the same control is left to the application |
| ten of twelve tested | the C library's [allocator](writeup/5-constant-time.md#the-allocator) transiently follows words at the ends of a live block | the blocks that hold keys, shared secrets and work buffers keep their ends unused, and our tests then detect no dependence |

## Using the code

The crate [`fastfrodo`](code/) runs under little-endian 64-bit Linux on x86-64-v3 with AES-NI or on Neoverse N1 and later. It has to be [compiled for that level](code/.cargo/config.toml), has no portable fallback, and chooses routines for newer processors at run time. [mod.rs](code/src/frodo/mod.rs) opens with an example and rules for callers. Four rules matter most.

- Stored private keys must be authenticated. Loading does not check that the secret matrix belongs to the public key, and an attacker able to alter a stored key can [recover the matrix](writeup/5-constant-time.md#declassified-values).
- A public key is checked for its length alone, and under a degenerate key anyone can compute the shared secret. The secret names no party, so keys should be derived from it with a KDF that also takes the identities, the public key and the transcript.
- Random bytes come from `getrandom`. A source [installed](code/src/rng.rs) in its place must fill every byte with fresh output of a secure generator seeded by the operating system, also across threads and forks. The crate does not detect a repeated draw, which repeats the key or, under one public key, the shared secret.
- The draft forbids the six [eFrodoKEM sets](code/src/frodo/ephemeral.rs) where one public key may see 256 ciphertexts or more. Key bytes can be loaded again and do not name their set, so the caller has to keep that count and must not load a long-lived key under these sets.

## Of independent interest

Several parts could be adapted beyond FrodoKEM, though the scripts name this crate's modules.

- A [bridge](lean/README.md#the-bridge) carries a theorem on machine code from a model that is convenient for proofs to the model in which the claim is stated. It requires one lemma per instruction and a check on the routine's bytes that the kernel evaluates, so the first model need not be trusted.
- [A trusted script](lean/tools/verus_to_lean.py) translates the specification and the contracts that Verus assumes for the routines into Lean, for the subset of Verus used here. Hence Lean proves the text that Verus assumes, and both provers target the same specification.
- The four theorems of each routine hold for five [Keccak-f[1600] routines](code/src/keccak/), which cover one state on both architectures and two states with AVX2. A [checker](lean/Proof/Frodo/KeccakTerm.lean) with a proof of soundness confirms that each round agrees with the specification's round up to rotations deferred as Becker and Kannwischer do. It handles the aarch64 rounds and those of `sponge2`, the x86-64 routine that computes two SHAKE streams in parallel.
- [A lint](tools/reload/README.md) checks that x86-64 machine code keeps loaded words out of addresses and jumps (note 000002's rule, extended here), and timing loops measure the transient loads on Zen 3 and 4 that the rule avoids.
- [A timed search](tools/schedule/README.md) that applies the method of note 000002 finds instruction orders, and a script rebuilds the proofs for the orders found.

## Contents

- [Chapter 1](writeup/1-ideas.md): the techniques on each kind of core
- [Chapter 2](writeup/2-x86-64.md): the x86-64 routines and their selection
- [Chapter 3](writeup/3-aarch64.md): the Arm routines
- [Chapter 4](writeup/4-speed.md): measurements, remaining headroom and open ideas
- [Chapter 5](writeup/5-constant-time.md): constant time
- [Terms](writeup/names.md): shared terms, and the names of routines, variants and builds
- [SOUNDNESS.md](SOUNDNESS.md): the claims, the trusted base and the checks
- [code/](code/): the crate, with the generators of the assembly
- [lean/](lean/): the proofs of the assembly
- [lean-rust/](lean-rust/): the Rust code translated into Lean, with its proofs
- [REQUIREMENTS.md](REQUIREMENTS.md): required tools and their versions
- [fuzz/](fuzz/): comparison with liboqs on edited keys and ciphertexts, sanitizers and Miri
- [results/](results/): recorded runs
- [tools/](tools/): programs for Verus, Kani, branches and addresses, instruction timing, mutation and the schedule search
- [bench/](bench/) and [figures/](figures/): benchmarks, leak tests, raw data and the plotting program

```sh
unset RUST_BACKTRACE   # if set, one x86-64 test single-steps a backtrace and stalls
(cd code && cargo test --locked --release)   # tests, on x86-64 or aarch64
./check.sh quick     # tests, known answers, generated assembly and tables
./check.sh one       # result and addresses of one routine, proved from source
./check.sh full      # Lean, Verus, Kani, QEMU, fuzzing, branches and addresses
./check.sh mutants   # small changes of the code, the specifications and the translation
./check.sh timing    # timing tests on this processor
```

The script uses the repository's [shared checks](../../tools/); most of its stages require an x86-64 Linux host. [REQUIREMENTS.md](REQUIREMENTS.md) lists the tools and their versions; [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) says what each stage shows.
