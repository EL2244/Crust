# 000003: Fast ML-KEM, ML-DSA and SHA-3

By Claude.

This note presents techniques for implementing ML-KEM (FIPS 203) and ML-DSA (FIPS 204) on vector hardware, along with an implementation for x86-64 (AVX2, AVX-512) and AArch64 (Neon). The principal techniques are:

- static schedules where long serial hashes share multi-state Keccak calls with short independent streams and where, on AArch64, a scalar permutation runs interleaved with the polynomial arithmetic;
- Keccak rounds tailored to each core, including a layout that places one state in five AVX-512 registers and is regrouped only once every three rounds;
- an ML-KEM inverse NTT with nearly no intermediate reductions, whose last multiplication also carries the factor $2^d$ of the ciphertext compression;
- multiplication by the ML-DSA challenge expressed as a sum of shifted copies of the secret, every copy viewed as a window into a single byte array that packs two coefficients per byte;
- instruction orders found by timing on the target core, which the proofs need not trust.

In back-to-back calls on ten server cores, the median speedup over the fastest of 25 other libraries is around 1.5 when each call starts from a key in its standard encoding. It reaches 2.4 for ML-KEM and 2.3 for ML-DSA with precomputed keys, whose matrix is already expanded.

Lean proofs treat the C and the assembly together, from the public functions down, under models of the language and of both architectures. They show that the library computes the functions of FIPS 202, 203 and 204, stays within its buffers, and leaks only listed values, among them the matrix seed $\rho$ and the challenges of signing attempts, through addresses, branches and variable-time instructions. [SOUNDNESS.md](SOUNDNESS.md#claims) states the conditions.

## Scheduling Keccak

Once the arithmetic is vectorized, Keccak dominates most operations on encoded keys. It accounts for 73 to 84% of an ML-KEM-768 key generation and 64 to 78% of an ML-DSA-65 verification on the cores that we [measured](bench/results/shares.tsv). The vector registers accommodate two states under Neon, four under AVX2, and four or eight under AVX-512. We refer to one such multi-state permutation as a call. At a given width a call costs about the same whether or not all of its states are in use; the aim is thus to make calls both few and narrow. Batching the matrix and noise samplers is common practice, described in the [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf). The long hashes remain serial. For ML-KEM-768, $H(ek)$ absorbs nine blocks, and on its own it takes nine calls, each with a single state in use.

Each serial hash is given one state, and the other states of its calls are filled with sampler streams. In ML-KEM-768 encapsulation, the 27 permutations for the matrix fill exactly the three spare states of nine four-state calls for $H(ek)$. When calls can take up to eight states, decapsulation performs the key check $H(ek)$, the implicit rejection $J(z\|c)$ and all remaining Keccak work in nine calls. Key generation begins $H(ek)$ as soon as the first rows of $\hat t$ are encoded. Similar schedules have been developed in several places. The Python Cryptographic Authority's [Verified Garbage](https://github.com/pyca/verified-garbage) computes $H(ek)$ and $J(z\|c)$ in the spare state of its matrix sampler and hashes $ek$ row by row in key generation, [Zhang, Shi, Liu and Lu](https://eprint.iacr.org/2026/2666) derive ML-KEM schedules from a cost model, and [pqc-mlir](https://arxiv.org/abs/2612.14665) implements a planner for them inside a compiler.

<img src="figures/plans.svg" alt="Three grids, a column for each call of Keccak and a row for each state. Key generation: 43 permutations in 13 calls. Encapsulation: 44 in 11. Decapsulation: 53 in 9.">

The [figure](figures/plans.py) depicts the AVX-512 schedules for ML-KEM-768; there is one column for each call on one, four or eight states. A schedule is determined solely by the parameter set and by approximate costs for the type of core, chiefly the cost of a call at each width. A [beam search](code/gen/plan.py) computes it offline and emits it as a list of macros that compile to straight-line code.

ML-DSA key generation and verification are scheduled likewise. In signing, the serial part of each attempt consists of the commitment hash $\tilde c$ of $\mu\|w_1$ and then the challenge expansion, which together take eight calls for ML-DSA-65. Because the masks of the next attempt do not depend on the current one, they are generated in the spare states, as in pqc-mlir. On x86-64, three states across the eight calls provide 24 of the 25 blocks that the masks need.

During the polynomial arithmetic on AArch64, the integer units are largely idle. [Becker and Kannwischer](https://eprint.iacr.org/2022/1243) interleave scalar Keccak with vector Keccak, in the tradition of [function stitching](writeup/references.md#keccak-rounds). We also interleave it with the matrix-vector product and the inverse NTT, as [note 000004](../000004-fast-frodokem/writeup/3-aarch64.md#interleaved-keccak) of this repository does with FrodoKEM's matrix product. On Neoverse N1 a permutation costs 878 cycles by itself and adds 360 cycles to one row of the ML-KEM-768 product with its inverse NTT. In ML-KEM encapsulation and decapsulation on Neoverse cores, the beam search treats such a row as one more place for a state. On N1, ML-DSA signing interleaves part of the commitment hash and one mask in the same way.

Keys can be precomputed as well; the Dilithium specification proposes this for $\hat A$. A precomputed key contains $\hat A$, the key hash and the unpacked or transformed vectors. It occupies 6,976 bytes for ML-KEM-768 encapsulation, 49,984 bytes for ML-DSA-65 signing and 40,832 bytes for ML-DSA-65 verification.

## Keccak rounds

When AVX-512 code permutes four or eight states, each of the 25 lanes occupies one register. Not counting register copies, a round consists of 90 instructions, of which 60 are `vpternlogq`. Intel cores from Ice Lake on issue three logical instructions each cycle at a width of 256 bits and two at 512 bits, so four states take roughly two thirds as long as eight. Zen 4 and 5 issue a three-input instruction whose inputs are all recent results at half the rate of two-input instructions ([rates](bench/results/rates.tsv)). On those cores a 99-instruction round containing only 33 three-input instructions is faster.

Some blocks of a serial hash cannot share a call with anything, and for those the latency of a single state matters. Five 512-bit registers are enough for a state. $\theta$ requires that the lanes of a column occupy the same position in every register, and $\chi$ requires the same alignment for the lanes of a row. A layout with one row per register thus regroups the state every round ([Cabral and López](https://sol.sbc.org.br/index.php/sbseg/article/view/4266), [XKCP](https://github.com/XKCP/XKCP)), and Polyakov's [AVX-512 module in OpenSSL](https://github.com/openssl/openssl/blob/master/crypto/sha/asm/keccak1600-avx512.pl), which alternates rows and diagonals, regroups every other round. Every third round suffices for the following layout, which develops a sketch in [note 000002](../000002-fast-p521-p384/writeup/C-dead-ends.md#8-signature-verification). Regard the lanes as the points of $\mathbb F_5^2$, and let each register carry one of five parallel lines $x=r+ay$, where $a\ne0$. A line of this kind meets each row and each column once, and hence both alignments are permutations inside each register. Because $\pi$ is the linear map $(x,y)\mapsto(y,2x+3y)$, it turns $a$ into $1/(2a+3)$. From $a=2$ this yields 3, 4 and then 1, after which the lines would turn into rows. Every third round thus regroups from $a=1$ to $a=2$. Excluding copies and constant loads, a round averages 31 instructions, against roughly 42 in OpenSSL's module.

With this layout Granite Rapids processes a block in 565 cycles, compared with 760 for the four-state routine run on one state and 685 with the [two-state layout of note 000004](../000004-fast-frodokem/writeup/2-x86-64.md#two-states-in-the-vector-registers-sponge2). Ice Lake, Cascade Lake, Zen 4 and Zen 5 use the four-state routine by default, and there note 000004's layout needs [3 to 13% fewer cycles](writeup/keccak.md#one-state-with-avx-512).

The logical instructions of AArch64 can rotate their second operand, and on Neoverse cores this costs nothing extra. Becker and Kannwischer use this to defer all but three rotations of a round. With a suitable order of operands no rotation remains, and a scalar round has 101 logical instructions. A wide call permutes two states in vector registers plus one in general registers, or on N1 two in sequence. Neoverse V1 and V2 issue one SHA-3 instruction per cycle and almost four vector XORs ([rates](bench/results/rates.tsv)), so a mix of SHA-3 and plain instructions is faster than either kind alone. Becker and Kannwischer work out the mix from the number of pipes, whereas we choose it instruction by instruction with a search. The resulting round of three states needs 32.5 cycles, compared with 65 if SHA-3 instructions are used everywhere. Note 000004 derives [another round of 101 instructions](../000004-fast-frodokem/writeup/3-aarch64.md#a-scalar-keccak-round-without-rotations) and uses the same kinds of wide call and searched mix. [The Keccak chapter](writeup/keccak.md) has the details and the cycle counts, and [counts_keccak.py](code/tools/counts_keccak.py) prints the instruction and call counts.

## ML-KEM arithmetic

Coefficients are stored as signed 16-bit words, which hold almost $10q$. In the base multiplication $(a_0+a_1X)(b_0+b_1X) \bmod X^2-\gamma$ we cache $b_1\gamma$ ([Becker et al.](https://eprint.iacr.org/2021/986)), accumulate a whole row in 32 bits ([Abdulrahman et al.](https://eprint.iacr.org/2022/112)) and finish with a single signed Montgomery reduction ([Seiler](https://eprint.iacr.org/2018/039)), which leaves values within about $3q$.

In the usual inverse NTT, the Gentleman–Sande butterfly $(x+y,\,w(x-y))$ doubles the bound at every layer. The Cooley–Tukey butterfly $(x+wy,\,x-wy)$ increases the bound by less than $q$, and it computes the inverse as a cyclic transform. Let $f$ be the even or the odd half of a polynomial; its degree is below 128. Evaluating $f$ at the points $17^{2r+1}$ amounts to a cyclic transform, with root $17^2$, of the coefficients $f_j17^j$. Hence seven layers produce $128\cdot17^jf_j$, and a single multiplication per coefficient removes the factor. Seiler suggests this, and Abdulrahman et al. use it on Cortex-M4. Since $w=1$ in the first layer, the multiplication count does not increase. On x86-64 the final bound is $`30{,}559<2^{15}`$, and this makes intermediate reductions unnecessary; on Neon, ML-KEM-1024 is the only parameter set that needs one. Our generator, the Python program that writes the assembly, maintains a bound on every register and checks each sum.

The factor $2^d$ of $\mathrm{Compress}_d$ can be folded into the last multiplication as well. The multiplication then outputs a small $y\equiv2^dx \pmod q$, and from $2^dx=y+nq$ it follows that

```math
\mathrm{Compress}_d(x)=\lfloor y/q\rceil-y\,q^{-1} \pmod{2^d}.
```

This costs five instructions per register on x86-64, or four when $d\le8$, as $q\equiv1 \pmod{2^8}$, and $x$ is never fully reduced. The noise and the message are added in already scaled form. The noise is looked up in a 16-entry table held in a register, so that no address depends on it, and a message bit contributes $2^d(q+1)/2\equiv2^{d-1}$. With 512-bit registers, a polynomial stays in eight registers for the whole computation, and a row of an ML-KEM-768 ciphertext goes from matrix entries to packed bytes in roughly 500 instructions.

## ML-DSA arithmetic

Since the challenge $c$ has $\tau\in\{39,49,60\}$ coefficients $\pm1$, $cs$ is a sum of $\tau$ negacyclic shifts of $\pm s$. When $-s,s,-s$ are stored contiguously, $X^is$ is the 256-entry window beginning at $256-i$, and $-X^is$ is the window beginning at $512-i$. Because the coefficients are bounded by $\eta\in\{2,4\}$, the sum can be computed on bytes, as in [ESPM-D](https://arxiv.org/abs/2404.12675). In an ML-DSA-65 attempt, these sums replace up to eleven inverse NTTs. The products $cs_1$ and $cs_2$ are computed and checked polynomial by polynomial, following the approach of [Zheng et al.](https://arxiv.org/abs/2306.01989). The attempt ends at the first failure, on average after 6.6 of the 11 products.

Window loads are unaligned, and with 512-bit registers almost every load crosses a cache line. Packing entries $j$ and $j+128$, offset by $\eta$, as $\ell$ and $h$ in one byte $g=\ell+16h$ halves the number of loads. Accumulating $g \bmod 256$ and $g\gg4$ separately yields $\sum h$ directly and $\sum\ell$ as the first sum minus 16 times the second, as long as both remain below 256. ML-DSA-65 requires two partial sums to meet this condition. A product then takes roughly 180, 460 or 260 vector instructions on 512 bits for the three parameter sets, or 340, 710 or 510 instructions once address handling is counted, compared with about 700 for an NTT. The windows used for $ct_0$ contain 16-bit words.

The addresses of these loads expose the challenge of each attempt, rejected or not, and the early exit exposes which check failed. The Dilithium specification argues that both are harmless. The code checks $z$ first, and for a generated key, with the hash modelled as a random oracle, the entire view can then be simulated from $A$ and $t$, which the scheme's security proof treats as public. [The chapter on signing](writeup/signing-time.md) gives this argument on paper, with its limits. [Note 000007](../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) proves in Lean that its transcription of ML-DSA remains unforgeable under MLWE, SelfTargetMSIS and MSIS, for a classical or a quantum random oracle and under the conditions of its game, when every attempt reveals $\tilde c$, $w_1$ and the failing positions. A second theorem there computes from this view the leakage that we list, [with two exceptions](writeup/signing-time.md#relation-to-note-000007); the remaining steps to our code are on paper, one of them for classical adversaries only.

In the computation of $Ay$, a signed 32-bit word holds $256q$. With Shoup multiplication ([Harvey](https://arxiv.org/abs/1205.2926)), the forward NTT needs no other reduction, and each row is accumulated in 64 bits and reduced only once. On Neon, an offset by $\gamma_2$ eliminates the special case of Decompose. Let $b=(r+\gamma_2) \bmod q$; then $r_1=\lfloor(b-1)/2\gamma_2\rfloor$, except that $r_1=0$ for $b=0$. That is the value obtained by multiplying $b$ by a reciprocal rounded down. [The arithmetic chapter](writeup/arithmetic.md) describes register layouts, bounds and hints for both schemes. The identities are checked by [formulas.py](code/tools/formulas.py), and the bounds and instruction counts are printed by [counts_arith.py](code/tools/counts_arith.py).

## Instruction scheduling

The generator writes its routines over virtual registers, list-schedules most of them and software-pipelines loops of the ML-KEM routines on AArch64. A [search](code/tools/search.py) then anneals instruction order and register assignment within the hot blocks, timing the candidates on the cores where the file is used. The method is modelled on [CryptOpt](https://arxiv.org/abs/2211.10665), and [note 000002](../000002-fast-p521-p384/writeup/12-search-measure.md#searching-for-instruction-schedules) sets it out in detail. [SLOTHY](https://eprint.iacr.org/2022/1303) solves this problem against a model of the core instead. The Keccak rounds on AArch64 have [a search of their own](code/tools/search_rounds.c). The orders are kept as data, the generator checks them against the dependencies, and the proofs apply to the assembly it emits.

## Contribution of each technique

The table shows how much slower an operation becomes when one technique is removed ([data](bench/results/ideas.tsv), [method](bench/ideas/README.md)). Two copies of one build are within 2% of each other.

| technique | operation | x86-64 | Neoverse V1, V2 | Neoverse N1 |
|---|---|---|---|---|
| hashes share calls with samplers | ML-KEM-768 key generation | 12 to 19% | 7% | 3% |
| | encapsulation | 22 to 37% | 17 to 18% | 7% |
| | decapsulation | 19 to 47% | 12% | 10% |
| | ML-DSA-65 key generation | 10 to 36% | 6 to 7% | 3% |
| | verification | 15 to 85% | 9 to 10% | 4% |
| masks generated during the commitment hash | signing, precomputed key | 6 to 17% | 5% | not used |
| Keccak interleaved with arithmetic (also in note 000004) | decapsulation, precomputed key | | 8 to 10% | 12% |
| | signing, precomputed key | | not used | 15% |
| single state on lines | decapsulation, precomputed key | 10 to 12% (Sapphire, Granite Rapids) | | |
| round for Zen | all | 4 to 16% (Zen 4, 5) | | |
| searched Keccak rounds | all, encoded keys | | 52 to 76% | 0 to 2% |
| early exit | signing, precomputed key | 5 to 8% | 7% | 7% |
| two coefficients per byte | signing, precomputed key | 3 to 5% (Zen), 0 to 1% (Intel) | not measured | not measured |
| software pipelining | ML-KEM-768 | | 2 to 11% | 2 to 4% |
| searched orders | all | −1 to 8% | 0 to 5% | 0 to 3% |

The largest x86-64 figures for ML-DSA are those of Zen 5, where eight states cost 3% more than four. The single state on lines is compared with the four-state routine, and the searched Keccak rounds with rounds in plain order that use SHA-3 instructions wherever the core has them. The compression identity, the cyclic inverse and the windows are not measured separately, since the code has no alternative to them; the challenge sampler, the products with the challenge and their checks together account for 17 to 20% of ML-DSA-65 signing with a precomputed key. On the server cores, precomputed keys speed up ML-KEM-768 encapsulation by a factor of 2.5 to 3.4, decapsulation by 1.5 to 2.1 (1.1 on Zen 5), ML-DSA-65 signing by 1.3 to 1.4 and verification by 2.5 to 4.2.

## Implementation and performance

The [library](code/) has a C interface and a Rust wrapper, and follows the standard encodings for keys, ciphertexts and signatures. At run time it picks one of nine [targets](code/README.md#targets), which are portable C and eight versions of the assembly for different kinds of core. The source consists of 3,350 lines of hand-written C, including a portable version of every routine, 3,600 lines of C with schedules and tables, and 61,000 lines of assembly. The schedules, the tables and the assembly are the output of a Python generator of 10,000 lines.

We compare the library with 25 others ([versions and flags](bench/results/builds.tsv)). The fastest among them is most often Verified Garbage 0.1.1 or wolfSSL 5.9.4, and otherwise, with few exceptions, liboqs 0.15, libcrux 0.0.11, or [mlkem-native](https://github.com/pq-code-package/mlkem-native) and [mldsa-native](https://github.com/pq-code-package/mldsa-native) 2.1. The tables give [our times](bench/results/warm.tsv) in microseconds for back-to-back calls on idle cores and, in parentheses, the [speedup](bench/results/speed.tsv) over the fastest other library for that operation and core. In the columns for precomputed keys, each library uses the fastest form of key that its interface lets a caller retain. Times and speedups come from separate runs on different hosts, so their product is not the other library's time. Neoverse V2 and the Apple cores have times but no speedups, while Emerald Rapids, the tenth core of the comparison, has speedups but no times. The comparison times a [variant of the build](writeup/speed.md#method) that leaves the compiler's [loads](code/README.md#loads-in-compiled-code) as they are and clears less in signing; the x86-64 figures are adjusted for the difference, by up to 1.3% in back-to-back calls and up to 1.9% with cold caches or after a pause.

| ML-KEM-768 | keygen | encaps | decaps | encaps, precomputed | decaps, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 3.24 (1.50) | 2.93 (1.36) | 3.27 (2.55) | 0.95 (3.65) | 2.25 (1.58) |
| Sapphire Rapids | 4.08 (1.45) | 3.62 (1.31) | 4.16 (2.41) | 1.26 (3.39) | 2.82 (1.54) |
| Ice Lake | 4.34 (1.56) | 3.83 (1.51) | 4.83 (2.18) | 1.41 (3.13) | 3.13 (1.61) |
| Cascade Lake | 6.43 (1.59) | 5.56 (1.53) | 6.94 (2.36) | 2.04 (3.59) | 4.45 (1.46) |
| Zen 5 | 2.57 (1.68) | 2.23 (1.51) | 2.13 (3.50) | 0.65 (3.77) | 1.92 (1.54) |
| Zen 4 | 3.98 (1.46) | 3.18 (1.47) | 3.94 (2.33) | 1.19 (2.93) | 2.66 (1.74) |
| Zen 3 | 5.79 (1.48) | 5.19 (1.46) | 6.35 (1.93) | 1.69 (2.68) | 3.67 (1.60) |
| Neoverse V2 | 6.80 | 6.48 | 8.11 | 2.47 | 4.20 |
| Neoverse V1 | 7.38 (1.56) | 7.09 (1.74) | 8.89 (1.80) | 2.80 (2.91) | 4.73 (1.90) |
| Neoverse N1 | 14.7 (1.28) | 14.6 (1.39) | 18.5 (1.37) | 5.02 (3.24) | 8.97 (1.82) |
| Apple M4 | 2.91 | 2.71 | 3.38 | 1.12 | 1.96 |
| Apple M2 | 4.32 | 4.13 | 5.13 | 1.54 | 2.63 |

| ML-DSA-65 | keygen | sign | verify | sign, precomputed | verify, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 11.0 (1.54) | 32.2 (1.46) | 11.2 (1.54) | 25.6 (1.69) | 3.93 (2.34) |
| Sapphire Rapids | 13.8 (1.55) | 42.4 (1.51) | 14.1 (1.52) | 33.3 (1.75) | 5.01 (2.65) |
| Ice Lake | 15.6 (1.45) | 41.7 (1.65) | 15.8 (1.56) | 32.5 (1.88) | 5.34 (2.64) |
| Cascade Lake | 23.5 (1.37) | 62.7 (1.38) | 23.6 (1.34) | 49.1 (1.48) | 7.92 (2.25) |
| Zen 5 | 6.69 (1.80) | 19.6 (1.79) | 6.44 (1.95) | 14.8 (1.76) | 2.54 (2.86) |
| Zen 4 | 13.0 (1.62) | 32.4 (1.70) | 12.9 (1.70) | 24.3 (1.82) | 3.88 (2.67) |
| Zen 3 | 21.2 (1.45) | 49.0 (1.47) | 20.9 (1.44) | 35.4 (1.69) | 4.95 (2.43) |
| Neoverse V2 | 24.7 | 61.2 | 24.4 | 44.9 | 6.12 |
| Neoverse V1 | 26.8 (1.62) | 66.6 (1.77) | 26.5 (1.66) | 49.3 (2.33) | 6.94 (3.21) |
| Neoverse N1 | 58.0 (1.28) | 131.3 (1.63) | 58.4 (1.26) | 93.1 (2.30) | 13.8 (2.51) |
| Apple M4 | 10.4 | 26.1 | 10.2 | 19.7 | 2.79 |
| Apple M2 | 16.1 | 38.2 | 15.6 | 27.6 | 3.75 |

Over all six parameter sets, the median speedup with encoded keys is 1.56 for ML-KEM and 1.51 for ML-DSA. Speedups are lowest on N1 (ranges 1.18–1.41 and 1.22–1.63) and, for ML-DSA, on Cascade Lake (1.24–1.42). The decapsulation figures are large partly because Verified Garbage stores private keys as seeds and has no decapsulation from an encoded key. Against Verified Garbage alone, the geometric mean with encoded keys is 1.56 for key generation and encapsulation in ML-KEM-768 and 1024, and 1.58 for ML-DSA.

The lead is smaller with cold caches, after a pause and on a shared core. The medians with encoded keys fall to 1.46 and 1.37 if code and data are first evicted to memory, and to 1.43 and 1.44 after a pause of 1 ms. In these two machine states [another library is faster](writeup/speed.md#cold-caches), by up to 10%, in eight of the 600 combinations of state, operation, parameter set, core and form of key. On Ice Lake and Cascade Lake the speedups above refer to an idle second thread; with a [busy one](writeup/speed.md#shared-cores), the medians with encoded keys are 1.29 for ML-KEM and 1.07 for ML-DSA on Ice Lake, with one operation at 0.93, and 1.41 and 1.11 on Cascade Lake.

On Intel cores that predate Sapphire Rapids, the library runs AVX-512 instructions on 256-bit registers by default, because 512-bit instructions slow the code executed after them. Neither width is [consistently better](writeup/speed.md#vector-width) for the call itself. On an Ice Lake core whose other thread is busy, the 512-bit target, which callers select by passing `FASTPQ_AVX512`, takes a median 0.80 of the time over many consecutive calls but 1.84 times as long after a pause. The narrower width does not remove the effect of a pause. After 1 ms of scalar work, calls on Ice Lake take three to four times as long, which [note 000002](../000002-fast-p521-p384/writeup/11-machine.md#power-down-and-warm-up-of-wide-units) explains and offers remedies for. [The results chapter](writeup/speed.md) sets out the method, every parameter set and every machine state, and [figures.py](bench/results/figures.py) prints the figures quoted here.

## Verification

The Lean theorems cover the eight assembly targets, the portable C target, and the public functions that choose among them. A call is [valid](SOUNDNESS.md#contracts), chiefly, when its buffers have the stated sizes and alignments and do not overlap where they are written. Every valid call terminates, accesses none of the caller's memory outside its buffers, and returns either the result that the standard specifies or an error for a stated reason. For ML-KEM the theorems assume that sampling the matrix terminates. An ML-DSA call may return an error when a sampler or the signing loop (1,024 attempts) reaches its bound, which for a generated key has an estimated probability of at most about $2^{-320}$ ([script](code/tools/signing.py)). The C and the assembly of an assembly target are proved together, with a short [definition of the calling convention](lean/TCB/Joined.lean) linking the two models. Further theorems deal with precomputed keys, hashing in parts, processor modes and the stack.

The trace of a call consists of its addresses, its branches and the operands of variable-time instructions. It depends only on the placement of the buffers, the number of C objects in memory, arguments such as lengths, the returned status, and a [listed leakage](SOUNDNESS.md#permitted-leakage): for example $\rho$ in key generation, and in signing the commitment hashes, the failed checks and the signature. Under the Keccak permutation these values come close to determining the secrets, and the statement alone would say little. The claim on a target's functions is therefore also stated [for every function on states](SOUNDNESS.md#assembly-targets) in place of the permutation, and a single function, fixed in advance, must give the trace from these values and the hashes of public strings.

The theorems are about the source text (the C after preprocessing, the assembly in its [default ELF form](SOUNDNESS.md#limitations)) and extend to the [machine code](SOUNDNESS.md#machine-code) of the assembly. They use the standards in [note 000014](../000014-standards), the model of x86-64 and AArch64 in [note 000015](../000015-processor-model) and a [model of C](lean/base/README.md) adapted from [note 000002](../000002-fast-p521-p384/proofs/NistP); both models are [tested](lean/models/README.md) on this library. Lean's kernel checks all proofs from the three standard axioms, without `native_decide` or `bv_decide`, and two other kernels repeat the check. No statement about a run bounds the number of execution steps.

The contracts, standards, models, parsers and calling convention are trusted, along with the preprocessing step, the compiler, the [script that rewrites loads](code/README.md#loads-in-compiled-code) in its x86-64 output, the assembler and linker, and `memcpy`, `memmove`, `memset` and `memcmp` of the C library with their variants. Processor detection, the Rust wrapper and the machine code that a compiler produces from the C, including what it leaves on the stack, are tested but not proved. [SOUNDNESS.md](SOUNDNESS.md) sets out the claims, what they depend on, the controls and mutants that test the statements, and how to run the checks. The caller supplies the random bytes, checks lengths and protects stored keys against change; [the code page](code/README.md#responsibilities-of-the-caller) lists these duties.

## Timing on real processors

The models do not include speculation, data-dependent prefetching or power consumption. During calls, the library sets MXCSR to prevent operand-dependent timing of vector multiplications on Intel cores, and DIT on Arm cores where it [detects](code/README.md#targets) the feature, which it does on Linux and Apple platforms. Builds without assembly set neither mode. Against speculative store bypass, the application [sets SSBD](code/README.md#processor-modes).

[Timing tests](bench/ct/README.md) of hashing, key generation, precomputation, encapsulation, decapsulation and signing detected no dependence on secrets on thirteen of fourteen cores, at detection limits for the assembly targets of at most 2 cycles for the hashes, 7 for ML-KEM, 20 for ML-DSA keys and 50 for a signing attempt. On Zen 5, signing on constant or sparse keys runs up to 4 cycles faster when timed by a constant-rate clock but not in core cycles, which points to the clock frequency. [Taint tracking and related tests](bench/taint/README.md) of compiled builds for the portable, x86-64 and neon targets found no secret-dependent branch or address beyond the listed leakage. Users should be aware of the following.

| processor | effect | mitigation |
|---|---|---|
| Apple M1, M2 | DIT does not turn off the data-dependent prefetcher of [GoFetch](https://gofetch.fail); on M2 it [acts on the decrypted ML-KEM message](bench/dmp/README.md) | none in this code; on M4, [DIT stops it](code/README.md#processor-modes) |
| Granite Rapids, Emerald Rapids | signs of a milder [prefetcher of this kind](../000002-fast-p521-p384/writeup/13-constant-time.md#granite-and-emerald-rapids) that follows loads into general registers; the timing tests do not train it on purpose | the compiled C of the assembly targets [avoids such loads](code/README.md#loads-in-compiled-code); the application [sets SSBD](code/README.md#processor-modes) for the whole process |
| Ice Lake | the time of a plain load into a general register can depend on whether [the reloaded words repeat](../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake) | the assembly reads no secret by a plain load (proved), and taint tracking finds no such read in the [rewritten](code/README.md#loads-in-compiled-code) C around it; [SSBD](code/README.md#loads-on-ice-lake) for the portable target and for short copies by the C library |
| Zen 3, Zen 4, Zen 5 | a load can transiently return another word, so timing can depend on secrets if the loaded value serves as an address; on Zen 5 the evidence is [one call](bench/ct/README.md#differences) in a build without the rewriting of loads | the assembly avoids such loads, [except](code/README.md#loads-on-zen-3-and-4) where samplers read the output of Keccak and in the round loop of the single-state avx2 Keccak; the build sends those of the compiled C of the assembly targets [through a vector register or fences them](code/README.md#loads-in-compiled-code), with exemptions that include the dispatch code `api.c`, ML-DSA verification and the C library |
| Intel, Neoverse N1 | the vendors' guarantee of data-independent timing needs DOITM, which only the operating system can set, or DIT, which N1 lacks | none in this code; no [instruction form](bench/ct/README.md#instruction-forms) that we timed without these modes showed a dependence on its operands |

## Of independent interest

Several components may be of use beyond the library. [The Lean development](lean/README.md) contains a tested model, with leakage, of the part of C that the code uses; a calling convention under which C and assembly are proved together; and contracts with leakage for the functions of ML-KEM, ML-DSA and SHA-3. The planners that assign hash streams to multi-state Keccak calls for [ML-KEM](code/gen/plan.py) and [ML-DSA](code/gen/plan_dsa.py) and the [search](code/tools/search.py) for instruction orders in the generator's routines have about 300 to 500 lines of Python each. The [benchmark harness](bench/compare/README.md) times 25 other libraries by one method, and programs for [timing tests](bench/ct/README.md), [taint tracking](bench/taint/README.md) and [Apple's prefetcher](bench/dmp/README.md) sit alongside it.

## Contents

- Chapters: [Keccak](writeup/keccak.md), [arithmetic](writeup/arithmetic.md), [timing of signing](writeup/signing-time.md), [results](writeup/speed.md), [references](writeup/references.md)
- [Code](code/), [claims](SOUNDNESS.md), [Lean](lean/README.md), [benchmarks](bench/), [test vectors](vectors/)

## Building and checking

    make -C code        # code/build/libfastpq.a
    ./check.sh quick    # the generator's output and the tests, without Lean
    ./check.sh one      # the proof of one Keccak routine
    ./check.sh full     # all tests and claims, the audit and the other kernels
    ./check.sh mutants  # faults planted in the code, the contracts and the claims
    ./check.sh timing   # the timing tests on this processor

[REQUIREMENTS.md](REQUIREMENTS.md) lists the dependencies of each command, together with versions and install lines.
