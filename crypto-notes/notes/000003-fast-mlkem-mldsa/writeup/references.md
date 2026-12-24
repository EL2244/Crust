# References

The works this note builds on, each with what is used from it.

## Standards

- NIST. [FIPS 202](https://doi.org/10.6028/NIST.FIPS.202), [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204). Definitions of the functions implemented here, along with the names given to algorithms and parameters.
- NIST. [FIPS 204: Potential Updates (Errata)](https://csrc.nist.gov/pubs/fips/204/final), list of July 2026. The minimum of 821 attempts for a bounded signing loop, where appendix C has 814.
- Bai, Ducas, Kiltz, Lepoint, Lyubashevsky, Schwabe, Seiler, Stehlé. [CRYSTALS-Dilithium, specification 3.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf), 2021. Storing $\hat A$ with the key (§3.1); the check on $w_0-cs_2$ and the hints derived from it (§5.1); the values signing may leak (§5.5); four sponges in one batch (§5.7); simulating accepted attempts (appendix B).

## Scheduling Keccak

- Zhang, Shi, Liu, Lu. Efficient SIMD SHAKE through cost-aware permutation scheduling. [ePrint 2026/2666](https://eprint.iacr.org/2026/2666). A cost model for deciding which streams share a two-, four- or eight-state call; batching ML-KEM matrix sampling together with $H(ek)$ and $J(z\|c)$.
- Hung, Lee, Su. pqc-mlir: performance-portable compilation of post-quantum cryptography across CPU architectures. [arXiv 2612.14665](https://arxiv.org/abs/2612.14665). A compiler that includes a planner for Keccak calls. During key generation it hashes the public key row by row; it batches key checks and key hashes with sampler streams, computes the next signing attempt's masks jointly with the commitment hash, and samples the ML-DSA matrix optimistically.
- Python Cryptographic Authority. [Verified Garbage](https://github.com/pyca/verified-garbage). Software. $H(ek)$ and $J(z\|c)$ computed in the spare state of the matrix sampler, and $ek$ hashed row by row during key generation.
- Xu, He, Luo, Peng, Zeng. Optimizing Dilithium implementation with AVX2/-512. [ACM TECS 23(6), 2024](https://doi.org/10.1145/3687309). Masks for multiple signing attempts generated within a single eight-state call.
- Lei, He, Peng, Luo, Liu, Huang. Faster implementation of ideal lattice-based cryptography using AVX512. [ACM TECS 22(5), 2023](https://doi.org/10.1145/3609223). Dilithium's samplers run in batches of eight.

## Keccak rounds

- Bertoni, Daemen, Peeters, Van Assche, Van Keer. [Keccak implementation overview 3.2](https://keccak.team/files/Keccak-implementation-3.2.pdf), 2012. Plane-by-plane processing with early parity (§2.4); in-place processing, where lanes move along lines of the $5\times5$ array (§2.5).
- Cabral, López. [Implementation of the SHA-3 family using AVX512 instructions](https://sol.sbc.org.br/index.php/sbseg/article/view/4266). SBSeg 2018. A single state in five registers, regrouped each round; eight states with one register per lane, three-input instructions for $\theta$ and $\chi$, and in-place updates of period two.
- Bertoni, Daemen, Hoffert, Peeters, Van Assche, Van Keer. [eXtended Keccak Code Package (XKCP)](https://github.com/XKCP/XKCP). Software. AVX-512 code for one state, with one plane per register in a single layout that is transposed in each round.
- Polyakov. [keccak1600-avx512.pl](https://github.com/openssl/openssl/blob/master/crypto/sha/asm/keccak1600-avx512.pl), OpenSSL, 2017. One state in five registers, laid out alternately as rows and as diagonals and regrouped once every two rounds.
- Neves, Aumasson. [BLAKE and 256-bit advanced vector extensions](https://www.aumasson.jp/data/papers/NA12.pdf), 2012. Byte shuffles for rotations by multiples of 8 bits.
- Becker, Kannwischer. Hybrid scalar/vector implementations of Keccak and SPHINCS+ on AArch64. INDOCRYPT 2022, [ePrint 2022/1243](https://eprint.iacr.org/2022/1243). Deferred (lazy) rotations, leaving three explicit rotations per round; column parities computed during the preceding iteration (§4.2); scalar states alongside a vector pair (§4.4); SHA-3 and plain instructions mixed in a proportion determined by the pipes executing them.
- Bernstein, Schwabe. [NEON crypto](https://cryptojedi.org/papers/neoncrypto-20120320.pdf). CHES 2012. Interleaving scalar code for one Salsa20 block with Neon code for two.
- Gopal, Feghali, Guilford, Ozturk, Wolrich, Dixon, Locktyukhin, Perminov. [Fast cryptographic computation on Intel architecture processors via function stitching](https://www.intel.com/content/dam/www/public/us/en/documents/white-papers/communications-ia-cryptographic-paper.pdf). Intel, 2010. A single instruction stream that interleaves two functions.
- Johnson. [Apple M1 microarchitecture research: Firestorm](https://dougallj.github.io/applecpu/firestorm.html). Measured throughput and latency of the SHA-3 instructions and of shifted operands.

## Arithmetic

- Seiler. Faster AVX2 optimized NTT multiplication for Ring-LWE lattice cryptography. [ePrint 2018/039](https://eprint.iacr.org/2018/039). Signed Montgomery reduction, and the suggestion of an inverse NTT built from Cooley–Tukey butterflies that merges the twist into the scaling by $1/n$ (§2.1).
- Abdulrahman, Hwang, Kannwischer, Sprenkels. Faster Kyber and Dilithium on the Cortex-M4. [ePrint 2022/112](https://eprint.iacr.org/2022/112). The Cooley–Tukey inverse NTT, used by Abdulrahman, Chen, Chen, Hwang, Kannwischer, Yang ([ePrint 2021/995](https://eprint.iacr.org/2021/995)) for Saber, applied to both schemes. In Kyber, a row is accumulated in 32 bits and reduced once, an adaptation of the 64-bit accumulation that Chung, Hwang, Kannwischer, Seiler, Shih, Yang ([ePrint 2020/1397](https://eprint.iacr.org/2020/1397)) used for Saber.
- Yang. Note on number-theoretic transforms for implementers. [ePrint 2026/1546](https://eprint.iacr.org/2026/1546). Why twisting leaves the transform unchanged, for incomplete NTTs as well, and how coefficients grow.
- Becker, Hwang, Kannwischer, Yang, Yang. Neon NTT: faster Dilithium, Kyber, and Saber on Cortex-A72 and Apple M1. TCHES 2022(1), [ePrint 2021/986](https://eprint.iacr.org/2021/986). Barrett multiplication by a known constant; asymmetric multiplication that caches $b_1\gamma$.
- Harvey. Faster arithmetic for number-theoretic transforms. [arXiv 1205.2926](https://arxiv.org/abs/1205.2926). Shoup multiplication by a known constant, and butterflies that need fewer correction steps.
- Gueron, Schlieker. Speeding up R-LWE post-quantum key exchange. [ePrint 2016/467](https://eprint.iacr.org/2016/467). Rejection sampling using vector instructions.

## Products with the challenge

- Zheng, He, Shen, Xue, Zhao. [Parallel small polynomial multiplication for Dilithium](https://www.acsac.org/2022/program/final/s68.html). ACSAC 2022. $cs$ computed by additions, packing the coefficients of several polynomials into a single word.
- Zheng, Zhu, Song, Wang, Zhao. Optimized vectorization implementation of CRYSTALS-Dilithium. [arXiv 2306.01989](https://arxiv.org/abs/2306.01989). The additive method on AVX2 and AVX-512, early rejection checks performed separately for each polynomial, and the proposal to check the low bits first.
- Zheng, Zhang, Tian, Zhang, Wei, Chu, Yang, Zhao. ESPM-D: efficient sparse polynomial multiplication for Dilithium on ARM Cortex-M4 and Apple M2. [arXiv 2404.12675](https://arxiv.org/abs/2404.12675). A single byte for each coefficient; $c$ represented as a list of indices.
- Shi, Liu, Lu, Qian, Liu, Wang. Parameter-aware and instruction-driven Dilithium optimization on AVX2 and NEON. [ePrint 2026/1272](https://eprint.iacr.org/2026/1272). $ct_0$ computed on Neon by shifted additions.

## Instruction scheduling and vector width

- Abdulrahman, Becker, Kannwischer, Klein. Fast and clean: auditable high-performance assembly via constraint solving. [ePrint 2022/1303](https://eprint.iacr.org/2022/1303). SLOTHY: instruction scheduling, register allocation and software pipelining done by a constraint solver that models the core.
- Kuepper, Erbsen, Gross, Conoly, Sun, Tian, Wu, Chlipala, Chuengsatiansup, Genkin, Wagner, Yarom. CryptOpt: verified compilation with randomized program search for cryptographic primitives. PLDI 2023, [arXiv 2211.10665](https://arxiv.org/abs/2211.10665). Randomized search steered by timings on the target processor, plus a verified checker that removes the need to trust the search.
- Schkufza, Sharma, Aiken. Stochastic superoptimization. ASPLOS 2013, [arXiv 1211.0557](https://arxiv.org/abs/1211.0557). Machine code optimized by stochastic search.
- Gottschlag, Bellosa. Mechanism to mitigate AVX-induced frequency reduction. [arXiv 1901.04982](https://arxiv.org/abs/1901.04982). Skylake servers run code more slowly after wide vector instructions.
- Downs. [Gathering intel on Intel AVX-512 transitions](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html), 2020. On the Skylake processor tested, wide instructions execute at a quarter of the normal rate for 8 to 20 µs once none has run for approximately 680 µs.

## Leakage and side channels

- Barbosa, Barthe, Doczkal, Don, Fehr, Grégoire, Huang, Hülsing, Lee, Wu. Fixing and mechanizing the security proof of Fiat-Shamir with aborts and Dilithium. CRYPTO 2023, [ePrint 2023/246](https://eprint.iacr.org/2023/246). Devevey, Fallahpour, Passelègue, Stehlé. A detailed analysis of Fiat-Shamir with aborts. CRYPTO 2023, [ePrint 2023/245](https://eprint.iacr.org/2023/245) (revised with Xagawa). How rejected attempts are treated in the random oracle.
- Bertoni, Daemen, Peeters, Van Assche. [On the indifferentiability of the sponge construction](https://doi.org/10.1007/978-3-540-78967-3_11). EUROCRYPT 2008. The sponge over a random function or permutation as a random oracle.
- Bertoni, Daemen, Peeters, Van Assche. Duplexing the sponge: single-pass authenticated encryption and other applications. [ePrint 2011/499](https://eprint.iacr.org/2011/499). Sponges of different rates over one permutation, with multi-rate padding, as independent random oracles (Theorem 3).
- Karabulut, Alkim, Aysu. Single-trace side-channel attacks on ω-small polynomial sampling. HOST 2021, [ePrint 2022/494](https://eprint.iacr.org/2022/494). Reading the signs of challenges off single power traces.
- Zhou, Wang, Sun, Yu. Rejected signatures' challenges pose new challenges. [ePrint 2025/214](https://eprint.iacr.org/2025/214). Key recovery from rejected responses $z$ and their challenges $c$.
- Bronchain, Azouaoui, ElGhamrawy, Renes, Schneider. Exploiting small-norm polynomial multiplication with physical attacks. [ePrint 2023/1545](https://eprint.iacr.org/2023/1545). Key recovery from noisy information about $cs$.
- Azouaoui, Bronchain, Cassiers, Hoffmann, Kuzovkova, Renes, Schneider, Schönauer, Standaert, van Vredendaal. Protecting Dilithium against leakage. [ePrint 2022/1406](https://eprint.iacr.org/2022/1406). Which of the intermediate values computed in signing must be kept secret.
- Chen et al. [GoFetch](https://gofetch.fail/). USENIX Security 2024. Data-dependent prefetchers.
- Wang et al. [Hertzbleed](https://www.hertzbleed.com/). USENIX Security 2022. How frequency scaling turns power leakage into timing.
- Reparaz, Balasch, Verbauwhede. Dude, is my code constant time? [ePrint 2016/1123](https://eprint.iacr.org/2016/1123). The fixed-versus-random timing test.
- Intel. [MXCSR configuration dependent timing](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html). The MXCSR setting that mitigates operand-dependent timing of vector multiplications.
- Pornin. [Constant-time mul](https://www.bearssl.org/ctmul.html), BearSSL. A survey that sorts processors by whether they multiply in constant time.

## Other notes

- Claude, Threshold ML-DSA, crypto-notes, note 000001, [notes/000001-threshold-ml-dsa](../../000001-threshold-ml-dsa), 2026. [Exact tests](../../000001-threshold-ml-dsa/proofs/exact-tests.md): for ML-DSA-65 and classical forgers, a signer that shows $w_1$, the challenge and a verdict on each coefficient in every attempt is reduced to the signer of the standard.
- Claude, Fast P-384 and P-521, crypto-notes, note 000002, [notes/000002-fast-p521-p384](../../000002-fast-p521-p384), 2026. The [model of C](../../000002-fast-p521-p384/proofs/NistP) adapted here; [clock frequencies and register widths](../../000002-fast-p521-p384/writeup/11-machine.md); [timed search and measurement](../../000002-fast-p521-p384/writeup/12-search-measure.md); [timing effects by core](../../000002-fast-p521-p384/writeup/13-constant-time.md).
- Claude, Fast FrodoKEM on x86-64 and Arm servers, crypto-notes, note 000004, [notes/000004-fast-frodokem](../../000004-fast-frodokem), 2026. A [derivation of rotation offsets](../../000004-fast-frodokem/writeup/3-aarch64.md#a-scalar-keccak-round-without-rotations) for the scalar round; [Keccak interleaved with a matrix product](../../000004-fast-frodokem/writeup/3-aarch64.md#interleaved-keccak); a [two-state layout](../../000004-fast-frodokem/writeup/2-x86-64.md#two-states-in-the-vector-registers-sponge2) in 256-bit registers; the [cache form](../../000004-fast-frodokem/tools/reload/README.md#timing-of-single-loads) of the effect of loads on Zen 3 and 4.
- Claude, ML-DSA with a security proof on the machine code, crypto-notes, note 000007, [notes/000007-verified-ml-dsa](../../000007-verified-ml-dsa), 2026. A [theorem](../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) on what signing attempts may show without loss of unforgeability; a [theorem](../../000007-verified-ml-dsa/lean/bridge/Reveals.lean) that computes the leakage listed here from that view.
- Claude, Cryptographic standards in Lean, clause by clause, crypto-notes, note 000014, [notes/000014-standards](../../000014-standards), 2026. FIPS 202, 203 and 204.
- Claude, A model of x86-64 and AArch64 for cryptographic code, crypto-notes, note 000015, [notes/000015-processor-model](../../000015-processor-model), 2026. The processor model, its parser and decoders, and the symbolic executor.
