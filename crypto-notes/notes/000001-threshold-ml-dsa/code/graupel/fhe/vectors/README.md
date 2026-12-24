# Test vectors for graupel-fhe

Five files of test vectors live in this folder. parts.txt and readouts.txt hold values of the inexpensive components, which tests/vectors.rs and src/evaluator/tests.rs check. block.txt holds digests of one complete block (tests/block.rs). Lean prints circuit.txt and last-stage.txt, which fix the circuit and its last stage. The page's last two sections describe them.

## Encoding

Each digest consists of the first 32 bytes of SHAKE256 output. Values are encoded little-endian, with 4 bytes for a residue, 8 for an integer and 16 for a fraction. A vector modulo Q is listed prime by prime.

## Pseudorandom inputs

SplitMix64, denoted Rng(seed), generates the inputs. To produce an output word it adds 0x9E3779B97F4A7C15 to the state s, sets z = (s ^ s >> 30) * 0xBF58476D1CE4E5B9, then z = (z ^ z >> 27) * 0x94D049BB133111EB, and returns z ^ z >> 31, with every operation taken modulo 2^64. Each kind of value is obtained from these words as follows.

| Draw | One value |
|-|-|
| below(m) | floor(word * m / 2^64) |
| small(b) | below(2 b + 1) - b |
| ternary(m) | 1 if below(m) is 0, -1 if it is 1, and 0 otherwise |
| error | the count of ones in word >> 23, less that count in the next word |
| uniform half of a row | below(p) for each place of each limb, prime after prime |
| public vectors | below(769) for 3,072 * 512 coefficients, in the order of the streams |

## Secrets and errors

Rng(5) supplies the secrets, in this order: sk (61,440 of ternary(32)), ok (15,360 of ternary(4)), s1 (1,280 of small(15)), s2 (1,536 of small(3)), the lock secrets (4,800 of ternary(4)) and Gamma (128 of small(2^30)). Each row's error comes from Rng(h). h starts at the row's number, and for each byte of the row's name it is updated as h = 257 h + byte modulo 2^64. Seed rows draw small(492) in place of an error.

## parts.txt

The ciphertexts a and b have uniform coefficients, drawn from Rng(11) and Rng(12) respectively, starting with c0. In the listings a ciphertext appears coefficient by coefficient, first c0 and then c1.

| Name | Value |
|-|-|
| certificate steps | the bits of certificate_probe's floating-point outputs (an embedding of x_i = (7,919 i mod 1,001) - 500, its error, and the two read-out bounds after a division by 2^30 with e = 1 and fractions (104,729 i mod 1,000)/2,000 - 1/4 in single precision), 8 bytes each. They are pinned for compilers and kernels |
| shapes | "name number [primes];" for the signing-key row, the lock rows and the rows of the main ring, with primes by value and nothing between entries |
| evaluation form | c0 of a in evaluation form |
| integers | 1,000 of small(2^61) from Rng(13) as residues, filled with zeros to 15,360 |
| product; combination | a0 b0; 3 a0 + 2^27 b0, by coefficient |
| fractions | the first 1,280 coefficients x of a0 as the sum over primes p of y h + floor(y l / 2^64) mod 2^128, with y = x (Q/p)^-1 mod p, h = floor((2^128 - 1)/p) and l = floor(2^64 (2^128 - p h)/p) |
| scaled; constant | round(123456789012 Q / 769^4) modulo each prime; a with that constant added, which stays a in all later rows |
| times polynomial | a times the polynomial with coefficients (i mod 3) - 1 |
| lock row 7 | its stored half, with its uniform half from Rng(15) |
| lock products | the switches of a by lock secrets 0 to 3 and of b by secret 4, on rows whose uniform halves come in order from Rng(14), product after product |
| lock coefficients; lock mask | the 960 read values of each product's phase; two lines of the mask (LockShare on the whole key, with c0 and weight 1) as fractions, with matrices of small(384) from Rng(16), line by line and 20 columns a line |
| to-opening, invert-zeta5, conjugate-key, gamma | the stored half of the last row of that kind in evaluation form, with its uniform half from Rng(17) |
| mixer | the four wires before their signs, on four arrays of 5,120 small(1000) from Rng(18) |
| residues, nonce k, masked exponentials, cells | the model on the seed rows' values and the public vectors from Rng(19). Residues lie in [0, 769), output after output, by slot (z, m, a). A masked exponential is E + r as an integer, without the constant E0. |

## readouts.txt

The two nonce ciphertexts are uniform in evaluation form. They are drawn from Rng(21) in order of ciphertext, then half, then prime, 61,440 values each. Ciphertexts with uniform coefficients come from Rng(22), in the following order: 16 strands of u, common to all attempts, 16 strands of the one-hot vectors, the ciphertext of the heads, 16 strands of Gamma, and, for the last line, 16 more strands of u for each attempt in turn.

| Name | Value |
|-|-|
| weights | the 240 read-out weights of each polynomial j of each attempt k, k first, as integers |
| read-out | the read-outs of all 77 polynomials for a share with uniform coefficients from Rng(23), as one vector of 19,712 values with no Lagrange weight, without and with c0 |
| statistic k | ct_v without its constant, for c_i = (i mod 3) - 1 and the 128 values e_i = (i mod 25) - 12 in place of ac(c), by coefficient |
| reject bit k | ct_b where the cells i with i mod 3 = 0 are refused |
| words of gamma; of the nonce ciphertexts | each strand in evaluation form; each of the four parts of each ciphertext by coefficient, six limbs of c0 and then six of c1 |
| words of the other ciphertexts | the strands of u, the one-hot strands and the heads in evaluation form, in the order of BlockHash |

## circuit.txt

Lean prints circuit.txt, and src/circuit/listed.rs reads it. The file opens with a header that has the primes, the 25 keys, the 17 derivations and the exponents of the diagonals. Below the header, each line describes one call: the wire of its result, its kind, its inputs, key, dropped primes and constants, and after those the level, the special primes in use and the power of pi. A scalar written `s<n>:<k>` is k modulo pi^n, and a plaintext `p<e>` lists its values modulo pi^e at the slots 256 (20 z + m) + a. The diagonal `d<g>.<b>` goes with giant step g and baby step b, and `a<i>.<g>.<b>` is the public vector of output i, step g and seed ciphertext b.

By a Lean theorem, this list unfolds to the program of the noise theorem, and its numbers have the two digests in [listed.rs](../src/circuit/listed.rs). A digest changes if even one number is changed. The digests guard against accidental errors, but they give no protection against an adversary. The program lean/run/GraupelTrace.lean prints this file and last-stage.txt, then compares what it printed with the stored text.

## last-stage.txt

last-stage.txt is printed by Lean and read by the tests in [src/evaluator/listed.rs](../src/evaluator/listed.rs) and [core/tests/listed.rs](../../core/tests/listed.rs). Lean's last stage appears line by line in five lists: split (16 strands from one pair), heads, hot (the sum of the one-hot vectors), and the products with dual elements for u and for Gamma. Each line builds one pair from earlier lines, as one of the following: an input, the product with the element dual to some weights over a gain (dual), one key switch (turn), a sum, a difference, or the product with X^s (power) or zeta_5^s (root). A fold is the trace over zeta_5 of m times a line.

After the lists come the following numbers: the mask's offset, round(Q E1 / P^4) and round(Q / P^4) as three 64-bit limbs from the lowest up, the first term of the bound on a conjugate row, the bounds on keys and errors, the refused cells at each range as bits, the least value of each range, ac(c) for c_i = (i mod 3) - 1, and verdicts on bounds at the edges of the test (a line lists six bounds, and the last one stands for nine of the 14 bounds of an attempt). The six digests at the end of the file are stated in a Lean theorem. Four of them cover the read-out weights and the conjugate factors, and the file lists neither.
