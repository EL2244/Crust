# Speed

This folder times key generation, signing and verification for the three parameter sets, for our code and for other libraries, on one x86-64 and one AArch64 core. The tests for leaks through time are in [ct](ct/README.md).

## Method

We time our code in two forms, the binary (the machine code that the [proofs](../README.md) are about) and the C that Lean generates from the same program. It is called at its entries (the internal functions of FIPS 204) or through the shell, the unverified code that wraps them. Signing has a quiet form, which performs every check of an attempt, and a quick form, which aborts an attempt early ([definitions](../code/README.md#entries)).

| library | what is timed |
|-|-|
| binary | the entries of the binary, from encoded keys; it is placed at the start of a page |
| binary+shell | the same through the shell, with its copies, system calls, wipes and change of processor mode (DIT or MXCSR) |
| generated-c | the entries of the generated C, gcc 13.3 -O2 |
| note-000003 | the library of [note 000003](../../000003-fast-mlkem-mldsa), from encoded keys, with the target that it picks for the core: avx512y (AVX-512 on 256-bit registers) on Ice Lake, v2 (Neon with the SHA-3 instructions) on Neoverse V2 |
| openssl | OpenSSL 3.5.9 (gcc 13.3 -O3) through EVP, signing and verifying on a loaded key |
| openssl+import | the same with the import of the encoded key in each call; the import of sk recomputes the public key |
| aws-lc | AWS-LC 5.12.0, whose ML-DSA is mldsa-native with its assembly, below EVP, from encoded keys |
| aws-lc-portable | the same built without assembly (gcc 13.3 -O3) |

Every library receives the same seeds, messages (|M′| = 64 bytes, empty context) and rnd. The script checks that keys and signatures match, which means every library makes the same signing attempts; for our code it compares the signatures of the quick form, which equal the quiet ones. Calls are timed one at a time on a single core, back to back across the keys. Taking as a key's time the least over all runs removes most of the noise of a shared host. [results.csv](results.csv) holds the median and the mean of these times across the keys, along with the difference between the means from the two halves of the runs. Cycles are the mean times the clock rate, taken as the best timing of a chain of dependent additions.

## Results

Times are given in microseconds, in the order ML-DSA-44 / -65 / -87, for 500 keys and 12 runs on virtual machines, each run of two rounds over the keys. The keygen and verify columns give medians over the keys; the tables of [the front page](../README.md#implementation-and-performance) and the paper, and the ratios they quote, use means throughout. Our rows sign in the quiet form unless marked quick. The two halves of the runs differ by at most 0.4% on Ice Lake and 4.6% on Neoverse V2 (1% or less except for note 000003 at ML-DSA-87).

Signing time rises in steps of one attempt, which makes its mean more stable than its median. On average the 500 cases need 4.67 / 4.85 / 4.13 attempts, versus the [expected](../code/tools/empty-keys.txt) 4.36 / 5.14 / 3.91. At the expected numbers our mean times for quiet signing would be roughly 5% lower, 4.5% higher and 4% lower.

**Intel Xeon, Ice Lake (x86-64), 3.48 GHz**

| library | keygen | sign, median | sign, mean | verify |
|-|-|-|-|-|
| binary | 101 / 160 / 265 | 260 / 351 / 516 | 366 / 493 / 637 | 89 / 141 / 233 |
| binary, quick | | 218 / 304 / 451 | 293 / 404 / 541 | |
| binary+shell | 107 / 169 / 278 | 271 / 364 / 534 | 378 / 508 / 655 | 95 / 149 / 246 |
| binary+shell, quick | | 228 / 314 / 470 | 304 / 418 / 558 | |
| generated-c | 75 / 123 / 203 | 187 / 256 / 386 | 262 / 360 / 474 | 67 / 108 / 181 |
| generated-c, quick | | 160 / 223 / 342 | 216 / 299 / 407 | |
| note-000003 | 10 / 16 / 26 | 23 / 34 / 49 | 30 / 43 / 58 | 10 / 16 / 26 |
| openssl | 112 / 196 / 281 | 473 / 676 / 989 | 666 / 977 / 1,246 | 126 / 192 / 300 |
| openssl+import | 112 / 196 / 281 | 576 / 848 / 1,264 | 770 / 1,140 / 1,524 | 131 / 199 / 309 |
| aws-lc | 27 / 47 / 72 | 76 / 108 / 156 | 101 / 140 / 186 | 26 / 41 / 64 |
| aws-lc-portable | 67 / 126 / 183 | 245 / 356 / 494 | 317 / 446 / 580 | 74 / 117 / 191 |

**Arm Neoverse V2 (AArch64), 2.69 GHz**

| library | keygen | sign, median | sign, mean | verify |
|-|-|-|-|-|
| binary | 99 / 158 / 258 | 264 / 355 / 528 | 375 / 504 / 656 | 86 / 136 / 225 |
| binary, quick | | 219 / 302 / 458 | 295 / 409 / 551 | |
| binary+shell | 101 / 160 / 261 | 267 / 357 / 531 | 377 / 507 / 659 | 87 / 138 / 228 |
| binary+shell, quick | | 221 / 305 / 461 | 298 / 412 / 554 | |
| generated-c | 61 / 98 / 162 | 154 / 211 / 315 | 216 / 294 / 386 | 54 / 87 / 145 |
| generated-c, quick | | 132 / 182 / 277 | 177 / 243 / 329 | |
| note-000003 | 15 / 25 / 45 | 33 / 54 / 84 | 45 / 69 / 96 | 15 / 25 / 43 |
| openssl | 101 / 173 / 253 | 446 / 636 / 924 | 628 / 919 / 1,172 | 116 / 177 / 276 |
| openssl+import | 101 / 173 / 253 | 539 / 785 / 1,173 | 722 / 1,066 / 1,420 | 120 / 183 / 283 |
| aws-lc | 27 / 46 / 76 | 70 / 102 / 153 | 92 / 130 / 180 | 25 / 43 / 72 |
| aws-lc-portable | 54 / 103 / 155 | 147 / 221 / 323 | 189 / 274 / 375 | 56 / 91 / 154 |

## Running

    OPENSSL=openssl-3.5.9 AWSLC=aws-lc-sys-0.47.0/aws-lc ./run.sh WORK "name of the core"
    python3 tables.py > tables.txt

`run.sh` builds in the folder WORK, writes the lines of one core in results.csv and the numbers of signing attempts in [attempts.csv](attempts.csv). From these files `tables.py` prints the tables above, those of the front page and the paper, and the ratios quoted there ([tables.txt](tables.txt)). The script needs gcc, binutils, make, cmake, ninja and Python 3. OPENSSL is the folder of [OpenSSL 3.5.9](https://openssl-library.org/source/) after `./Configure && make`, and AWS-LC 5.12.0 is the copy in the crate [aws-lc-sys 0.47.0](https://crates.io/crates/aws-lc-sys/0.47.0).
