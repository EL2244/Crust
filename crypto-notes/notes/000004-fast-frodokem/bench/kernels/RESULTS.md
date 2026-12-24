# Routines

Written by `../tables.py` from `../raw/`, at n = 976. [README.md](README.md) says what is timed.

## x86-64

### A·S / S′·A, thousands of cycles

| CPU | vnni | wino | vl | vaes | aesni |
|---|---|---|---|---|---|
| Granite Rapids | 268 / 279 | 347 / 390 | 490 / 482 | 618 / 610 | 879 / 877 |
| Emerald Rapids | 266 / 279 | 346 / 387 | 491 / 482 | 587 / 587 | 825 / 825 |
| Sapphire Rapids | 267 / 279 | 346 / 387 | 491 / 482 | 603 / 587 | 841 / 841 |
| Ice Lake | 266 / 278 | 347 / 387 | 491 / 482 | 612 / 599 | 850 / 835 |
| Cascade Lake |  |  |  |  | 1421 / 1391 |
| Zen 5 | 262 / 252 | 198 / 209 | 515 / 484 | 525 / 533 | 763 / 772 |
| Zen 4 | 483 / 488 | 383 / 384 | 502 / 482 | 545 / 556 | 781 / 795 |
| Zen 3 |  |  |  | 557 / 569 | 799 / 809 |

### The same with `VPMADDWD` and `VPADDD` (../alt)

| CPU | vnni | wino | vl |
|---|---|---|---|
| Granite Rapids | 384 / 400 | 414 / 453 | 547 / 548 |
| Emerald Rapids | 386 / 400 | 414 / 451 | 543 / 550 |
| Sapphire Rapids | 385 / 400 | 413 / 450 | 543 / 549 |
| Ice Lake | 389 / 399 | 414 / 454 | 573 / 573 |
| Zen 5 | 260 / 267 | 225 / 231 | 509 / 488 |
| Zen 4 | 513 / 540 | 446 / 437 | 604 / 522 |

### The same variants, % more cycles with `VPMADDWD` and `VPADDD`

| CPU | vnni | wino | vl |
|---|---|---|---|
| Granite Rapids | 43 / 43 | 19 / 16 | 12 / 14 |
| Emerald Rapids | 45 / 43 | 20 / 16 | 11 / 14 |
| Sapphire Rapids | 44 / 43 | 19 / 16 | 10 / 14 |
| Ice Lake | 46 / 44 | 19 / 17 | 17 / 19 |
| Zen 5 | -1 / 6 | 14 / 11 | -1 / 1 |
| Zen 4 | 6 / 11 | 17 / 14 | 20 / 8 |

### A·S / S′·A, cycles for 32 entries

| CPU | vnni | wino | vl | vaes | aesni |
|---|---|---|---|---|---|
| Granite Rapids | 9.0 / 9.4 | 11.7 / 13.1 | 16.5 / 16.2 | 20.8 / 20.5 | 29.5 / 29.5 |
| Emerald Rapids | 8.9 / 9.4 | 11.6 / 13.0 | 16.5 / 16.2 | 19.7 / 19.7 | 27.7 / 27.7 |
| Sapphire Rapids | 9.0 / 9.4 | 11.6 / 13.0 | 16.5 / 16.2 | 20.3 / 19.7 | 28.3 / 28.3 |
| Ice Lake | 8.9 / 9.3 | 11.7 / 13.0 | 16.5 / 16.2 | 20.6 / 20.1 | 28.5 / 28.1 |
| Cascade Lake |  |  |  |  | 47.7 / 46.7 |
| Zen 5 | 8.8 / 8.5 | 6.6 / 7.0 | 17.3 / 16.3 | 17.6 / 17.9 | 25.6 / 25.9 |
| Zen 4 | 16.2 / 16.4 | 12.9 / 12.9 | 16.9 / 16.2 | 18.3 / 18.7 | 26.2 / 26.7 |
| Zen 3 |  |  |  | 18.7 / 19.1 | 26.8 / 27.2 |

### A·S / S′·A with 116 blocks squeezed inside, thousands of cycles

| CPU | vnni | wino | vl | vaes | aesni |
|---|---|---|---|---|---|
| Granite Rapids | 288 / 290 | 350 / 417 | 495 / 508 | 618 / 615 | 864 / 882 |
| Emerald Rapids | 272 / 304 | 347 / 390 | 493 / 483 | 609 / 607 | 833 / 832 |
| Sapphire Rapids | 279 / 285 | 349 / 389 | 494 / 483 | 594 / 593 | 849 / 850 |
| Ice Lake | 275 / 287 | 350 / 395 | 517 / 486 | 659 / 642 | 893 / 879 |
| Cascade Lake |  |  |  |  | 1424 / 1399 |
| Zen 5 | 256 / 251 | 208 / 211 | 509 / 483 | 525 / 534 | 763 / 772 |
| Zen 4 | 484 / 488 | 383 / 382 | 502 / 483 | 554 / 563 | 788 / 801 |
| Zen 3 |  |  |  | 565 / 572 | 804 / 812 |

### S′·A without / with the 116 blocks, µs

| CPU | vnni | wino | vl | vaes | aesni |
|---|---|---|---|---|---|
| Granite Rapids | 73 / 90 | 103 / 118 | 124 / 130 | 160 / 162 | 225 / 226 |
| Emerald Rapids | 87 / 95 | 121 / 131 | 151 / 151 | 184 / 190 | 258 / 260 |
| Sapphire Rapids | 87 / 92 | 125 / 145 | 151 / 151 | 189 / 192 | 263 / 266 |
| Ice Lake | 82 / 85 | 114 / 116 | 138 / 139 | 172 / 189 | 240 / 259 |
| Cascade Lake |  |  |  |  | 517 / 520 |
| Zen 5 | 56 / 56 | 47 / 47 | 107 / 107 | 119 / 119 | 172 / 172 |
| Zen 4 | 133 / 133 | 105 / 104 | 131 / 132 | 152 / 153 | 217 / 218 |
| Zen 3 |  |  |  | 159 / 160 | 226 / 227 |

### S′·A without / with the 116 blocks, GHz

| CPU | vnni | wino | vl | vaes | aesni |
|---|---|---|---|---|---|
| Granite Rapids | 3.81 / 3.23 | 3.81 / 3.52 | 3.90 / 3.90 | 3.81 / 3.81 | 3.90 / 3.90 |
| Emerald Rapids | 3.20 / 3.20 | 3.20 / 2.99 | 3.20 / 3.20 | 3.20 / 3.20 | 3.20 / 3.20 |
| Sapphire Rapids | 3.20 / 3.10 | 3.09 / 2.69 | 3.20 / 3.20 | 3.20 / 3.10 | 3.20 / 3.20 |
| Ice Lake | 3.39 / 3.39 | 3.39 / 3.39 | 3.49 / 3.49 | 3.49 / 3.39 | 3.49 / 3.39 |
| Cascade Lake |  |  |  |  | 2.69 / 2.69 |
| Zen 5 | 4.50 / 4.48 | 4.49 / 4.49 | 4.50 / 4.50 | 4.50 / 4.50 | 4.50 / 4.49 |
| Zen 4 | 3.67 / 3.67 | 3.67 / 3.67 | 3.67 / 3.67 | 3.67 / 3.67 | 3.67 / 3.67 |
| Zen 3 |  |  |  | 3.57 / 3.57 | 3.57 / 3.57 |

### Serial Keccak, cycles a block (`sponge2`, with input and output) or a call

| CPU | sponge2_both | sponge2_absorb | sponge2_squeeze | keccak_f1600_x1_avx512 | keccak_f1600_x1_scalar | keccak_f1600_x2_avx2 |
|---|---|---|---|---|---|---|
| Granite Rapids | 692 | 685 | 683 | 828 | 797 | 1402 |
| Emerald Rapids | 690 | 684 | 683 | 830 | 789 | 1413 |
| Sapphire Rapids | 689 | 683 | 682 | 831 | 787 | 1401 |
| Ice Lake | 687 | 680 | 681 | 861 | 963 | 1310 |
| Cascade Lake | 750 | 732 | 742 | 942 | 1029 | 1280 |
| Zen 5 | 698 | 692 | 693 | 771 | 837 | 1181 |
| Zen 4 | 614 | 606 | 608 | 726 | 891 | 1135 |
| Zen 3 |  |  |  |  | 873 | 1200 |

### Rows from SHAKE128: cycles a step of all lanes / a round / thousands for A

| CPU | shake_rows8 | shake_rows4_vl | shake_rows4_avx2 |
|---|---|---|---|
| Granite Rapids | 1197 / 49.9 / 1752 | 808 / 33.7 / 2365 | 1574 / 65.6 / 4609 |
| Emerald Rapids | 1219 / 50.8 / 1785 | 818 / 34.1 / 2396 | 1592 / 66.3 / 4661 |
| Sapphire Rapids | 1220 / 50.8 / 1785 | 819 / 34.1 / 2399 | 1592 / 66.3 / 4662 |
| Ice Lake | 1277 / 53.2 / 1869 | 834 / 34.7 / 2441 | 1607 / 67.0 / 4706 |
| Cascade Lake | 1240 / 51.7 / 1815 | 854 / 35.6 / 2502 | 1689 / 70.4 / 4946 |
| Zen 5 | 802 / 33.4 / 1174 | 776 / 32.3 / 2272 | 1403 / 58.4 / 4107 |
| Zen 4 | 1476 / 61.5 / 2160 | 762 / 31.8 / 2231 | 1346 / 56.1 / 3942 |
| Zen 3 |  |  | 1349 / 56.2 / 3950 |

### Products with stored rows, A·S / S′·A, thousands of cycles for 976 rows

| CPU | vnni | vl | avx2 |
|---|---|---|---|
| Granite Rapids | 169 / 229 | 244 / 331 | 347 / 342 |
| Emerald Rapids | 136 / 227 | 240 / 329 | 341 / 339 |
| Sapphire Rapids | 134 / 232 | 240 / 329 | 363 / 361 |
| Ice Lake | 194 / 281 | 244 / 358 | 365 / 360 |
| Cascade Lake | 161 / 303 | 254 / 498 | 444 / 424 |
| Zen 5 | 123 / 146 | 240 / 264 | 281 / 287 |
| Zen 4 | 248 / 263 | 240 / 299 | 299 / 307 |
| Zen 3 |  |  | 309 / 315 |

### 512-bit instructions alone, cycles for one of each

| CPU | aes | dpwssd | maddwd | mullw | add | xor | unpack | ternlog | rol |
|---|---|---|---|---|---|---|---|---|---|
| Granite Rapids | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 0.50 | 1.00 | 0.50 | 1.00 |
| Emerald Rapids | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 0.50 | 1.00 | 0.50 | 1.00 |
| Sapphire Rapids | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 0.50 | 1.00 | 0.50 | 1.00 |
| Ice Lake | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 0.50 | 1.00 | 0.50 | 1.00 |
| Zen 5 | 0.50 | 0.50 | 0.50 | 0.50 | 0.25 | 0.25 | 0.25 | 0.27 | 0.50 |
| Zen 4 | 0.99 | 0.99 | 0.99 | 0.99 | 0.50 | 0.50 | 0.66 | 0.63 | 0.99 |

### 512-bit instructions mixed, cycles for one of each

| CPU | aes+dpwssd | aes+maddwd | aes+mullw | aes+add | aes+xor | aes+unpack | aes+ternlog | aes+rol | dpwssd+add | aes+dpwssd+add | aes+dpwssd+add+add | ternlog+rol |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Granite Rapids | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 2.00 | 1.00 | 1.50 | 2.00 | 1.00 |
| Emerald Rapids | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 2.00 | 1.00 | 1.50 | 2.00 | 1.00 |
| Sapphire Rapids | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 2.00 | 1.00 | 1.50 | 2.00 | 1.00 |
| Ice Lake | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 2.00 | 1.00 | 1.50 | 2.00 | 1.00 |
| Zen 5 | 1.00 | 1.00 | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 1.00 | 0.50 | 1.00 | 1.00 | 0.50 |
| Zen 4 | 1.98 | 1.98 | 1.98 | 0.99 | 0.99 | 1.00 | 1.17 | 1.98 | 1.01 | 1.98 | 1.98 | 1.17 |

## aarch64

### Products, thousands of cycles / cycles a block

| CPU | sa_mla | as_mla | sa_dot | as_dot |
|---|---|---|---|---|
| Graviton 4 | 518 / 4.4 | 520 / 4.4 | 695 / 5.8 | 616 / 5.2 |
| Graviton 3 | 540 / 4.5 | 553 / 4.6 | 765 / 6.4 | 653 / 5.5 |
| Graviton 2 | 1945 / 16.3 | 1929 / 16.2 | 1203 / 10.1 | 1093 / 9.2 |

### Cycles that a permutation inside a tile adds

| CPU | sa_mla/1 | sa_mla/2 | as_mla/1 | as_mla/2 | sa_dot/1 | sa_dot/2 | as_dot/1 |
|---|---|---|---|---|---|---|---|
| Graviton 4 | 133 | 141 | 133 | 141 | -16 | -14 | 16 |
| Graviton 3 | 40 | 82 | 109 | 91 | 18 | 24 | 50 |
| Graviton 2 | 182 | 187 | 138 | 141 | 153 | 153 | 151 |

### Keccak on one state, cycles a call

| CPU | keccak_f1600_x1_scalar | keccak_f1600_x1_sha3 |
|---|---|---|
| Graviton 4 | 620 | 1554 |
| Graviton 3 | 659 | 1554 |
| Graviton 2 | 862 |  |

### Rows from SHAKE128: cycles a step of all states / a round / a permutation

| CPU | squeeze2 | squeeze3 | squeeze4 |
|---|---|---|---|
| Graviton 4 | 1546 / 64.4 / 773 | 805 / 33.5 / 268 | 1365 / 56.9 / 341 |
| Graviton 3 | 1553 / 64.7 / 776 | 811 / 33.8 / 270 | 1420 / 59.2 / 355 |
| Graviton 2 |  |  | 2307 / 96.1 / 577 |

### Products with stored rows, A·S / S′·A, thousands of cycles for 976 rows

| CPU | mla | dot |
|---|---|---|
| Graviton 4 | 477 / 496 | 349 / 519 |
| Graviton 3 | 478 / 500 | 397 / 632 |
| Graviton 2 | 1914 / 1922 | 601 / 1053 |

## s2n-bignum

### Its Keccak routines on one, two and four states, cycles a call

| CPU | keccak_f1600 | keccak_f1600_alt | keccak_f1600_alt2 | keccak2_f1600 | keccak2_f1600_alt | keccak4_f1600 | keccak4_f1600_alt | keccak4_f1600_alt2 |
|---|---|---|---|---|---|---|---|---|
| Granite Rapids | 918 |  |  |  |  | 2057 | 1625 |  |
| Emerald Rapids | 911 |  |  |  |  | 2305 | 1726 |  |
| Sapphire Rapids | 907 |  |  |  |  | 2309 | 1624 |  |
| Ice Lake | 1154 |  |  |  |  | 1686 | 1620 |  |
| Cascade Lake | 1261 |  |  |  |  | 1864 | 1716 |  |
| Zen 5 | 906 |  |  |  |  | 1614 | 1527 |  |
| Zen 4 | 978 |  |  |  |  | 1659 | 1460 |  |
| Zen 3 | 964 |  |  |  |  | 1667 | 1459 |  |
| Graviton 4 | 666 | 1545 | 776 | 1556 | 1015 | 1624 | 1650 | 1396 |
| Graviton 3 | 723 | 1545 | 827 | 1560 | 1021 | 1662 | 1603 | 1488 |
| Graviton 2 | 929 |  | 1154 |  |  |  | 2603 |  |

### Its fastest routine on four states

| CPU | cycles a permutation |
|---|---|
| Granite Rapids | 406 |
| Emerald Rapids | 432 |
| Sapphire Rapids | 406 |
| Ice Lake | 405 |
| Cascade Lake | 429 |
| Zen 5 | 382 |
| Zen 4 | 365 |
| Zen 3 | 365 |
| Graviton 4 | 349 |
| Graviton 3 | 372 |
| Graviton 2 | 651 |

### Row routines, cycles a permutation with its stores / % fewer than its fastest routine on four states

| CPU | shake_rows4_avx2 | squeeze2 | squeeze3 | squeeze4 |
|---|---|---|---|---|
| Granite Rapids | 393 / 3 |  |  |  |
| Emerald Rapids | 398 / 8 |  |  |  |
| Sapphire Rapids | 398 / 2 |  |  |  |
| Ice Lake | 402 / 1 |  |  |  |
| Cascade Lake | 422 / 2 |  |  |  |
| Zen 5 | 351 / 8 |  |  |  |
| Zen 4 | 337 / 8 |  |  |  |
| Zen 3 | 337 / 8 |  |  |  |
| Graviton 4 |  | 773 / -122 | 268 / 23 | 341 / 2 |
| Graviton 3 |  | 776 / -109 | 270 / 27 | 355 / 5 |
| Graviton 2 |  |  |  | 577 / 11 |

## A core with the SHA-3 instructions on both vector ports

Neoverse N3 at 3.4 GHz. The crate chooses `squeeze2` and `keccak_f1600_x1_sha3` there.

### Cycles a permutation

| CPU | squeeze2 | squeeze3 | squeeze4 | keccak_f1600_x1_sha3 | keccak_f1600_x1_scalar |
|---|---|---|---|---|---|
| Neoverse N3 | 414 | 459 | 514 | 811 | 956 |

### s2n-bignum, cycles a permutation

| CPU | keccak_f1600_alt | keccak2_f1600 | keccak4_f1600_alt2 |
|---|---|---|---|
| Neoverse N3 | 818 | 419 | 493 |

### Key generation / encapsulation / decapsulation, µs, with the SHA-3 instructions and with them hidden (`ours-baseline`)

| CPU | ours 976-AES | ours-baseline 976-AES | ours 976-SHAKE | ours-baseline 976-SHAKE |
|---|---|---|---|---|
| Neoverse N3 | 349 / 376 / 354 | 354 / 388 / 359 | 1842 / 1843 / 1847 | 2174 / 2177 / 2182 |

## Shares

### Thousands of cycles, in the variants that the processor runs

| CPU | S′·A | 116 serial permutations | three such ÷ S′·A, % | sampler, 8n words |
|---|---|---|---|---|
| Granite Rapids | 279 | 79 | 85 | 5 |
| Emerald Rapids | 279 | 79 | 86 | 5 |
| Sapphire Rapids | 279 | 79 | 85 | 5 |
| Ice Lake | 482 | 79 | 49 | 5 |
| Cascade Lake | 1391 | 85 | 18 | 5 |
| Zen 5 | 209 | 80 | 115 | 4 |
| Zen 4 | 384 | 70 | 55 | 4 |
| Zen 3 | 569 | 101 | 53 | 4 |
| Graviton 4 | 518 | 72 | 42 | 8 |
| Graviton 3 | 540 | 76 | 42 | 9 |
| Graviton 2 | 1203 | 100 | 25 | 14 |

## Port bounds

| Part | CPU | Measured | Bound | Count |
|---|---|---|---|---|
| AES product, thousands of cycles | Granite Rapids | 268–279 | 253–272 | 17 operations for 32 entries, 2 ports; S′·A 18, on 992 columns |
|  | Zen 4 | 383–384 | 372 | 16 AES and 9 `VPDPWSSD` for 64 entries, 2 ports of 256 bits |
|  | Zen 5 | 198–209 | 186 | the same, 2 ports of 512 bits |
|  | Graviton 4 | 518 | 506 | S′·A: rounds 3 to 10, 1 `EOR` and 8 `MLA` a block, 4 ports |
| Serial Keccak, cycles a block | Granite Rapids | 692 | 640 | 80 operations a round besides moves, 3 ports |
|  | Graviton 4 | 620 | 510 | 101 operations a round, 4.75 a cycle as measured |
| SHAKE rows, cycles a round | Granite Rapids | 49.9 | 47.5 | 95 operations besides moves and loads, 2 ports |
|  | Zen 4 | 61.5 | 47.5 | the same, 4 ports of 256 bits |
|  | Zen 5 | 33.4 | 23.8 | the same, 4 ports of 512 bits |
|  | Graviton 4 | 33.5 | 31 | 31 SHA-3 instructions, 1 port |

## aarch64 ports

From `../raw/ports/`, a separate run on other machines with the same cores.

### Instructions alone, cycles for one of each

| CPU | aes | mla | sdot | eor | shl | sri | xar | bcax | eor3 | rax1 | eor-ror | bic-ror | eor-x | chain-ror |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Graviton 4 | 0.25 | 0.50 | 0.43 | 0.25 | 0.50 | 0.50 | 1.00 | 1.00 | 1.00 | 1.00 | 0.22 | 0.22 | 0.22 | 1.00 |
| Graviton 3 | 0.25 | 0.50 | 0.37 | 0.25 | 0.50 | 0.50 | 1.00 | 1.00 | 1.00 | 1.00 | 0.26 | 0.26 | 0.26 | 1.00 |
| Graviton 2 | 1.00 | 2.00 | 0.50 | 0.50 | 1.00 | 1.00 |  |  |  |  | 0.35 | 0.35 | 0.35 | 1.00 |
| Neoverse N3 | 0.50 | 1.00 | 0.50 | 0.50 | 1.00 | 1.00 | 0.50 | 0.50 | 0.50 | 0.50 | 0.26 | 0.26 | 0.26 | 1.00 |

### Instructions mixed, cycles for one of each

| CPU | aes+mla | aes+sdot | aes+eor | mla+eor | shl+eor | xar+bcax | xar+eor | xar+shl | xar+eor+eor+eor | eor+eor-ror | aes+mla+eor-ror |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Graviton 4 | 0.52 | 0.50 | 0.50 | 0.58 | 0.56 | 2.00 | 1.00 | 1.00 | 1.00 | 0.26 | 0.55 |
| Graviton 3 | 0.50 | 0.50 | 0.51 | 0.50 | 0.56 | 2.00 | 1.00 | 1.00 | 1.00 | 0.26 | 0.50 |
| Graviton 2 | 2.00 | 1.00 | 1.00 | 2.00 | 1.00 |  |  |  |  | 0.52 | 2.00 |
| Neoverse N3 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 2.00 | 0.50 | 1.00 |

### Products, cycles a block: this run / main run / bound at these rates

| CPU | sa_mla | as_mla | sa_dot | as_dot |
|---|---|---|---|---|
| Graviton 4 | 4.35 / 4.35 / 4.26 | 4.37 / 4.37 / 4.26 | 5.83 / 5.83 / 4.76 | 5.16 / 5.17 / 4.51 |
| Graviton 3 | 4.36 / 4.54 / 4.26 | 4.38 / 4.64 / 4.26 | 6.42 / 6.42 / 4.76 | 5.47 / 5.48 / 4.51 |
| Graviton 2 | 16.32 / 16.33 / 16.00 | 16.20 / 16.20 / 16.00 | 10.16 / 10.11 / 9.51 | 9.23 / 9.18 / 9.01 |
| Neoverse N3 | 8.55 / 8.55 / 8.50 | 8.57 / 8.57 / 8.50 | 9.69 / 9.69 / 9.50 | 9.10 / 9.10 / 9.00 |

### Rows from SHAKE128, cycles a vector round: this run / main run / bound at these rates

| CPU | squeeze2 | squeeze3 | squeeze4 |
|---|---|---|---|
| Graviton 4 | 64.5 / 64.4 / 64.0 | 33.6 / 33.5 / 31.0 | 57.0 / 56.9 / 39.8 |
| Graviton 3 | 64.7 / 64.7 / 64.0 | 33.8 / 33.8 / 31.0 | 59.2 / 59.2 / 39.8 |
| Graviton 2 |  |  | 96.1 / 96.1 / 79.6 |
| Neoverse N3 | 34.5 / 34.5 / 33.0 | 57.4 / 57.4 / 55.5 | 85.8 / 85.7 / 79.5 |

### Scalar permutation, cycles: this run / main run / 24 × 101 at the rate of scalar `EOR`; s2n-bignum: main run / 24 × 104

| CPU | keccak_f1600_x1_scalar | keccak_f1600 |
|---|---|---|
| Graviton 4 | 620 / 620 / 510 | 666 / 526 |
| Graviton 3 | 659 / 659 / 607 | 723 / 625 |
| Graviton 2 | 862 / 862 / 809 | 929 / 833 |
| Neoverse N3 | 956 / 956 / 607 | 972 / 625 |

### Cycles that a permutation inside a tile adds, this run

| CPU | sa_mla/2 | as_mla/2 | sa_dot/2 | as_dot/1 |
|---|---|---|---|---|
| Graviton 4 | 142 | 145 | -12 | 22 |
| Graviton 3 | 157 | 174 | 26 | 62 |
| Graviton 2 | 193 | 140 | 130 | 144 |
| Neoverse N3 | 76 | 53 | 22 | 4 |

## Instruction counts

Read from the assembly in `../../code/src`.

### x86-64 loops

| Code | Covers | Instructions | Registers, vector / general | By name |
|---|---|---|---|---|
| `aes_as_vnni` | a step, 8 × 8 entries | 43 | 32 / 2 | 16 vpdpwssd, 14 vaesenc, 9 vbroadcasti32x4, 2 vaesenclast, 2 vpxorq |
| `aes_sa_vnni` | a step, 2 × 32 entries | 46 | 32 / 2 | 16 vpdpwssd, 14 vaesenc, 8 vpbroadcastd, 2 vaesenclast, 2 vbroadcasti32x4, 2 vpxorq, 1 vpunpckhwd, 1 vpunpcklwd |
| `aes_as_wino` | a step, 8 × 8 entries | 62 | 31 / 2 | 16 vpaddw, 16 vpbroadcastq, 14 vaesenc, 9 vpdpwssd, 2 vaesenclast, 2 vpxorq, 1 vbroadcasti32x4, 1 vpunpckhqdq, 1 vpunpcklqdq |
| `aes_sa_wino` | a step, 4 × 16 entries | 63 | 31 / 2 | 16 vpaddw, 16 vpbroadcastd, 14 vaesenc, 9 vpdpwssd, 2 vaesenclast, 2 vmovdqu64, 2 vpermi2w, 2 vpxorq |
| `aes_as_vl` | a step, 4 × 8 entries | 43 | 32 / 2 | 16 vpdpwssd, 14 vaesenc, 9 vbroadcasti32x4, 2 vaesenclast, 2 vpxorq |
| `aes_sa_vl` | a step, 4 × 16 entries | 92 | 32 / 2 | 32 vpdpwssd, 28 vaesenc, 16 vpbroadcastd, 4 vaesenclast, 4 vbroadcasti32x4, 4 vpxorq, 2 vpunpckhwd, 2 vpunpcklwd |
| `aes_*_vaes` | a step, 4 × 16 entries, AES only | 41 | 16 / 2 | 28 vaesenc, 5 vmovdqu, 4 vaesenclast, 4 vpxor |
| `aes_*_aesni` | a step, 4 × 8 entries, AES only | 41 | 16 / 2 | 28 vaesenc, 5 vmovdqu, 4 vaesenclast, 4 vpxor |
| `aes_*` | a round of the interleaved Keccak | 185 | 0 / 12 | 76 xor, 55 mov, 29 rorx, 25 andn |
| `sponge2` | a round | 86 | 30 / 2 | 35 vpternlogq, 10 vprolq, 10 vprolvq, 8 vpunpcklqdq, 6 vmovdqa64, 6 vpunpckhqdq, 6 vpxorq, 5 vpshufd |
| `shake_rows8` | a round | 110 | 32 / 2 | 35 vpternlogq, 31 vpxorq, 29 vprolq, 14 vmovdqa64, 1 vpbroadcastq |
| `shake_rows4_avx2` | a round | 210 | 16 / 3 | 81 vpxor, 27 vpsllq, 27 vpsrlq, 25 vmovdqu, 25 vpandn, 22 vpor, 2 vpshufb, 1 vpbroadcastq |
| `keccak_f1600_x1_avx512` | a round | 136 | 32 / 1 | 35 vpternlogq, 30 vpxorq, 29 vprolq, 27 vmovdqa64, 13 vmovdqa, 1 vmovq, 1 vpxor |
| `keccak_f1600_x1_scalar` | a round | 163 | 0 / 15 | 76 xor, 33 mov, 29 rorx, 25 andn |
| `keccak_f1600_x2_avx2` | a round | 169 | 16 / 4 | 56 vpxor, 25 vmovdqu, 15 vpandn, 14 vpor, 10 vinserti128, 10 vpsllvq, 10 vpsrlvq, 9 vpsllq, 9 vpsrlq, 5 vpblendd, 5 vperm2i128, 1 vpbroadcastq |
| `sample` | 16 words | 32 | 16 / 2 | 12 vpcmpgtw, 11 vpaddw, 2 vmovdqu, 1 add, 1 cmp, 1 vpsllw, 1 vpsraw, 1 vpsrlw, 1 vpsubw, 1 vpxor |

### aarch64 loops

| Code | Covers | Instructions | Registers, vector / general | By name |
|---|---|---|---|---|
| `sa_mla` | 8 blocks | 215 | 32 / 2 | 64 aese, 64 mla, 56 aesmc, 21 ldr, 8 eor, 1 add, 1 cmp |
| `as_mla` | 8 blocks | 216 | 32 / 2 | 64 aese, 64 mla, 56 aesmc, 22 ldr, 8 eor, 1 add, 1 cmp |
| `sa_dot` | 4 blocks, high bytes | 97 | 32 / 2 | 32 aese, 28 aesmc, 16 sdot, 4 eor, 4 trn1, 4 trn2, 3 ldp, 3 ldr, 1 add, 1 cmp, 1 stp |
| `sa_dot` | 8 blocks, low bytes | 38 | 24 / 2 | 32 sdot, 4 ldp, 1 add, 1 cmp |
| `as_dot` | 4 blocks | 115 | 32 / 2 | 32 aese, 32 sdot, 28 aesmc, 13 ldr, 4 eor, 2 uzp1, 2 uzp2, 1 add, 1 cmp |
| `sa_mla` | 8 blocks and a Keccak round | 325 | 32 / 30 | 84 eor, 64 aese, 64 mla, 56 aesmc, 27 ldr, 25 bic, 2 str, 1 add, 1 cmp, 1 ldp |
| `as_mla` | 8 blocks and a Keccak round | 326 | 32 / 30 | 84 eor, 64 aese, 64 mla, 56 aesmc, 28 ldr, 25 bic, 2 str, 1 add, 1 cmp, 1 ldp |
| `sa_dot` | 12 blocks and a Keccak round | 394 | 32 / 30 | 96 aese, 88 eor, 84 aesmc, 48 sdot, 25 bic, 12 ldr, 12 trn1, 12 trn2, 10 ldp, 3 stp, 2 str, 1 add, 1 cmp |
| `as_dot` | 12 blocks and a Keccak round | 448 | 32 / 30 | 96 aese, 96 sdot, 88 eor, 84 aesmc, 42 ldr, 25 bic, 6 uzp1, 6 uzp2, 2 str, 1 add, 1 cmp, 1 ldp |
| `squeeze2` | a round | 69 | 32 / 2 | 25 bcax, 24 xar, 10 eor3, 5 rax1, 2 eor, 2 ldr, 1 dup |
| `squeeze3` | a round | 215 | 32 / 30 | 119 eor, 40 bic, 13 xar, 11 shl, 11 sri, 10 bcax, 5 rax1, 3 eor3, 2 ldr, 1 dup |
| `squeeze4` | a vector round and two scalar rounds | 368 | 32 / 30 | 228 eor, 75 bic, 29 sri, 23 shl, 6 add, 6 ldr, 1 dup |
| `keccak_f1600_x1_scalar` | a round | 103 | 0 / 30 | 76 eor, 25 bic, 2 ldr |
| `keccak_f1600_x1_sha3` | a round | 67 | 32 / 1 | 25 bcax, 24 xar, 10 eor3, 5 rax1, 2 eor, 1 ldp |
| `sample` | 16 words | 57 | 22 / 2 | 26 sub, 24 cmhi, 2 and, 2 eor, 1 ldp, 1 stp, 1 subs |

### Other counts

| | value |
|---|---|
| routines for FrodoKEM / Keccak permutations, x86-64 | 21 / 3 |
| the same, aarch64 | 14 / 2 |
| each of the 10 `aes_*` routines: words in the frame / read back in a pass / in a Keccak block / in a step / places that read | 18 / 13 / 2 / 0 / 21 |
| x86-64 scalar permutation: read back in two rounds / places that read | 1 / 7 |
| x86-64 routines that read no word back | 13 |
| rotation offsets of x2 / x7 in the aarch64 scalar round | 44 / 1 |
| blocks of noise after S′ at the three sizes, encapsulation | 62 / 116 / 159 |
| the same in decapsulation on x86-64 (standard sets), where no fewer blocks are squeezed first than the ciphertext has | 62 / 115 / 159 |
| blocks that fit in `aes_as_aesni` | 100 / 244 / 462 |
| blocks that fit in `aes_as_vaes` | 46 / 122 / 224 |
| blocks that fit in `aes_as_vl` | 100 / 244 / 462 |
| blocks that fit in `aes_as_vnni` | 50 / 122 / 231 |
| blocks that fit in `aes_as_wino` | 50 / 122 / 231 |
| blocks that fit in `aes_sa_aesni` | 100 / 244 / 462 |
| blocks that fit in `aes_sa_vaes` | 46 / 122 / 224 |
| blocks that fit in `aes_sa_vl` | 51 / 122 / 234 |
| blocks that fit in `aes_sa_vnni` | 52 / 125 / 234 |
| blocks that fit in `aes_sa_wino` | 51 / 122 / 234 |
