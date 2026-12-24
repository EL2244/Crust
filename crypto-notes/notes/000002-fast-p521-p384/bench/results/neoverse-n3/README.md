# Neoverse N3

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Neoverse N3 (one thread per core), a bare-metal cloud host, at 3.4 GHz.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 432 | 1415 | 1440 | 1843 | – | 663 | 1988 | 434 | 1848 |
| aws-lc | 196.9 | 565 | 568 | 757 | 659 | 301 | 756 | 198.7 | 767 |
| boringssl | 1411 | 1410 | 1412 | 2725 | – | 1515 | 1497 | 1411 | 2823 |
| openssl3 | 2371 | 2371 | 2381 | – | 1909 | 2514 | 2052 | 2382 | 4761 |
| openssl3-nistp | 354 | 716 | 722 | – | 909 | 493 | 1045 | 361 | 1083 |
| openssl4 | 2381 | 2382 | 2392 | – | 1919 | 2524 | 2061 | 2392 | 4781 |
| openssl4-nistp | 354 | 717 | 722 | – | 910 | 493 | 1045 | 361 | 1083 |
| rustcrypto | 603 | 2447 | 2449 | – | 2670 | 652 | 2691 | 605 | 3053 |
| rustcrypto-fiat | 508 | 1762 | 1763 | – | 1894 | 647 | 1915 | 510 | 2275 |
| graviola | 576 | – | 600 | – | – | 617 | 1130 | 577 | 1177 |
| ring | – | – | – | – | – | 1286 | 2309 | – | 2382 |
| small | 45.7 | – | 269 | – | – | 57.7 | 301 | 46.9 | 317 |
| small-no-routines | 52.7 | – | 269 | – | – | 64.1 | 301 | 54.1 | 323 |
| small-portable | 144.8 | – | 847 | – | – | 160.4 | 937 | 146.3 | 994 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 449 / 477 | 1443 / 1489 | 691 / 789 | 2017 / 2085 |
| aws-lc | 201 / 249 | 570 / 644 | 306 / 373 | 757 / 797 |
| boringssl | 1412 / 1442 | 1413 / 1446 | 1516 / 1562 | 1500 / 1532 |
| openssl3 | 2380 / 2450 | 2387 / 2471 | 2522 / 2629 | 2059 / 2152 |
| openssl3-nistp | 356 / 400 | 724 / 790 | 497 / 597 | 1047 / 1118 |
| openssl4 | 2389 / 2459 | 2397 / 2481 | 2532 / 2637 | 2069 / 2162 |
| openssl4-nistp | 356 / 401 | 726 / 792 | 498 / 598 | 1048 / 1118 |
| rustcrypto | 613 / 645 | 2453 / 2484 | 662 / 716 | 2695 / 2734 |
| rustcrypto-fiat | 518 / 555 | 1765 / 1804 | 657 / 727 | 1918 / 1968 |
| graviola | 577 / 699 | 604 / 904 | 620 / 771 | 1131 / 1295 |
| ring | – / – | – / – | 1288 / 1365 | 2312 / 2364 |
| small | 48.1* / 76.8 | 271 / 299 | 60.6 / 98.6 | 304 / 343 |
| small-no-routines | 55.2 / 75.3 | 271 / 299 | 66.8 / 95.9 | 305 / 343 |
| small-portable | 146.5 / 167.7 | 850 / 875 | 162.2 / 194.2 | 939 / 972 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.3* | 59.9 | 60.0 | 60.0* | 60.1 | 60.1 | 61.4* | 60.0 | 60.0 | 60.0 |
| aws-lc | 197.1 | 197.5 | 198.0 | 197.0 | 197.4 | 198.4 | 202* | 206* | 218* | 197.3 | 197.4* | 198.0 |
| small | 46.0 | 46.3 | 47.1* | 45.9 | 46.4 | 47.8* | 51.1* | 61.2* | 68.4* | 46.0 | 46.2* | 46.3 |
| small-no-routines | 52.8 | 53.1 | 54.1* | 52.8 | 53.3 | 54.1* | 56.1* | 61.9* | 72.5* | 52.9 | 53.1* | 53.2* |
| small-portable | 145.2 | 145.4 | 146.3 | 145.1 | 145.5 | 147.4 | 149.4* | 153.0* | 155.4* | 145.3 | 145.3 | 145.5 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1 | 60.3* | 59.9 | 60.0 | 59.9* | 60.1 | 60.1* | 61.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 568 | 569 | 570 | 568 | 569 | 569 | 573 | 576* | 579* | 569 | 569 | 569* |
| small | 269 | 269 | 271* | 269 | 269 | 271 | 276 | 287* | 295* | 269 | 270 | 270* |
| small-no-routines | 269 | 269 | 272 | 269 | 270 | 270 | 276* | 283* | 285* | 269 | 270 | 270* |
| small-portable | 848 | 848 | 849 | 848 | 848 | 849 | 855 | 861 | 862* | 848 | 848 | 849 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.9* | 59.9 | 59.9 | 60.4* | 60.1 | 60.0* | 56.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 768 | 768 | 769 | 767 | 768 | 770 | 779 | 796* | 807* | 768 | 768 | 769 |
| small | 317 | 318 | 319 | 317 | 318 | 319 | 337* | 365* | 372* | 318 | 318 | 319 |
| small-no-routines | 324 | 324 | 326 | 324 | 324 | 325 | 334* | 348* | 366* | 324 | 324 | 325 |
| small-portable | 995 | 995 | 997 | 995 | 995 | 997 | 1008 | 1013 | 1020* | 996 | 996 | 997 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.7* | 59.9 | 59.9 | 60.3* | 60.0 | 59.9* | 59.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 302 | 303 | 304 | 302 | 303 | 304 | 309* | 318* | 330* | 303 | 303 | 304 |
| small | 58.0 | 58.6 | 59.9* | 57.9 | 58.6 | 59.9* | 69.4* | 80.8* | 87.7* | 58.3 | 58.6 | 59.3 |
| small-no-routines | 64.3 | 64.8 | 65.9* | 64.2 | 64.9 | 66.0* | 67.6* | 74.7* | 87.4* | 64.5 | 65.0 | 65.8 |
| small-portable | 160.8 | 161.3 | 162.1 | 160.7 | 161.3 | 162.6 | 166.0* | 169.5* | 174.6* | 160.9 | 161.3 | 162.0 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1041 | 3587 | 3617 | 4468 | – | 1547 | 4999 | 1058 | 4689 |
| aws-lc | 372 | 1154 | 1158 | 1520 | 1279 | 670 | 1574 | 374 | 1532 |
| boringssl | 3782 | 3782 | 3786 | 7270 | – | 4078 | 4104 | 3784 | 7568 |
| openssl3 | 6092 | 6090 | 6102 | – | 4598 | 6498 | 5003 | 6102 | 12209 |
| openssl3-nistp | 429 | 838 | 844 | – | 1094 | 831 | 1490 | 435 | 1279 |
| openssl4 | 6112 | 6114 | 6123 | – | 4614 | 6520 | 5017 | 6124 | 12246 |
| openssl4-nistp | 429 | 838 | 844 | – | 1093 | 831 | 1491 | 435 | 1279 |
| rustcrypto | 499 | 1890 | 1892 | – | 2016 | 581 | 2061 | 502 | 2570 |
| small | 62.5 | – | 344 | – | – | 78.4 | 398 | 65.0 | 410 |
| small-no-routines | 90.2 | – | 412 | – | – | 105.1 | 469 | 92.3 | 505 |
| small-portable | 145.2 | – | 642 | – | – | 166.9 | 710 | 147.0 | 790 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1074 / 1107 | 3617 / 3684 | 1592 / 1694 | 5046 / 5133 |
| aws-lc | 382 / 430 | 1159 / 1213 | 680 / 749 | 1577 / 1625 |
| boringssl | 3788 / 3822 | 3790 / 3827 | 4084 / 4133 | 4106 / 4140 |
| openssl3 | 6102 / 6182 | 6111 / 6204 | 6508 / 6623 | 5013 / 5110 |
| openssl3-nistp | 430 / 475 | 847 / 910 | 836 / 938 | 1494 / 1566 |
| openssl4 | 6121 / 6200 | 6134 / 6228 | 6529 / 6641 | 5025 / 5125 |
| openssl4-nistp | 430 / 477 | 847 / 911 | 836 / 940 | 1494 / 1567 |
| rustcrypto | 514 / 555 | 1895 / 1938 | 598 / 665 | 2065 / 2117 |
| small | 67.3* / 93.0 | 346 / 374 | 83.4 / 119.3 | 403 / 445 |
| small-no-routines | 92.8 / 112.4 | 415 / 443 | 107.9 / 137.2 | 474 / 519 |
| small-portable | 147.8 / 167.9 | 645 / 670 | 170.0 / 200 | 714 / 750 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9* | 60.4* | 59.9 | 60.0 | 60.3* | 60.1 | 60.1 | 61.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 373 | 373 | 374 | 373 | 373 | 376 | 378 | 387* | 387* | 373 | 373* | 373* |
| small | 63.2 | 63.8 | 64.5* | 63.0 | 63.4 | 65.7* | 73.0* | 79.1* | 89.1* | 63.3 | 63.3* | 63.6* |
| small-no-routines | 90.7 | 91.1* | 92.1 | 90.6 | 91.1 | 93.0* | 99.2* | 108.4* | 118.1* | 90.7 | 90.8* | 90.9* |
| small-portable | 145.5 | 145.8 | 146.3* | 145.4 | 145.7 | 148.2 | 150.6* | 155.0* | 155.4* | 145.5 | 145.5 | 145.6* |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 59.7* | 59.9 | 59.9 | 59.9 | 60.1 | 60.2 | 62.0* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1158 | 1158 | 1159 | 1158 | 1158 | 1160 | 1163 | 1171 | 1176 | 1160 | 1159 | 1160 |
| small | 344 | 345 | 347* | 344 | 345 | 345 | 352* | 363* | 370* | 345 | 345 | 345* |
| small-no-routines | 413 | 413 | 414 | 413 | 413 | 414 | 420 | 432* | 438* | 413 | 413 | 413* |
| small-portable | 643 | 643 | 643 | 643 | 643 | 645 | 648 | 657 | 661* | 643 | 643 | 644* |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.3* | 59.9 | 60.0 | 59.9* | 60.0 | 60.0* | 57.4* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1533 | 1534 | 1535 | 1533 | 1533 | 1537 | 1546 | 1565 | 1574* | 1537 | 1537 | 1539 |
| small | 410 | 410 | 414 | 410 | 410 | 412 | 429* | 442* | 465* | 411 | 411 | 412 |
| small-no-routines | 505 | 506 | 507 | 505 | 506 | 508 | 522* | 536* | 560* | 506 | 506 | 507 |
| small-portable | 791 | 791 | 793 | 791 | 791 | 794 | 808 | 816* | 826* | 791 | 792 | 793 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.0* | 59.9 | 60.0 | 59.8* | 60.1 | 60.1* | 60.2* | 60.0 | 60.0 | 60.0 |
| aws-lc | 671 | 671 | 674 | 670 | 671 | 673 | 679 | 701* | 709* | 671 | 672 | 672 |
| small | 79.1 | 79.5 | 80.8* | 79.1 | 79.5 | 80.6* | 90.6* | 98.3* | 102.6* | 79.5 | 79.7 | 80.3 |
| small-no-routines | 105.7 | 106.2 | 107.4* | 105.7 | 106.2 | 107.6* | 117.1* | 126.8* | 146.2* | 106.1 | 106.4 | 107.3 |
| small-portable | 167.2 | 167.6 | 169.6* | 167.2 | 167.7 | 169.5 | 178.2* | 182.0* | 197.2* | 167.5 | 167.9 | 168.7 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 69.8 | 52.7 | 119.2 | 90.1 |
| small-no-routines | 69.8 | 52.7 | 119.2 | 90.1 |
| small-portable | 193.2 | 144.2 | 152.8 | 144.7 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 148.4 | 111.3 | 6379 | 215 | 151.3 | 9609 |
| fiat-crypto | 202 | 188.4 | – | 174.3* | 108.2 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 31.8 | 179.3 | 51.1 | 179.0 | 33.2 | 105.0 | 34.9 | 186.8 |
| boringssl | 69.3 | 234 | 88.4 | 247 | – | – | – | – |
| openssl3 | 38.8 | 165.1 | 64.4 | 209 | – | – | – | – |
| rustcrypto | 205 | 789 | 230 | 862 | – | – | – | – |
| graviola | 43.6 | 163.3 | 54.6 | 180.3 | – | – | – | – |
| ring | – | – | 59.4 | 189.1 | – | – | – | – |
