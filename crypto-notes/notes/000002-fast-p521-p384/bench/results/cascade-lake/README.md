# Cascade Lake

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Intel Xeon Platinum 8259CL (Cascade Lake), a bare-metal cloud host. Scalar code ran at 3.1 GHz, and the backend avx2 at 2.7.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 595 | 1997 | 2010 | 2514 | – | 932 | 2802 | 598 | 2611 |
| aws-lc | 198.5 | 548 | 553 | 740 | 632 | 338 | 760 | 201 | 753 |
| boringssl | 1767 | 1767 | 1772 | 3408 | – | 1903 | 1875 | 1770 | 3537 |
| openssl3 | 3031 | 3034 | 3051 | – | 2518 | 3189 | 2662 | 3045 | 6101 |
| openssl3-nistp | 615 | 1253 | 1262 | – | 1579 | 762 | 1719 | 624 | 1887 |
| openssl4 | 3098 | 3097 | 3113 | – | 2555 | 3250 | 2698 | 3110 | 6234 |
| openssl4-nistp | 615 | 1253 | 1261 | – | 1579 | 762 | 1719 | 623 | 1887 |
| rustcrypto | 661 | 2611 | 2614 | – | 2847 | 734 | 2875 | 663 | 3276 |
| rustcrypto-fiat | 665 | 2218 | 2220 | – | 2385 | 888 | 2418 | 668 | 2887 |
| graviola | 536 | – | 559 | – | – | 585 | 1063 | 538 | 1097 |
| ring | – | – | – | – | – | 1646 | 2964 | – | 3054 |
| small | 53.1 | – | 264 | – | – | 79.6 | 302 | 55.5 | 319 |
| small-no-routines | 65.4 | – | 345 | – | – | 91.5 | 383 | 67.6 | 413 |
| small-avx2 | 65.9 (75.7) | – | 357 (411) | – | – | 90.9 (104.5) | 397 (456) | 68.1 (78.2) | 425 (489) |
| small-portable | 109.0 | – | 561 | – | – | 138.0 | 619 | 111.5 | 673 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 614 / 636 | 2024 / 2057 | 968 / 1078 | 2833 / 2876 |
| aws-lc | 205 / 233* | 560 / 589 | 350 / 393* | 765 / 784 |
| boringssl | 1770 / 1788 | 1778 / 1797 | 1918 / 1945 | 1885 / 1906 |
| openssl3 | 3058 / 3113 | 3082 / 3137 | 3234 / 3313 | 2690 / 2749 |
| openssl3-nistp | 623 / 648 | 1273 / 1308 | 787 / 855* | 1731 / 1767 |
| openssl4 | 3138 / 3194 | 3160 / 3222 | 3303 / 3386 | 2728 / 2793 |
| openssl4-nistp | 623 / 645 | 1273 / 1305 | 787 / 858 | 1732 / 1768 |
| rustcrypto | 666 / 695 | 2621 / 2636 | 743 / 784 | 2888 / 2906 |
| rustcrypto-fiat | 672 / 707* | 2230 / 2248 | 898 / 950* | 2430 / 2450 |
| graviola | 543* / 600* | 577* / 712* | 599* / 667* | 1073* / 1143* |
| ring | – / – | – / – | 1662 / 1698 | 2977 / 2997 |
| small | 62.3 / 76.1* | 277 / 288 | 91.3 / 113.8* | 314 / 333 |
| small-no-routines | 72.6 / 92.5* | 354 / 362 | 100.9 / 126.9* | 389 / 399 |
| small-avx2 | 73.7 (84.7) / 84.9* (97.6) | 367 (422) / 376 (431) | 100.9 (116.0) / 118.1* (135.7) | 404 (465) / 414 (476) |
| small-portable | 116.1* / 134.5* | 572 / 585 | 146.8* / 171.9* | 625 / 640 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1 | 61.5* | 59.9 | 59.8 | 58.3* | 59.9 | 59.8 | 66.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 199.0 | 198.9 | 206* | 198.8 | 199.2 | 202* | 199.6 | 199.9 | 212* | 201 | 201 | 206 |
| small | 53.4 | 53.7 | 53.9* | 53.4 | 53.4 | 54.5* | 53.7* | 54.6* | ? | 54.6 | 54.9 | 55.5 |
| small-no-routines | 65.8 | 66.0 | 67.8* | 65.7 | 66.1 | 71.9* | 69.1* | 71.9* | ? | 66.8 | 67.0 | 68.2 |
| small-avx2 | 92.8 | 217 | 465 | 92.7 | 217 | 411 | 93.5* | 219 | 465* | 77.5 | 77.5 | 131.9* |
| small-portable | 109.6 | 110.0 | 117.0* | 109.6 | 110.0 | 113.1* | 111.2* | 111.8* | ? | 111.4 | 111.7 | 114.5 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 61.5* | 59.9 | 59.7 | 64.3* | 59.8 | 59.7 | 60.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 553 | 553 | 557 | 552 | 553 | 557 | 554 | 555 | 558* | 556 | 556 | 553 |
| small | 264 | 265 | 266 | 264 | 265 | 268* | 266 | 268* | 277* | 265 | 267 | 270 |
| small-no-routines | 345 | 346 | 351* | 345 | 346 | 348* | 347 | 347 | 353* | 346 | 347 | 350 |
| small-avx2 | 430 | 554 | 824 | 430 | 554 | 764* | 431 | 556 | 828* | 414 | 415 | 516 |
| small-portable | 562 | 563 | 573 | 562 | 564 | 569* | 564 | 565 | 576* | 563 | 563 | 566 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 60.3* | 59.9 | 60.0 | 57.3* | 59.9 | 59.9* | 62.0* | 60.0 | 60.0 | 60.0 |
| aws-lc | 754 | 754 | 767 | 754 | 754 | 758 | 759 | 757* | 775* | 758 | 758 | 763 |
| small | 319 | 320 | 323* | 320 | 320 | 328* | 326* | 328* | 338* | 321 | 324 | 328 |
| small-no-routines | 414 | 414 | 419* | 414 | 414 | 418* | 422* | 423* | 445* | 415 | 417 | 423 |
| small-avx2 | 508 | 632 | 893 | 508 | 633 | 837 | 512* | 638* | 915* | 493 | 493 | 590 |
| small-portable | 675 | 676 | 683 | 675 | 677 | 683 | 683 | 684* | 697* | 677 | 677 | 684 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 60.8* | 59.9 | 59.9 | 59.8* | 59.9 | 60.2* | 60.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 338 | 339 | 347* | 338 | 339 | 344* | 341 | 342 | 357* | 341 | 341 | 349 |
| small | 80.2 | 80.6 | 93.3* | 80.2 | 80.6 | 83.0* | 82.2* | 82.4* | 95.2* | 82.1 | 82.5 | 96.4 |
| small-no-routines | 92.1 | 92.5 | 105.9* | 92.0 | 92.7 | 94.5* | 97.3* | 100.7* | 122.8* | 93.9 | 94.2 | 109.1 |
| small-avx2 | 121.9 | 246 | 487* | 122.0 | 246 | 437* | 123.9* | 252* | 499* | 107.5 | 107.7 | 166.0* |
| small-portable | 138.8 | 139.4 | 154.5 | 138.8 | 139.4 | 141.9* | 142.3* | 143.3* | 160.0* | 140.6 | 141.1 | 156.6 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1751 | 6278 | 6285 | 7783 | – | 2585 | 8509 | 1750 | 8045 |
| aws-lc | 295 | 763 | 767 | 1049 | 893 | 669 | 1260 | 298 | 1064 |
| boringssl | 4478 | 4481 | 4488 | 8612 | – | 4832 | 4845 | 4481 | 8965 |
| openssl3 | 7166 | 7171 | 7191 | – | 5557 | 7592 | 5974 | 7189 | 14381 |
| openssl3-nistp | 551 | 1106 | 1114 | – | 1425 | 965 | 1827 | 561 | 1674 |
| openssl4 | 7234 | 7233 | 7259 | – | 5620 | 7656 | 6038 | 7253 | 14505 |
| openssl4-nistp | 552 | 1106 | 1114 | – | 1425 | 964 | 1826 | 561 | 1675 |
| rustcrypto | 711 | 2639 | 2641 | – | 2828 | 823 | 2881 | 714 | 3689* |
| small | 101.9 | – | 453 | – | – | 133.5 | 524 | 104.9 | 557 |
| small-no-routines | 101.9 | – | 532 | – | – | 133.6 | 595 | 104.9 | 637 |
| small-avx2 | 79.4 (91.2) | – | 462 (531) | – | – | 110.8 (127.3) | 504 (579) | 82.4 (94.7) | 546 (627) |
| small-portable | 183.1 | – | 869 | – | – | 219 | 959 | 186.0 | 1055 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1778 / 1805 | 6303 / 6349 | 2631 / 2695 | 8550 / 8593 |
| aws-lc | 303 / 338* | 774 / 797 | 682 / 734* | 1267 / 1295 |
| boringssl | 4496 / 4508 | 4496 / 4515 | 4852 / 4876 | 4855 / 4872 |
| openssl3 | 7200 / 7260 | 7227 / 7296 | 7646 / 7721 | 6014 / 6067 |
| openssl3-nistp | 560 / 584 | 1127 / 1161 | 991 / 1065 | 1843 / 1885 |
| openssl4 | 7290 / 7343 | 7306 / 7376 | 7719 / 7784 | 6072 / 6134 |
| openssl4-nistp | 560 / 583 | 1126 / 1158 | 991 / 1064 | 1845 / 1884 |
| rustcrypto | 725 / 782* | 2649 / 2669 | 840 / 917* | 2893 / 2917 |
| small | 112.3 / 128.2* | 471 / 492 | 146.7 / 170.5* | 540 / 565 |
| small-no-routines | 112.4 / 128.3* | 544 / 552 | 147.1 / 173.4* | 604 / 618 |
| small-avx2 | 89.3 (102.6) / 106.8* (122.7) | 473 (544) / 481 (553) | 123.3 (141.6) / 149.8* (172.1) | 511 (587) / 523 (601) |
| small-portable | 190.6 / 208* | 879 / 892 | 229 / 254* | 966 / 982 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 62.4* | 59.9 | 59.9 | 58.9* | 59.9 | 59.8 | 59.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 296 | 296 | 302* | 296 | 296 | 300* | 296 | 297 | 307* | 298 | 298 | 303 |
| small | 102.3 | 102.4 | 176.8* | 102.3 | 102.8 | 105.7* | 105.0* | 106.9* | 181.7* | 103.3 | 103.4 | 165.6 |
| small-no-routines | 102.2 | 102.7 | 173.5* | 102.3 | 102.4 | 106.7* | 106.5* | 106.8* | 184.9* | 103.2 | 103.2 | 164.5 |
| small-avx2 | 108.1 | 232 | 493* | 108.1 | 232 | 433 | 114.7* | 238* | 502* | 93.1 | 93.2 | 180.0* |
| small-portable | 183.4 | 183.5 | 189.3* | 183.4 | 183.6 | 187.7* | 186.3* | 187.3* | 191.3* | 184.5 | 184.7 | 187.2 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.2* | 59.9 | 59.8 | 61.1* | 59.9 | 59.9* | 55.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 767 | 767 | 768 | 766 | 767 | 771 | 768 | 770 | 775* | 770 | 773 | 775 |
| small | 455 | 455 | 523 | 454 | 455 | 457* | 463 | 464 | 542* | 454 | 455 | 517 |
| small-no-routines | 533 | 533 | 607 | 532 | 534 | 540 | 536 | 537 | 619* | 533 | 533 | 601* |
| small-avx2 | 549 | 674 | 956 | 549 | 674 | 889 | 552 | 677* | 964* | 535 | 535 | 649 |
| small-portable | 870 | 870 | 874 | 869 | 869 | 877 | 871 | 873 | 881* | 870 | 871 | 878 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9* | 60.0 | 61.5* | 59.9 | 59.8 | 60.6* | 59.9 | 60.0* | 60.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1065* | 1065 | 1072 | 1064 | 1064 | 1067 | 1074 | 1072 | 1094* | 1069 | 1072 | 1080 |
| small | 559* | 560 | 635 | 559 | 560 | 569 | 593* | 593* | 672* | 562 | 561 | 629 |
| small-no-routines | 638* | 638 | 721 | 638 | 639 | 643 | 656* | 655* | 733* | 639 | 639 | 707 |
| small-avx2 | 645* | 769 | 1046 | 644 | 769 | 975 | 666* | 789* | 1071* | 630 | 630 | 735 |
| small-portable | 1056* | 1057 | 1066 | 1055 | 1056 | 1065 | 1070 | 1065* | 1085* | 1058 | 1059 | 1066 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 61.8* | 59.8 | 59.9 | 62.6* | 59.9 | 60.2* | 56.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 669 | 669 | 677 | 669 | 669 | 674 | 675 | 676* | 686* | 673 | 673 | 679 |
| small | 134.2 | 134.8 | 197.0* | 134.1 | 134.6 | 139.7* | 138.6* | 139.4* | 205* | 135.6 | 135.9 | 186.5* |
| small-no-routines | 134.4 | 134.9 | 194.5* | 134.2 | 134.7 | 138.1* | 145.2* | 143.5* | 222* | 135.6 | 135.8 | 188.8* |
| small-avx2 | 144.5 | 269 | 521* | 144.6 | 269 | 472* | 148.0* | 277* | 531* | 129.8 | 130.0 | 209 |
| small-portable | 219 | 219 | 234* | 219 | 219 | 223* | 221* | 222* | 240* | 221 | 221 | 235 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 91.9 | 65.3 | 150.9 | 101.8 |
| small-no-routines | 91.9 | 65.3 | 150.9 | 101.8 |
| small-avx2 | 87.3 (100.3) | 65.7 (75.4) | 102.8 (118.1) | 79.3 (91.1) |
| small-portable | 137.2 | 108.5 | 206 | 182.1 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 125.7 | 102.0 | 6952 | 127.8 | 86.4 | 10410 |
| fiat-crypto | 234 | 229 | – | 236 | 148.6 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 33.7 | 164.9 | 58.5 | 197.4 | 27.7 | 85.4 | 31.1 | 134.8 |
| boringssl | 182.8 | 306 | 209 | 296 | – | – | – | – |
| openssl3 | 40.6 | 176.3 | 72.9 | 226 | – | – | – | – |
| rustcrypto | 215 | 787 | 268 | 874 | – | – | – | – |
| graviola | 40.2 | 165.1 | 91.2 | 191.9 | – | – | – | – |
| ring | – | – | 66.2 | 201 | – | – | – | – |
