# Neoverse V2

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Neoverse V2 (AWS Graviton4, one thread per core) on cloud hosts, at 2.8 GHz (2.7 in the sets go and landmarks).

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 379 | 1240 | 1239 | 1576 | – | 579 | 1738 | 381 | 1619 |
| aws-lc | 161.6 | 466 | 469 | 623 | 544 | 244 | 618 | 163.1 | 633 |
| boringssl | 1141 | 1142 | 1143 | 2204 | – | 1223 | 1211 | 1142 | 2284 |
| openssl3 | 1941 | 1940 | 1947 | – | 1561 | 2055 | 1673 | 1949 | 3895 |
| openssl3-nistp | 320 | 644 | 649 | – | 815 | 431 | 924 | 326 | 974 |
| openssl4 | 1951 | 1951 | 1956 | – | 1558 | 2065 | 1668 | 1960 | 3917 |
| openssl4-nistp | 320 | 645 | 650 | – | 816 | 432 | 925 | 326 | 976 |
| rustcrypto | 528 | 2176 | 2177 | – | 2369 | 574 | 2389 | 530 | 2706 |
| rustcrypto-fiat | 430 | 1512 | 1515 | – | 1624 | 548 | 1643 | 432 | 1947 |
| graviola | 456 | – | 475 | – | – | 492 | 902 | 457 | 933 |
| ring | – | – | – | – | – | 1060 | 1910 | – | 1971 |
| small | 30.8 | – | 173.9 | – | – | 42.3 | 198.5 | 32.8 | 208 |
| small-no-routines | 35.3 | – | 201 | – | – | 46.7 | 221 | 36.9 | 238 |
| small-portable | 124.4 | – | 748 | – | – | 139.6 | 826 | 126.1 | 878 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 385 / 407 | 1245 / 1279 | 595 / 656 | 1761 / 1803 |
| aws-lc | 163.2 / 181.7 | 471 / 498 | 246 / 274 | 620 / 638 |
| boringssl | 1143 / 1161 | 1144 / 1165 | 1225 / 1251 | 1214 / 1235 |
| openssl3 | 1949 / 1987 | 1956 / 2000 | 2065 / 2120 | 1683 / 1730 |
| openssl3-nistp | 321 / 346 | 652 / 688 | 437 / 488 | 927 / 967 |
| openssl4 | 1959 / 1997 | 1965 / 2011 | 2075 / 2130 | 1678 / 1727 |
| openssl4-nistp | 322 / 347 | 653 / 687 | 437 / 488 | 928 / 967 |
| rustcrypto | 530 / 544 | 2181 / 2196 | 575 / 598 | 2395 / 2413 |
| rustcrypto-fiat | 431 / 447 | 1516 / 1534 | 549 / 578 | 1646 / 1669 |
| graviola | 457 / 501 | 478 / 587 | 495 / 552 | 905 / 967 |
| ring | – / – | – / – | 1063 / 1109 | 1914 / 1944 |
| small | 33.8 / 45.3* | 176.2 / 189.3 | 45.8 / 61.1* | 202 / 223 |
| small-no-routines | 37.3 / 47.5 | 204 / 218 | 49.3 / 62.9 | 226 / 246 |
| small-portable | 124.2 / 135.4 | 751 / 764 | 138.8 / 154.7 | 833 / 850 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.2* | 60.0 | 60.1 | 60.5* | 60.1 | 59.9* | 60.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 161.8 | 162.1 | 163.2 | 161.8 | 162.1 | 163.3 | 165.1 | 171.3* | 177.8* | 162.2 | 162.5 | 162.9 |
| small | 33.7 | 34.4 | 35.7* | 33.7 | 34.3 | 37.0* | 37.6* | 40.5* | 19.2* | 33.8 | 34.3 | 34.9 |
| small-no-routines | 40.3 | 39.8 | 41.5* | 40.3 | 39.8 | 40.0* | 46.6* | 61.2* | 64.4* | 39.9 | 38.4 | 39.5 |
| small-portable | 125.2 | 125.6 | 126.9* | 125.1 | 125.7 | 126.2 | 128.5* | 136.7* | 130.7* | 125.6 | 126.0 | 126.3 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.5* | 60.0 | 60.0 | 60.7* | 60.1 | 60.1* | 59.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 470 | 470 | 471 | 470 | 470 | 470 | 472 | 468* | 442* | 470 | 470 | 471 |
| small | 177.7 | 178.8 | 179.3 | 177.7 | 178.6 | 179.7 | 182.1 | 193.1* | 208* | 178.0 | 179.9 | 180.1 |
| small-no-routines | 204 | 205 | 206 | 204 | 205 | 206 | 208 | 217* | 236* | 205 | 206 | 206 |
| small-portable | 749 | 749 | 751 | 749 | 749 | 751 | 753 | 758 | 772* | 750 | 750 | 751 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.4* | 60.0 | 60.0 | 60.2* | 60.1 | 59.8* | 62.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 634 | 634 | 636 | 634 | 634 | 635 | 642 | 652* | 658* | 634 | 635 | 635 |
| small | 211 | 212 | 213 | 211 | 212 | 214* | 224 | 251* | 265* | 212 | 212 | 212 |
| small-no-routines | 243 | 244 | 245 | 243 | 244 | 245 | 253 | 272* | 284* | 243 | 244 | 245 |
| small-portable | 876 | 876 | 878 | 876 | 876 | 878 | 885 | 899 | 906* | 878 | 878 | 878 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.0* | 59.9 | 59.9 | 60.5* | 60.1 | 60.0* | 67.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 244 | 245 | 248 | 244 | 245 | 246 | 248 | 248* | 243* | 245 | 245 | 246 |
| small | 45.4 | 46.5 | 48.8* | 45.4 | 46.5 | 49.4* | 51.7* | 72.6* | ? | 45.1 | 46.3 | 46.9 |
| small-no-routines | 51.4 | 51.2 | 52.4* | 51.3 | 51.3 | 52.2* | 58.0* | 73.3* | ? | 52.0 | 51.2 | 52.0 |
| small-portable | 139.8 | 140.2 | 140.6 | 139.8 | 140.2 | 141.9 | 146.2* | 154.2* | 175.8* | 140.1 | 140.9 | 141.3 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 926 | 3149 | 3156 | 3941 | – | 1389 | 4383 | 922 | 4089 |
| aws-lc | 271 | 737 | 740 | 1001 | 835 | 503 | 1065 | 272 | 1013 |
| boringssl | 2988 | 2986 | 2991 | 5752 | – | 3221 | 3235 | 2992 | 5980 |
| openssl3 | 4856 | 4854 | 4865 | – | 3696 | 5179 | 4012 | 4866 | 9728 |
| openssl3-nistp | 366 | 714 | 718 | – | 933 | 683 | 1244 | 372 | 1090 |
| openssl4 | 4878 | 4877 | 4888 | – | 3694 | 5201 | 4009 | 4889 | 9774 |
| openssl4-nistp | 366 | 714 | 718 | – | 933 | 682 | 1244 | 371 | 1091 |
| rustcrypto | 454 | 1717 | 1719 | – | 1833 | 532 | 1874 | 455 | 2364 |
| small | 50.6 | – | 282 | – | – | 64.1 | 314 | 52.0 | 335 |
| small-no-routines | 55.8 | – | 282 | – | – | 69.2 | 314 | 57.5 | 340 |
| small-portable | 121.9 | – | 570 | – | – | 142.0 | 630 | 124.0 | 694 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 967 / 1002 | 3175 / 3206 | 1480 / 1540 | 4481 / 4531 |
| aws-lc | 273 / 292 | 742 / 764 | 506 / 536 | 1068 / 1091 |
| boringssl | 2995 / 3009 | 2995 / 3019 | 3226 / 3252 | 3242 / 3260 |
| openssl3 | 4869 / 4906 | 4878 / 4924 | 5190 / 5250 | 4026 / 4072 |
| openssl3-nistp | 359 / 391 | 722 / 756 | 689 / 741 | 1248 / 1288 |
| openssl4 | 4890 / 4927 | 4901 / 4949 | 5213 / 5270 | 4022 / 4072 |
| openssl4-nistp | 359 / 392 | 722 / 756 | 688 / 740 | 1249 / 1288 |
| rustcrypto | 456 / 479 | 1723 / 1744 | 536 / 568 | 1877 / 1901 |
| small | 53.1 / 65.9* | 284 / 297 | 67.5 / 83.9* | 320 / 343 |
| small-no-routines | 57.9 / 67.0 | 284 / 297 | 72.2 / 85.0 | 320 / 343 |
| small-portable | 121.0 / 133.3 | 572 / 586 | 140.5 / 158.4 | 636 / 655 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.1 | 60.0* | 60.0 | 60.1 | 61.6* | 60.1 | 59.6* | 57.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 271 | 272 | 274 | 271 | 271 | 273 | 276 | 280* | 297* | 271 | 272 | 272 |
| small | 54.0 | 54.2 | 56.2* | 54.0 | 54.3 | 55.9* | 61.4* | 75.2* | 71.7* | 55.0 | 54.7 | 54.8 |
| small-no-routines | 60.0 | 60.4 | 61.6* | 60.1 | 60.5 | 61.7* | 66.2* | 80.4* | 73.2* | 58.4 | 60.8 | 61.3 |
| small-portable | 122.7 | 122.9 | 124.1 | 122.6 | 122.9 | 124.1* | 128.9* | 137.9* | 144.8* | 122.6 | 123.7 | 124.3 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.2* | 60.0 | 60.0 | 60.0* | 60.1 | 59.5* | 62.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 740 | 740 | 742 | 740 | 740 | 741 | 744 | 748* | 758* | 741 | 741 | 742 |
| small | 285 | 285 | 287 | 285 | 285 | 287 | 289 | 297* | 307* | 285 | 285 | 286 |
| small-no-routines | 285 | 285 | 286 | 285 | 285 | 286 | 290 | 297* | 310* | 285 | 285 | 286 |
| small-portable | 571 | 571 | 573 | 571 | 571 | 572 | 575 | 585* | 590* | 572 | 572 | 572 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.5* | 60.0 | 60.1 | 60.6* | 60.1 | 59.9* | 61.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1013 | 1014 | 1015 | 1013 | 1014 | 1017 | 1024 | 1036* | 1047* | 1016 | 1015 | 1015 |
| small | 339 | 339 | 341 | 339 | 339 | 342 | 353 | 379* | 411* | 340 | 340 | 340 |
| small-no-routines | 344 | 345 | 347 | 344 | 345 | 346 | 354 | 369* | 372* | 344 | 346 | 346 |
| small-portable | 695 | 696 | 698 | 695 | 696 | 698 | 706 | 724* | 748* | 697 | 697 | 698 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.0* | 60.0 | 59.8 | 60.6* | 60.1 | 59.3* | 61.0* | 60.0 | 60.0 | 60.0 |
| aws-lc | 504 | 505 | 506 | 504 | 505 | 507 | 511 | 522* | 543* | 505 | 505 | 506 |
| small | 66.9 | 68.5 | 70.7* | 66.9 | 68.5 | 70.8* | 76.3* | 84.8* | 73.6* | 69.1 | 68.4 | 69.3 |
| small-no-routines | 73.5 | 74.7 | 74.5* | 73.5 | 74.5 | 75.4* | 81.2* | 87.2* | 86.4* | 73.1 | 75.0 | 75.5 |
| small-portable | 143.2 | 143.1 | 145.7* | 143.3 | 142.9 | 145.3* | 149.2* | 156.2* | 181.7* | 143.5 | 142.5 | 143.7 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 45.6 | 35.1 | 71.0 | 55.6 |
| small-no-routines | 45.6 | 35.1 | 71.1 | 55.6 |
| small-portable | 169.1 | 123.8 | 137.3 | 121.6 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 111.6 | 108.4 | 5570 | 136.4 | 94.3 | 8314 |
| fiat-crypto | 178.6 | 172.1 | – | 147.1 | 97.0 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 26.0 | 136.0 | 46.0 | 151.1 | 21.4 | 76.9 | 23.0 | 111.2 |
| boringssl | 70.5 | 204 | 89.5 | 207 | – | – | – | – |
| openssl3 | 32.5 | 139.7 | 56.0 | 178.1 | – | – | – | – |
| rustcrypto | 186.3 | 715 | 211 | 786 | – | – | – | – |
| graviola | 33.0 | 138.7 | 44.9 | 155.3 | – | – | – | – |
| ring | – | – | 53.5 | 160.7 | – | – | – | – |
