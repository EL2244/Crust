# Granite Rapids

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Intel Xeon 6975P-C (Granite Rapids), a busy bare-metal cloud host. Scalar code ran at 3.9 GHz, wide vector code mostly at 3.8 or 3.5. At busy times the host lowered the scalar clock, which hides these frequency levels; such measurements are left out, and a lowered clock in back-to-back and cold calls is detected from their time, not from the [clock probe](../../README.md#core-cycles-without-counters) (the file TIMED in the machine's folder tells aggregate.py so).

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 381 | 1312 | 1324 | 1645 | – | 611 | 1838 | 383 | 1712 |
| aws-lc | 165.7 | 457 | 462 | 618 | 541 | 255 | 622 | 167.1 | 629 |
| boringssl | 1165 | 1166 | 1166 | 2253 | – | 1255 | 1236 | 1166 | 2336 |
| openssl3 | 1965 | 1967 | 1975 | – | 1671 | 2082 | 1780 | 1973 | 3941 |
| openssl3-nistp | 433 | 891 | 898 | – | 1122 | 540 | 1224 | 439 | 1336 |
| openssl4 | 1989 | 1993 | 2005 | – | 1683 | 2107 | 1791 | 1999 | 3994 |
| openssl4-nistp | 433 | 893 | 899 | – | 1125 | 541 | 1226 | 439 | 1338 |
| rustcrypto | 411 | 1644 | 1647 | – | 1802 | 459 | 1827 | 416 | 2076 |
| rustcrypto-fiat | 476 | 1636 | 1637 | – | 1764 | 627 | 1786 | 478 | 2121 |
| graviola | 490 | – | 512 | – | – | 536 | 985 | 493 | 1005 |
| ring | – | – | – | – | – | 1067 | 1915 | – | 1975 |
| small | 20.3 | – | 123.4 | – | – | 38.1 | 135.0 | 21.8 | 145.6 |
| small-narrow | 38.9 | – | 195.2 | – | – | 58.6 | 215 | 40.5 | 236 |
| small-no-routines | 23.3 | – | 123.2 | – | – | 40.7 | 134.9 | 24.9 | 148.4 |
| small-no-ifma | 54.3 | – | 304 | – | – | 76.5 | 337 | 56.1 | 360 |
| small-avx2 | 49.2 (54.9) | – | 282 (314) | – | – | 74.9* (77.6) | 309 (345) | 50.9 (56.7) | 332 (371) |
| small-portable | 81.0 | – | 439 | – | – | 105.7 | 481 | 83.2 | 523 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 419* / 492* | 1340 / 1387 | 682* / 808* | 1885 / 1998* |
| aws-lc | 177.3* / 232* | 480 / 544 | 272* / 341* (350) | 632 / 668 |
| boringssl | 1175 / 1203 | 1178 / 1209 | 1269 / 1315 | 1245 / 1276 |
| openssl3 | 1995 / 2059 | 2008 / 2078 | 2114 / 2210 | 1804 / 1887 |
| openssl3-nistp | 444 / 496 | 912 / 975 | 569 / 673* | 1242 / 1327 |
| openssl4 | 2017 / 2081 | 2029 / 2102 | 2140 / 2235 | 1815 / 1903 |
| openssl4-nistp | 445 / 494 | 914 / 972 | 568 / 666 | 1244 / 1326 |
| rustcrypto | 418 / 461* | 1652 / 1700 | 473 / 539* | 1837 / 1884 |
| rustcrypto-fiat | 489 / 546 | 1649 / 1712 | 650 / 749* | 1802 / 1876 |
| graviola | 534 / 703* | 622* / 1041* | 587* / 796* | 1041 / 1271* |
| ring | – / – | – / – | 1086 / 1171 | 1937 / 1993 |
| small | 30.3* / 48.7* | 133.8 / 150.1 | 50.8* / 78.0* | 145.5 / 168.5* |
| small-narrow | 47.4* / 65.5* | 206 / 224 | 69.3* / 96.7* | 226 / 249 |
| small-no-routines | 33.0* / 51.2* | 133.8 / 149.0 | 52.9* / 80.4* (82.6) | 145.5 / 168.0* |
| small-no-ifma | 64.5* / 81.4* | 312 / 323 | 88.4* / 114.9* (118.0) | 345 / 360 |
| small-avx2 | 67.3 (69.1) / 79.0* (81.1) | 296 (330) / 305 (341) | 85.4* (88.7) / 107.8* (112.9) | 323 (360) / 337 (376) |
| small-portable | 90.7* / 114.5* | 450 / 473 | 117.1* / 150.0* (154.1) | 491 / 521 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.6* | 58.0* | 59.8 | 59.3* | 60.8* | 60.1 | 59.2* | 54.3* | 59.9 | 59.9 | 59.9 |
| aws-lc | 167.1 | 169.0 | 180.5* | 166.8 | 168.7 | 173.6* | 167.9* | 168.3* | 188.0* | 167.4 | 168.4 | 170.1* |
| small | 20.7 | 20.6* | ? | 20.6 | 21.3* | 25.0* | 22.4* | 25.4* | ? | 21.0 | 21.3 | 21.9* |
| small-narrow | 39.0 | 39.5 | 43.5* | 39.0 | 39.5* | 44.0* | 39.4* | 41.8* | ? | 39.2 | 40.0 | 42.1* |
| small-no-routines | 23.5 | 24.3* | ? | 23.5 | 24.6* | 31.0* | 24.1* | 25.7* | ? | 23.9 | 24.5* | 25.8* |
| small-no-ifma | 54.6 | 55.2* | 61.2* | 54.6 | 55.0* | 58.6* | 55.5* | 71.8* | ? | 55.0 | 55.8 | 58.2* |
| small-avx2 | 59.0 | 87.1 | 288* | 59.1 | 86.6 | 284* | 60.7* | 89.4* | 295* | 55.8 | 56.6 | 59.2* |
| small-portable | 81.3 | 82.1 | 84.9* | 81.3 | 82.0 | 87.5* | 82.0* | 83.4* | ? | 82.5 | 83.2 | 85.1* |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.5* | 65.9* | 59.8 | 60.1* | 58.4* | 60.1 | 60.0* | 62.3* | 59.9 | 59.9 | 59.9 |
| aws-lc | 464 | 469 | 472* | 464 | 467 | 471* | 469 | 467* | 492* | 465 | 467 | 470 |
| small | 124.5 | 125.6 | 129.8* | 124.2 | 124.9 | 124.6* | 125.3* | 129.3* | 137.8* | 124.8 | 125.5 | 128.8* |
| small-narrow | 195.6 | 196.9 | 201* | 195.8 | 196.3 | 194.4* | 197.3* | 202* | 212* | 196.5 | 197.3 | 201* |
| small-no-routines | 124.2 | 125.1 | 129.2* | 124.4 | 124.6 | 129.2* | 124.8 | 129.2* | 136.5* | 124.3 | 125.4 | 127.9* |
| small-no-ifma | 304 | 305 | 310* | 305 | 305 | 311* | 306 | 305* | 312* | 305 | 306 | 310* |
| small-avx2 | 333 | 346 | 358* | 333 | 345 | 351* | 334 | 348* | 365* | 317 | 323* | 328 |
| small-portable | 441 | 440 | 445* | 441 | 440 | 443* | 443 | 441* | 465* | 441 | 443 | 448 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 59.7* | 59.8 | 60.0 | 57.1* | 60.1 | 60.1* | 58.3* | 59.9 | 59.9 | 59.9 |
| aws-lc | 630 | 630 | 636 | 629 | 629 | 632 | 634 | 628* | 647* | 631 | 632 | 633 |
| small | 146.1 | 146.5 | 148.7* | 146.0 | 146.3 | 147.8* | 147.7* | 150.2* | 172.8* | 146.5 | 146.9 | 148.2 |
| small-narrow | 236 | 236 | 241* | 236 | 236 | 241* | 237* | 240* | 255* | 237 | 237 | 239 |
| small-no-routines | 148.7 | 149.2 | 153.6* | 148.6 | 149.8 | 152.2* | 149.0* | 149.1* | 162.9* | 149.1 | 149.6 | 151.0 |
| small-no-ifma | 360 | 361 | 368* | 360 | 361 | 364* | 362* | 361* | 370* | 361 | 362 | 366 |
| small-avx2 | 390 | 404 | 418 | 390 | 403 | 419 | 392 | 402* | 433* | 373 | 380 | 383 |
| small-portable | 525 | 524 | 527 | 524 | 524 | 526 | 526 | 523* | 537* | 525 | 525 | 529 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 59.0* | 59.9 | 59.9 | 59.4* | 60.0 | 59.5 | 61.8* | 59.9 | 59.9 | 59.9 |
| aws-lc | 256 | 258 | 263* | 256 | 258 | 263* | 256 | 256* | 264* | 257 | 257 | 259 |
| small | 38.9 | 39.6* | 42.5* | 38.8 | 39.6* | 41.4* | 39.6* | 40.8* | 57.1* | 39.0 | 39.8 | 40.3 |
| small-narrow | 59.2 | 60.1 | 64.1* | 59.1 | 59.5 | 63.9* | 59.5* | 59.7* | 64.1* | 59.2 | 60.1 | 61.2 |
| small-no-routines | 41.4 | 41.9 | 44.7* | 41.2 | 41.8 | 44.5* | 41.7* | 42.2* | 52.2* | 41.1 | 42.2 | 43.3 |
| small-no-ifma | 77.0 | 77.3 | 82.9* | 76.8 | 77.5 | 83.6* | 77.7* | 79.2* | 87.9* | 77.0 | 78.1 | 79.6 |
| small-avx2 | 82.0 | 107.9 | 282* | 81.7 | 108.3 | 292* | 82.5* | 107.5* | 271* | 78.0 | 78.9 | 81.8 |
| small-portable | 106.1 | 107.0 | 111.4* | 105.8 | 107.1 | 109.5* | 106.4* | 107.5* | 110.2* | 106.9 | 107.7 | 109.1 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 978 (1004) | 3503 (3595) | 3490 (3582) | 4336 (4452) | – | 1479 (1518) | 4786 (4914) | 972 (998) | 4476 (4596) |
| aws-lc | 260 | 690 | 694 | 944 | 776 | 491 | 1004 | 262 | 957 |
| boringssl | 2984 | 2988 | 2985 | 5741 | – | 3219 | 3203 | 2983 | 5981 |
| openssl3 | 4701 | 4704 | 4716 | – | 3708 | 5000 | 3994 | 4709 | 9431 |
| openssl3-nistp | 390 | 782 | 788 | – | 1010 | 684 | 1295 | 396 | 1184 |
| openssl4 | 4742 | 4742 | 4754 | – | 3723 | 5038 | 4016 | 4741 | 9508 |
| openssl4-nistp | 389 | 782 | 788 | – | 1010 | 683 | 1294 | 396 | 1182 |
| rustcrypto | 484 | 1932 | 1934 | – | 2062 | 554 | 2104 | 484 | 2653 |
| small | 32.8 (33.7) | – | 181.0 | – | – | 53.2 (54.6) | 199.8 (205) | 34.8 (35.7) | 214 (220) |
| small-narrow | 63.3 | – | 311 | – | – | 86.3 | 342 | 65.4 | 377 |
| small-no-routines | 32.8 (33.7) | – | 189.4 (194.5) | – | – | 53.2 (54.6) | 208 (213) | 34.8 (35.8) | 225 (231) |
| small-no-ifma | 83.9 (86.2) | – | 467 (482) | – | – | 115.4 | 520 (536) | 86.1 (88.4) | 553 (570) |
| small-avx2 | 64.1 (65.8) | – | 393 (404) | – | – | 94.5 | 429 (440) | 66.2 (67.9) | 460 (472) |
| small-portable | 124.7 | – | 590 | – | – | 155.6 | 649 | 127.6 | 721 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1050* (1078) / 1155* (1180) | 3533 (3628) / 3620 (3716) | 1569 (1604) / 1742* (1778) | 4864 (4994) / 5017 (5151) |
| aws-lc | 276 / 350* | 705 / 750 | 511 / 606* | 1017 / 1065 |
| boringssl | 3017 / 3037 | 3014 / 3034 | 3249 / 3292 | 3221 / 3252 |
| openssl3 | 4730 / 4811* | 4749 / 4827 | 5048 / 5169 | 4034 / 4130 |
| openssl3-nistp | 399 / 443* | 801 / 857* | 711 / 811* | 1310 / 1387 |
| openssl4 | 4766 / 4854 | 4787 / 4866 | 5086 / 5190 | 4051 / 4135 |
| openssl4-nistp | 399 / 441 | 801 / 856 | 708 / 801 | 1310 / 1377 |
| rustcrypto | 499* / 570* | 1957 / 2022* | 578* / 679* | 2124 / 2196* |
| small | 51.8* / 74.6* | 195.9 / 222 | 74.4* (76.4) / 102.5* (105.2) | 223* / 257 |
| small-narrow | 74.1* / 95.1* | 324 / 342 | 99.9* / 131.7* | 357 / 377 |
| small-no-routines | 51.2* (52.7) / 73.0* | 205 (211) / 221 (226) | 74.4* (76.4) / 102.7* (105.3) | 225 (231) / 248 |
| small-no-ifma | 96.1* / 111.1* | 478 (491) / 490 (503) | 127.3* / 151.9* | 532 (546) / 548 (563) |
| small-avx2 | 79.4* / 98.5* | 408 (419) / 423 (432) | 108.4* / 137.1* | 443 (455) / 468 |
| small-portable | 139.4* / 167.9* | 600* / 627* | 172.8* / 211* | 661* / 693* |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 60.1* | 55.0* | 59.7 | 59.0* | 66.4* | 59.9* | 57.8* | 43.0* | 59.9 | 59.9 | 59.9 |
| aws-lc | 262 | 263* | 274* | 262 | 265* | 273* | 265* | 268* | ? | 263 | 265 | 267* |
| small | 38.9* | 45.2* | ? | 39.6* | 44.9* | ? | 42.0* | 53.6* | ? | 34.6* | 39.0* | 40.7* |
| small-narrow | 63.4 | 65.2* | ? | 63.4* | 64.2* | ? | 65.0* | 66.9* | ? | 64.1 | 64.7 | 66.9* |
| small-no-routines | 39.3* | 44.3* | ? | 39.5* | 44.3* | ? | 37.9* | ? | ? | 34.5* | 36.7* | 40.7* |
| small-no-ifma | 87.6* | 90.3* | ? | 89.1* | 89.6* | ? | 89.4* | 88.2* | ? | 87.8* | 88.2* | 92.0* |
| small-avx2 | 68.0 | 69.3* | ? | 68.0* | 67.3* | ? | 67.4* | 71.4* | ? | 66.0* | 68.9* | 71.3* |
| small-portable | 125.9 | 128.1* | 134.6* | 125.8 | 127.9* | 143.3* | 128.9* | 131.4* | ? | 132.0 | 133.2 | 136.4* |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.6* | 59.9* | 59.8 | 59.4* | 61.1* | 60.1 | 59.5* | 55.6* | 59.9 | 59.9 | 59.9 |
| aws-lc | 697 | 697 | 704* | 696 | 699 | 704* | 699 | 695* | 707* | 701 | 702 | 705 |
| small | 181.6 | 181.9 | 191.0* | 181.6 | 182.1 | 186.9* | 187.5* | 199.0* | 211* | 182.4 | 183.2 | 185.1 |
| small-narrow | 311 | 312 | 308* | 311 | 313* | 319* | 312 | 310* | 329* | 312 | 313 | 315 |
| small-no-routines | 201* | 205* | 217* | 202 | 207* | 217* | 203* | 209* | 232* | 195.1 | 201 | 209 |
| small-no-ifma | 490 | 507* | 712* | 491 | 517 | 718* | 493 | 515* | 722* | 483 | 483 | 493 |
| small-avx2 | 413 | 416* | 432* | 413 | 421* | 430* | 414 | 420* | 435* | 409 | 411* | 423 |
| small-portable | 597 | 594 | 599* | 596 | 595 | 605 | 600 | 594* | 616* | 594 | 596 | 600 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 59.4* | 59.8 | 59.9 | 61.9* | 60.1 | 60.2* | 57.9* | 59.9 | 59.9 | 59.9 |
| aws-lc | 958 | 958 | 964 | 958 | 958 | 962 | 961 | 958 | 975* | 959 | 961 | 963 |
| small | 229 | 230 | 236* | 229 | 230 | 236* | 243* | 242* | 252* | 227 | 228 | 231 |
| small-narrow | 376 | 377 | 379* | 376 | 377 | 382* | 378* | 382* | 396* | 377 | 378 | 380 |
| small-no-routines | 238 | 246 | 259* | 238 | 245 | 263* | 239* | 248* | 267* | 233 | 237 | 241 |
| small-no-ifma | 579 | 608 | 812 | 579 | 608 | 807 | 582 | 608* | 813* | 571 | 572 | 584 |
| small-avx2 | 484 | 492 | 502* | 484 | 491 | 502* | 488* | 491* | 514* | 478 | 480 | 493 |
| small-portable | 727 | 725 | 732 | 726 | 725 | 733 | 730 | 726* | 739* | 728 | 729 | 733 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.8 | 59.0* | 59.8 | 60.2 | 59.0* | 59.9 | 60.7* | 53.2* | 59.9 | 59.9 | 59.9 |
| aws-lc | 496 | 497 | 502 | 496 | 496 | 503* | 499 | 496 | 505* | 496 | 496 | 500 |
| small | 62.8 | 66.3 | 69.8* | 62.8 | 66.2 | 68.4* | 62.9* | 65.3* | ? | 57.0* | 61.4 | 62.3 |
| small-narrow | 86.6 | 87.7 | 93.3* | 86.6 | 87.2 | 95.1* | 87.8* | 89.2* | ? | 87.1 | 88.0 | 89.4 |
| small-no-routines | 62.8 | 66.2 | 67.0* | 62.8 | 66.2 | 67.8* | 62.5* | 65.6* | ? | 56.3* | 61.5 | 62.2 |
| small-no-ifma | 115.8 | 116.4 | 119.2* | 115.8 | 117.0 | 120.0* | 116.4* | 117.6* | ? | 116.4 | 117.1 | 118.4 |
| small-avx2 | 94.9 | 96.2 | 95.2* | 94.9 | 95.9 | 102.1* | 95.4* | 96.0* | ? | 95.9 | 96.6 | 97.7 |
| small-portable | 157.4 | 158.4 | 165.2* | 157.5 | 158.5 | 165.2* | 158.1* | 158.5* | 174.1* | 162.8 | 164.0 | 166.0 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 29.8 | 23.3 | 42.3 (43.4) | 32.7 (33.6) |
| small-narrow | 48.1 | 38.8 | 72.9 | 63.3 |
| small-no-routines | 29.8 | 23.3 | 42.3 (43.4) | 32.7 (33.6) |
| small-no-ifma | 77.1 | 54.3 | 119.0 (122.2) | 83.6 (85.9) |
| small-avx2 | 64.6 (72.1) | 49.0 (54.7) | 81.9 (84.1) | 64.2 (65.9) |
| small-portable | 101.2 | 80.5 | 140.4 | 124.3 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 120.5 | 104.5 | 7445 | 138.2 | 87.7 | 10985 |
| fiat-crypto | 177.6 | 174.8 | – | 181.8 | 101.8 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 32.3 | 144.1 | 54.9 | 198.9 | 24.0 | 75.8 | 26.8 | 117.3 |
| boringssl | 135.8 | 248 | 159.0 | 241 | – | – | – | – |
| openssl3 | 40.8 | 180.4 | 69.6 | 228 | – | – | – | – |
| rustcrypto | 126.9 | 478 | 147.4 | 533 | – | – | – | – |
| graviola | 36.8 | 155.5 | 56.0 | 178.4 | – | – | – | – |
| ring | – | – | 63.8 | 204 | – | – | – | – |
