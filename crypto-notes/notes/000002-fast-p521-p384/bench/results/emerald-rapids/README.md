# Emerald Rapids

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Intel Xeon Platinum 8559C (Emerald Rapids) in a cloud virtual machine. Scalar code ran at 3.2 GHz, dense 256-bit and 512-bit code at 3.0.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 388 | 1327 | 1334 | 1665 | – | 615 | 1869 | 388 | 1737 |
| aws-lc | 168.0 | 470 | 473 | 632 | 545 | 258 | 626 | 168.9 | 643 |
| boringssl | 1221 | 1222 | 1222 | 2369 | – | 1313 | 1276 | 1226 | 2459 |
| openssl3 | 2025 | 2027 | 2039 | – | 1730 | 2140 | 1831 | 2041 | 4064 |
| openssl3-nistp | 441 | 904 | 911 | – | 1142 | 548 | 1244 | 446 | 1358 |
| openssl4 | 2042 | 2044 | 2054 | – | 1738 | 2156 | 1836 | 2058 | 4098 |
| openssl4-nistp | 441 | 904 | 911 | – | 1142 | 547 | 1244 | 446 | 1358 |
| rustcrypto | 415 | 1651 | 1654 | – | 1811 | 465 | 1832 | 419 | 2077 |
| rustcrypto-fiat | 486 | 1654 | 1655 | – | 1792 | 628 | 1815 | 485 | 2140 |
| graviola | 493 | – | 513 | – | – | 538 | 996 | 496 | 1014 |
| ring | – | – | – | – | – | 1089 | 1964 | – | 2024 |
| small | 21.4 (22.0) | – | 123.8 | – | – | 39.4 | 135.9 | 23.2 (23.9) | 147.8 |
| small-narrow | 39.0 | – | 195.6 | – | – | 58.8 | 216 | 40.8 | 237 |
| small-no-routines | 21.4 (22.1) | – | 123.8 | – | – | 39.5 | 135.9 | 23.2 (24.0) | 147.8 |
| small-no-ifma | 56.3 | – | 319 | – | – | 78.3 | 353 | 58.0 | 377 |
| small-avx2 | 48.7 (52.0) | – | 276 (295) | – | – | 70.5 (75.2) | 303 (324) | 50.5 (53.9) | 327 (349) |
| small-portable | 83.2 | – | 453 | – | – | 107.3 | 497 | 85.4 | 539 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 419 / 454* | 1351 / 1404 | 668 / 754* | 1918 / 1993 |
| aws-lc | 181.1* / 226* | 487* / 535* | 274* / 332* | 634 / 660 |
| boringssl | 1226 / 1245 | 1231 / 1252 | 1323 / 1359 | 1285 / 1311 |
| openssl3 | 2059 / 2112 | 2070 / 2130 | 2183 / 2271 | 1864 / 1933 |
| openssl3-nistp | 448 / 486 | 922 / 972 | 569 / 657 | 1257 / 1318 |
| openssl4 | 2073 / 2128 | 2084 / 2149 | 2198 / 2282 | 1866 / 1935 |
| openssl4-nistp | 449 / 486 | 923 / 972 | 570 / 655 | 1259 / 1316 |
| rustcrypto | 420 / 450 | 1664 / 1697 | 477 / 525 | 1850 / 1882 |
| rustcrypto-fiat | 488 / 527 | 1664 / 1708 | 642 / 710 | 1831 / 1879 |
| graviola | 530 / 637 | 599 / 876 | 582 / 711 | 1046 / 1189 |
| ring | – / – | – / – | 1104 / 1145 | 1983 / 2011 |
| small | 30.1* / 46.2* | 134.1 / 148.7 | 49.4* / 75.3* | 145.8 / 165.9 |
| small-narrow | 45.8* / 67.8* | 204 / 224 | 67.3* / 97.6* | 224 / 247 |
| small-no-routines | 30.1* / 46.6* | 134.0 / 148.5* | 49.2* / 74.9* | 145.8 / 165.2* |
| small-no-ifma | 64.1* / 93.9 | 326 / 338 | 87.7 / 124.9 | 359 / 374 |
| small-avx2 | 58.7 (62.6) / 74.8* (79.7) | 286 (305) / 300* (320) | 78.5 (83.8) / 101.2 (108.1) | 311 (332) / 326* (348) |
| small-portable | 90.5 / 115.7 | 463 / 482 | 116.6 / 151.2 | 504 / 526 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.7 | 62.0* | 60.0 | 59.9 | 58.5* | 60.0 | 59.8* | 57.4* | 60.0 | 60.0 | 60.0 |
| aws-lc | 172.9 | 174.7 | 179.0* | 172.9 | 175.8 | 177.1* | 173.9* | 176.4* | 183.7* | 172.1 | 172.9 | 173.9 |
| small | 23.3 | 27.0* | ? | 23.2 | 26.7* | 31.1* | 23.1* | 27.8* | ? | 22.6 | 26.5 | 27.1 |
| small-narrow | 39.4 | 40.6 | 45.2* | 39.5 | 40.4 | 45.1* | 40.0* | 43.0* | ? | 39.8 | 40.3 | 41.1 |
| small-no-routines | 23.4 | 26.7* | ? | 23.3 | 26.7* | ? | 23.4* | 27.8* | ? | 22.5 | 26.5 | 27.0 |
| small-no-ifma | 56.7 | 57.4 | 60.3* | 56.7 | 57.8* | 59.4* | 57.2* | 58.6* | 68.1* | 57.0 | 57.5 | 58.5 |
| small-avx2 | 62.6 | 93.8 | 237* | 62.5 | 92.9* | 234* | 63.4* | 94.0* | 249* | 53.1 | 59.8* | 60.6* |
| small-portable | 83.6 | 84.9 | 84.5* | 83.6 | 84.8 | 88.3* | 84.4* | 85.4* | 94.1* | 83.9 | 84.2 | 85.2 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 56.7* | 59.9 | 59.9 | 61.8* | 60.0 | 59.8* | 62.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 473 | 475 | 477 | 473 | 475 | 477* | 476 | 477* | 488* | 474 | 475 | 476 |
| small | 126.8 | 129.3 | 134.9* | 126.7 | 129.5 | 136.0* | 127.7* | 131.8* | 142.8* | 128.3 | 129.5 | 131.0 |
| small-narrow | 196.6 | 198.1 | 204* | 196.6 | 197.8 | 199.9* | 197.8* | 198.9* | 223* | 197.1 | 197.9 | 199.7 |
| small-no-routines | 126.6 | 129.6 | 133.0* | 126.7 | 129.8 | 133.9* | 128.0* | 132.4* | 140.4* | 128.3 | 129.5 | 131.1 |
| small-no-ifma | 320 | 320 | 326* | 319 | 321 | 323* | 321 | 322* | 335* | 320 | 321 | 323 |
| small-avx2 | 308 | 345 | 558 | 308 | 345 | 564* | 309* | 346* | 567* | 301 | 303 | 322 |
| small-portable | 455 | 456 | 461 | 455 | 456 | 462* | 457 | 457* | 467* | 456 | 457 | 459 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.2 | 59.3* | 59.9 | 60.1 | 61.4* | 60.1 | 60.4* | 58.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 648 | 651 | 657 | 648 | 651 | 656 | 658 | 667* | 682* | 655 | 656 | 658* |
| small | 149.9 | 153.0 | 160.2* | 149.9 | 153.2 | 158.0* | 154.2 | 161.8* | 188.8* | 150.0 | 152.8 | 155.1 |
| small-narrow | 238 | 239 | 245* | 237 | 238 | 242* | 248* | 261* | 278* | 238 | 238 | 241* |
| small-no-routines | 149.8 | 153.0 | 159.0* | 149.8 | 152.9 | 157.5* | 155.5* | 157.8* | 191.0* | 149.8 | 152.7 | 154.9* |
| small-no-ifma | 378 | 380 | 379* | 378 | 380 | 384* | 388* | 400* | 437* | 379 | 379 | 383* |
| small-avx2 | 362 | 395* | 609 | 362 | 395* | 607* | 368* | 405* | 633* | 353 | 354 | 374* |
| small-portable | 541 | 543 | 552* | 541 | 542 | 548* | 551 | 554* | 574* | 542 | 543 | 547 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.5* | 57.3* | 60.0 | 60.1 | 60.3* | 60.1 | 60.4* | 57.3* | 60.0 | 60.0 | 60.1 |
| aws-lc | 263 | 265 | 270* | 263 | 264 | 268* | 267 | 272* | 287* | 264 | 264 | 269 |
| small | 40.6 | 42.6* | ? | 40.6 | 42.4* | 44.8* | 44.6* | 46.9* | 61.9* | 41.0 | 42.1 | 43.0* |
| small-narrow | 59.4 | 60.9 | 67.3* | 59.4 | 60.5 | 64.4* | 63.9* | 71.8* | 82.4* | 60.5 | 61.0 | 62.2* |
| small-no-routines | 40.5 | 42.4* | ? | 40.6 | 42.2 | 46.3* | 42.2* | 44.7* | ? | 40.9 | 42.1 | 43.0* |
| small-no-ifma | 79.0 | 80.5* | 86.6* | 79.0 | 80.4 | 85.6* | 84.4* | 105.4* | 120.1* | 79.9 | 80.4 | 82.0* |
| small-avx2 | 78.3* | 110.2* | 251* | 84.0 | 109.5* | 250* | 86.3* | 118.5* | 257* | 76.8 | 77.3 | 80.9* |
| small-portable | 108.4 | 109.6 | 113.6* | 108.2 | 109.2 | 113.5* | 110.7* | 114.4* | 130.9* | 109.3 | 109.8 | 111.3* |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 999 | 3598 | 3603 | 4447 | – | 1503 | 4906 | 1001 | 4602 |
| aws-lc | 261 | 693 | 698 | 957 | 778 | 501 | 1012 | 263 | 977 |
| boringssl | 3095 | 3096 | 3096 | 5967 | – | 3333 | 3316 | 3094 | 6195 |
| openssl3 | 4837 | 4836 | 4853 | – | 3819 | 5142 | 4118 | 4853 | 9702 |
| openssl3-nistp | 403 | 814 | 820 | – | 1047 | 701 | 1337 | 409 | 1229 |
| openssl4 | 4871 | 4873 | 4892 | – | 3832 | 5178 | 4126 | 4887 | 9776 |
| openssl4-nistp | 403 | 813 | 820 | – | 1047 | 700 | 1337 | 408 | 1228 |
| rustcrypto | 483 | 1922 | 1924 | – | 2055 | 558 | 2094 | 484 | 2659 |
| small | 39.8 | – | 184.8 | – | – | 60.9 | 205 (212) | 42.1 | 227 |
| small-narrow | 63.8 | – | 312 | – | – | 86.8 | 343 | 66.1 | 378 |
| small-no-routines | 44.4 | – | 190.7 (203) | – | – | 64.5 | 208 (222) | 46.5 | 237 (253) |
| small-no-ifma | 86.2 | – | 457 | – | – | 112.2 | 516 | 88.4 | 559 |
| small-avx2 | 64.2 (68.5) | – | 393 (420) | – | – | 93.8 (96.8) | 428 (456) | 66.5* (70.9) | 460 (491) |
| small-portable | 125.3 | – | 595 | – | – | 156.5 | 659 | 128.3 | 726 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1036 / 1079* | 3632 / 3700 | 1579 / 1685* | 4984 / 5084 |
| aws-lc | 277* / 339* | 705 / 738* | 518* / 608* | 1022 / 1059* |
| boringssl | 3115 / 3140 | 3124 / 3142 | 3355 / 3391 | 3333 / 3356 |
| openssl3 | 4872 / 4929 | 4892 / 4949 | 5192 / 5269 | 4149 / 4226 |
| openssl3-nistp | 410 / 444 | 831 / 875 | 723 / 806 | 1350 / 1406 |
| openssl4 | 4908 / 4963 | 4924 / 4990 | 5218 / 5301 | 4163 / 4244 |
| openssl4-nistp | 410 / 443 | 831 / 875 | 723 / 804 | 1349 / 1406 |
| rustcrypto | 494 / 552 | 1945 / 1991 | 574 / 654 | 2121 / 2169 |
| small | 49.5 / 68.5 | 196.9 / 223 | 72.3* / 99.7* | 224 / 258 |
| small-narrow | 72.3 / 100.0 | 322 / 344 | 97.4 / 131.6 | 354 / 381 |
| small-no-routines | 57.2* / 81.6 | 201 (214) / 231* | 77.6* / 111.0* | 220 (234) / 257* |
| small-no-ifma | 93.8 / 117.9 | 479 / 492 | 121.7 / 152.0 | 530 / 546 |
| small-avx2 | 79.0* (82.4) / 103.4* | 430* / 449* | 103.9* (107.3) / 134.2* (138.6) | 438* (467) / 489* |
| small-portable | 134.2 / 165.1 | 606 / 625 | 166.0 / 205 | 666 / 691 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.8 | 61.7* | 59.9 | 59.8 | 58.5* | 60.0 | 60.3* | 58.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 277 | 281 | 289* | 277 | 280 | 293* | 283* | 291* | 308* | 292 | 292 | 292 |
| small | 41.1 | 44.1 | 43.7* | 41.1 | 43.9 | 50.7* | 45.9* | 58.5* | 77.3* | 40.2 | 43.6 | 44.1 |
| small-narrow | 64.2 | 65.6 | 70.7* | 64.2 | 65.3 | 71.8* | 65.4* | 68.4* | 82.2* | 64.5 | 64.9 | 65.8 |
| small-no-routines | 45.8 | 49.6 | 53.2* | 45.8 | 49.3 | 54.0* | 46.7* | 54.1* | 62.8* | 44.7 | 48.9 | 49.7 |
| small-no-ifma | 86.7 | 87.6 | 92.2* | 86.7 | 87.6 | 90.2* | 88.4* | 89.7* | 106.2* | 86.8 | 87.2 | 87.9 |
| small-avx2 | 76.4 | 104.4 | 232* | 76.4 | 104.4* | 243* | 77.8* | 108.9* | 256* | 70.6 | 75.5 | 77.0 |
| small-portable | 126.2 | 127.5 | 130.0* | 126.4 | 127.5 | 134.3* | 128.5* | 131.7* | 147.0* | 126.9 | 127.3 | 128.5 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 61.7* | 59.9 | 59.8 | 62.3* | 60.0 | 60.2* | 64.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 700 | 699 | 702* | 699 | 699 | 704 | 703 | 704* | 711* | 701 | 701 | 703 |
| small | 187.2 | 189.8 | 194.6* | 187.1 | 190.2 | 189.7* | 196.5* | 213* | 237* | 188.2 | 189.0 | 190.0 |
| small-narrow | 312* | 313 | 316 | 313 | 313 | 317* | 318* | 319* | 337* | 313 | 313 | 315 |
| small-no-routines | 215 | 224 | 226* | 215 | 223 | 226* | 219* | 231* | 244* | 206 | 208 | 215 |
| small-no-ifma | 480 | 500 | 499* | 480 | 498 | 498* | 484 | 506* | 508* | 479 | 482 | 484 |
| small-avx2 | 432 | 441 | 445* | 432 | 442 | 446 | 438 | 448* | 456* | 426 | 426 | 435 |
| small-portable | 598 | 598 | 600* | 598 | 598 | 603 | 602 | 602* | 608* | 596 | 597 | 599 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.5* | 56.1* | 60.0 | 60.4* | 59.1* | 60.1 | 59.4* | 58.1* | 60.0 | 60.0 | 60.1 |
| aws-lc | 983 | 984 | 989* | 984 | 985 | 988 | 991 | 1003* | 1015* | 998 | 999 | 1000 |
| small | 229 | 231 | 235* | 229 | 232 | 233* | 244* | 286* | 283* | 230 | 231 | 233 |
| small-narrow | 379 | 380 | 387* | 379 | 380 | 386* | 389* | 431* | 442* | 380 | 380 | 382 |
| small-no-routines | 264* | 266* | 275* | 264* | 265* | 275* | 269* | 286* | 297* | 257 | 258 | 264* |
| small-no-ifma | 569* | 581* | 584* | 568 | 582* | 580* | 576* | 605* | 651* | 569 | 571 | 574 |
| small-avx2 | 504* | 505 | 522* | 504 | 508 | 511* | 511* | 531* | 541* | 496 | 497 | 509 |
| small-portable | 730 | 730 | 744* | 729 | 731 | 734 | 737 | 741* | 760* | 731 | 732 | 736 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.3* | 58.7* | 59.9 | 59.9 | 61.7* | 60.1 | 60.0* | 64.8* | 60.0 | 60.0 | 60.1 |
| aws-lc | 519 | 524 | 526* | 520 | 522 | 529* | 527 | 537* | 548* | 529 | 531 | 536 |
| small | 61.6 | 62.8 | 65.9* | 61.7 | 63.1* | 64.5* | 67.8* | 95.7* | 102.7* | 62.2 | 62.8 | 64.7* |
| small-narrow | 87.7 | 89.0 | 95.5* | 87.8 | 89.2 | 92.0* | 94.1* | 107.1* | 117.7* | 88.7 | 89.3 | 91.3* |
| small-no-routines | 65.4 | 67.0 | 68.3* | 65.5 | 67.3 | 71.0* | 71.3* | 81.3* | 104.8* | 66.0 | 66.7 | 69.2* |
| small-no-ifma | 113.0 | 114.3 | 122.3* | 113.0 | 114.0 | 117.8* | 116.1* | 119.6* | 134.1* | 113.7 | 114.3 | 117.0* |
| small-avx2 | 101.5 | 119.6* | 266* | 101.5 | 118.3* | 256* | 103.6* | 129.4* | 311* | 98.1 | 98.7* | 101.7* |
| small-portable | 158.9 | 160.2 | 169.6* | 158.7 | 159.8 | 163.0* | 162.2* | 166.4* | 189.9* | 158.4 | 159.2 | 162.4* |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 29.5 | 21.3 (22.0) | 54.5 | 44.2 |
| small-narrow | 48.5 | 39.0 | 73.0 | 63.8 |
| small-no-routines | 29.5 | 21.3 (22.0) | 54.5 | 44.3 |
| small-no-ifma | 80.5 | 56.3 | 118.4 (122.3) | 86.1 |
| small-avx2 | 63.9 (68.2) | 48.7 (52.0) | 81.6 (87.1) | 64.3 (68.6) |
| small-portable | 104.6 | 82.9 | 140.7 | 124.9 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 124.8 | 101.4 | 7588 | 134.1 | 87.0 | 11137 |
| fiat-crypto | 176.3 | 172.8 | – | 170.4 | 101.0 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 32.0 | 145.0 | 54.4 | 198.7 | 23.9 | 76.4 | 26.7 | 118.3 |
| boringssl | 135.7 | 246 | 159.0 | 241 | – | – | – | – |
| openssl3 | 40.3 | 179.4 | 69.3 | 227 | – | – | – | – |
| rustcrypto | 129.5 | 488 | 150.4 | 542 | – | – | – | – |
| graviola | 37.2 | 181.8 | 55.9 | 205 | – | – | – | – |
| ring | – | – | 63.8 | 203 | – | – | – | – |
