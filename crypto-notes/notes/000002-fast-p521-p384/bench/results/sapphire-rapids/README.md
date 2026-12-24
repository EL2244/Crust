# Sapphire Rapids

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Intel Xeon Platinum 8488C (Sapphire Rapids) in a cloud virtual machine. Scalar code ran at 3.2 GHz, the C implementation at 3.1 to 3.2, and the backend avx2 at 2.7 to 3.1.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 388 | 1346 | 1351 | 1684 | – | 616 | 1884 | 388 | 1756 |
| aws-lc | 167.5 | 467 | 471 | 629 | 544 | 257 | 625 | 168.5 | 640 |
| boringssl | 1222 | 1221 | 1222 | 2370 | – | 1315 | 1281 | 1226 | 2458 |
| openssl3 | 2014 | 2017 | 2026 | – | 1719 | 2127 | 1821 | 2029 | 4037 |
| openssl3-nistp | 443 | 915 | 923 | – | 1155 | 550 | 1258 | 449 | 1376 |
| openssl4 | 2039 | 2041 | 2050 | – | 1726 | 2155 | 1829 | 2052 | 4087 |
| openssl4-nistp | 443 | 915 | 924 | – | 1155 | 550 | 1259 | 449 | 1376 |
| rustcrypto | 439 | 1667 | 1669 | – | 1816 | 487 | 1850 | 434 | 2108 |
| rustcrypto-fiat | 496 | 1673 | 1673 | – | 1822 | 652 | 1847 | 497 | 2184 |
| graviola | 491 | – | 511 | – | – | 536 | 992 | 494 | 1006 |
| ring | – | – | – | – | – | 1087 | 1958 | – | 2022 |
| small | 20.4 (21.1) | – | 133.5 | – | – | 38.7 (40.0) | 148.3 | 22.6 (23.4) | 158.3 |
| small-narrow | 39.1 | – | 196.0 | – | – | 59.0 | 216 | 41.3 | 237 |
| small-no-routines | 23.4 (24.2) | – | 151.1 | – | – | 42.7 | 165.9 | 25.5 (26.4) | 178.7 |
| small-no-ifma | 56.2 | – | 318 | – | – | 78.4 | 352 | 58.4 | 377 |
| small-avx2 | 48.9 (58.0) | – | 277 (329) | – | – | 70.7 (83.9) | 304 (361) | 51.1 (60.6) | 328 (389) |
| small-portable | 83.0 | – | 454 | – | – | 107.0 | 497 | 85.0 | 539 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 423 / 454 | 1366 / 1405 | 675 / 757* | 1939 / 2006 |
| aws-lc | 179.8 / 217 | 488 / 537 | 273 / 323 | 635 / 660 |
| boringssl | 1226 / 1245 | 1228 / 1252 | 1327 / 1360 | 1288 / 1313 |
| openssl3 | 2050 / 2102 | 2059 / 2117 | 2169 / 2250 | 1851 / 1924 |
| openssl3-nistp | 453* / 489* | 937 / 983* | 579* / 663* | 1275 / 1331* |
| openssl4 | 2075 / 2127 | 2084 / 2148 | 2197 / 2280 | 1862 / 1927 |
| openssl4-nistp | 453 / 489 | 938 / 985 | 578 / 659 | 1275 / 1332 |
| rustcrypto | 432 / 468* | 1678 / 1709 | 500* / 552* | 1868 / 1901 |
| rustcrypto-fiat | 506 / 551 | 1685 / 1728 | 674 / 744 | 1861 / 1914 |
| graviola | 533* / 651* | 618* / 916* | 585* / 724* | 1046 / 1199 |
| ring | – / – | – / – | 1105 / 1144 | 1983 / 2012 |
| small | 31.0* / 45.8 | 145.3 / 161.9 | 50.9* / 73.3 | 160.1 / 181.4 |
| small-narrow | 46.2 / 66.7 | 204 / 221 | 68.1 / 95.3 | 224 / 245 |
| small-no-routines | 35.9 / 54.7 | 162.0 / 176.6 | 52.9* / 80.3 | 176.8 / 195.8 |
| small-no-ifma | 63.7 / 89.8 | 325 / 335 | 88.2 / 120.2 | 358 / 372 |
| small-avx2 | 58.2* (69.2) / 70.8* (84.0) | 286 (340) / 300* (356) | 78.6* (93.3) / 96.5* (114.6) | 312 (370) / 323 (383) |
| small-portable | 90.4 / 109.3 | 464 / 482 | 116.5 / 144.0 | 505 / 526 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 60.0 | 57.9* | 59.9 | 60.1 | 57.4* | 59.9 | 59.9* | 58.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 170.9 | 173.5 | 176.8* | 171.1 | 173.2 | 174.6* | 172.0 | 174.6 | 176.9* | 171.7 | 173.0 | 174.7 |
| small | 23.7 | 26.6* | ? | 23.7 | 26.3* | ? | 24.1* | 27.6* | 38.6* | 23.0 | 26.2 | 26.8 |
| small-narrow | 39.5 | 40.4 | ? | 39.5 | 40.4 | ? | 41.1* | 43.7* | 47.2* | 39.8 | 40.3 | 41.1 |
| small-no-routines | 26.5 | 30.1* | ? | 26.5 | 30.1 | ? | 27.1* | 31.8* | 35.3* | 25.8 | 29.9 | 30.4 |
| small-no-ifma | 56.6 | 57.5 | 64.6* | 56.6 | 57.6 | 62.9* | 57.3* | 58.7* | 59.3* | 57.0 | 57.5 | 58.4 |
| small-avx2 | 79.7 | 99.3 | 238* | 79.8 | 99.8 | 239* | 80.5* | 101.2* | 243* | 59.1 | 62.8 | 65.0 |
| small-portable | 83.6 | 84.3 | 86.9* | 83.7 | 84.5 | 87.2* | 85.3* | 86.1* | 92.4* | 84.3 | 84.7 | 85.8 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 60.0* | 59.9 | 59.9 | 60.8* | 60.0 | 60.4* | 55.2* | 60.0 | 60.0 | 60.0 |
| aws-lc | 472 | 473 | 478 | 471 | 473 | 475 | 474 | 477 | 477* | 473 | 474 | 474 |
| small | 135.1 | 137.6 | 140.5* | 135.1 | 137.7 | 140.7* | 139.9* | 145.1* | 159.7* | 134.5 | 137.1 | 138.2 |
| small-narrow | 196.5 | 197.7 | 197.8* | 196.5 | 197.7 | 203* | 199.0* | 199.6* | 203* | 197.1 | 197.6 | 198.7 |
| small-no-routines | 153.2 | 155.8 | 156.1* | 153.2 | 155.7 | 161.0* | 155.3* | 158.6* | 162.2* | 153.0 | 155.7 | 156.7 |
| small-no-ifma | 318 | 319 | 322* | 319 | 319 | 321 | 320 | 322 | 325* | 319 | 320 | 321 |
| small-avx2 | ? | 378 | 578 | ? | 377 | 582* | 362* | 380* | 586* | 332 | 332 | 344 |
| small-portable | 455 | 455 | 459* | 455 | 456 | 459 | 458 | 458 | 462* | 456 | 456 | 457 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 61.4* | 59.9 | 60.0 | 59.4* | 60.0 | 60.0* | 60.0* | 60.0 | 60.0 | 60.0 |
| aws-lc | 644 | 646 | 653 | 644 | 646 | 652 | 649* | 656* | 668* | 650 | 649 | 652 |
| small | 160.5 | 162.8 | 163.8* | 160.5 | 162.7 | 163.4* | 167.9* | 177.3* | 185.9* | 159.8 | 162.7 | 163.2 |
| small-narrow | 238 | 239 | 242* | 238 | 238 | 244 | 246* | 258* | 290* | 238 | 239 | 240 |
| small-no-routines | 181.3 | 184.2 | 186.8* | 181.2 | 183.9 | 187.4* | 187.0* | 216* | 217* | 180.1 | 183.9 | 185.0 |
| small-no-ifma | 378 | 379 | 382 | 377 | 378 | 382 | 384* | 387* | 395* | 379 | 379 | 380 |
| small-avx2 | ? | 438 | 643 | ? | 438 | 643 | 421* | 447* | 659* | 392 | 393 | 400 |
| small-portable | 541 | 542 | 545 | 541 | 542 | 544 | 546 | 553* | 578* | 542 | 542 | 543 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.3 | 62.6* | 59.9 | 59.9 | 60.0* | 60.1 | 60.2 | 62.1* | 60.0 | 60.0 | 60.0 |
| aws-lc | 262 | 266 | 267* | 261 | 264 | 271* | 264* | 268* | 273* | 263 | 264 | 265 |
| small | 41.5 | 43.2* | ? | 41.3 | 42.7 | 45.8* | 45.1* | 49.0* | 54.3* | 41.6 | 42.2 | 42.4 |
| small-narrow | 59.7 | 61.3 | 65.4* | 59.6 | 61.4 | 69.4* | 64.1* | 70.2* | 77.7* | 60.4 | 61.0 | 61.6 |
| small-no-routines | 43.5 | 45.1* | ? | 43.3 | 45.3 | 46.8* | 45.1* | 51.2* | 60.0* | 43.9 | 44.5 | 45.0 |
| small-no-ifma | 79.2 | 80.8 | 85.6* | 78.9 | 80.6 | 89.3* | 82.5* | 86.4* | 87.7* | 79.6 | 80.1 | 81.1 |
| small-avx2 | 106.0 | 123.5 | 262* | 105.8 | 123.0 | 267* | 109.9* | 127.3* | 272* | 85.3 | 85.0 | 85.6 |
| small-portable | 108.1 | 110.5 | 118.0* | 107.9 | 109.3 | 110.5* | 111.4* | 114.1* | 115.6* | 109.4 | 109.8 | 110.6 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1015 | 3621 | 3629 | 4496 | – | 1514 | 4947 | 1019 | 4643 |
| aws-lc | 260 | 694 | 700 | 955 | 776 | 500 | 1010 | 262 | 968 |
| boringssl | 3087 | 3088 | 3087 | 5951 | – | 3324 | 3308 | 3088 | 6184 |
| openssl3 | 4814 | 4816 | 4830 | – | 3806 | 5126 | 4103 | 4830 | 9654 |
| openssl3-nistp | 409 | 824 | 833 | – | 1064 | 708 | 1358 | 414 | 1251 |
| openssl4 | 4852 | 4853 | 4868 | – | 3815 | 5160 | 4112 | 4868 | 9724 |
| openssl4-nistp | 410 | 824 | 835 | – | 1065 | 708 | 1359 | 415 | 1253 |
| rustcrypto | 485 | 1950 | 1952 | – | 2075 | 562 | 2115 | 492 | 2693* |
| small | 41.4 | – | 206 | – | – | 62.6 | 234 | 43.9 | 251 |
| small-narrow | 63.8 | – | 311 | – | – | 86.9 | 343 | 66.3 | 378 |
| small-no-routines | 45.7 | – | 248 | – | – | 65.9 | 272 | 48.2 | 296 |
| small-no-ifma | 82.3 (85.1) | – | 456 (471) | – | – | 108.7 (112.2) | 509 (526) | 84.9 (87.7) | 541 (559) |
| small-avx2 | 63.8 (75.7) | – | 393 (467) | – | – | 94.0 (97.1) | 427 (507) | 66.5* (73.2) | 460 (546) |
| small-portable | 126.4 | – | 613 | – | – | 165.5 | 686 | 133.7 | 762 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1063 / 1094 | 3657 / 3718 | 1599 / 1686 | 5035 / 5120 |
| aws-lc | 276 / 327 | 710 / 744 | 519 / 583 | 1023 / 1059 |
| boringssl | 3116 / 3136 | 3121 / 3137 | 3352 / 3385 | 3330 / 3350 |
| openssl3 | 4854 / 4907 | 4872 / 4928 | 5170 / 5245 | 4143 / 4214 |
| openssl3-nistp | 417* / 449* | 849 / 891* | 737 / 814* | 1373 / 1427* |
| openssl4 | 4888 / 4935 | 4910 / 4963 | 5207 / 5284 | 4150 / 4217 |
| openssl4-nistp | 418 / 449 | 850 / 891 | 736 / 811 | 1374 / 1428 |
| rustcrypto | 507 / 571* | 1976 / 2018 | 587* / 673* | 2144 / 2198 |
| small | 51.8 / 72.4 | 221 / 249 | 74.6* / 104.5* | 251 / 285 |
| small-narrow | 72.7 / 98.0 | 322 / 339 | 97.7 / 130.1 | 353 / 375 |
| small-no-routines | 59.9 / 85.4 | 260 / 276 | 79.4 / 115.4 | 285 / 306 |
| small-no-ifma | 91.0 (94.2) / 110.8 (114.6) | 465 (480) / 476 (492) | 118.8 (122.7) / 146.0 (150.8) | 518 (535) / 532 (550) |
| small-avx2 | 81.8* (85.8) / 104.5* (108.0) | 454* (479) / 480 (496) | 104.6 (108.0) / 136.4 (140.9) | 436 (517) / 450 (534) |
| small-portable | 135.2 / 156.8 | 611 / 631 | 175.0 / 205 | 676 / 700 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.7* | 60.9* | 60.0 | 59.8 | 60.4* | 60.1 | 59.9* | 57.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 271 | 275 | 280* | 270 | 275 | 283* | 273 | 278* | 286* | 277 | 283 | 289 |
| small | 42.6 | 45.7 | 49.8* | 42.6 | 45.6 | 49.6* | 42.9* | 47.5* | 58.7* | 41.8 | 45.0 | 45.6 |
| small-narrow | 64.3 | 65.3 | 69.0* | 64.4 | 65.3 | 69.0* | 64.9* | 76.4* | 89.3* | 64.6 | 64.9 | 65.7 |
| small-no-routines | 47.1 | 50.8 | 49.7* | 47.1 | 50.1 | 53.8* | 47.4* | 51.6* | 60.1* | 46.1 | 50.0 | 50.6 |
| small-no-ifma | 89.5 | 118.0 | 312* | 89.3 | 118.4 | 317* | 90.6* | 121.9* | 314* | 85.6 | 86.0 | 87.6* |
| small-avx2 | 75.6 | 107.5 | 310* | 75.6 | 108.5 | 308* | 76.6* | 109.1* | 316* | 70.6 | 75.1 | 77.2* |
| small-portable | 130.7 | 128.8 | 133.2* | 130.9 | 129.1 | 130.4* | 131.8* | 130.3* | 132.1* | 127.2 | 127.6 | 128.3 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.6* | 59.9 | 60.0 | 60.5* | 59.9 | 60.2* | 61.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 700 | 700 | 699 | 700 | 700 | 699 | 702 | 704 | 703* | 700 | 700 | 701 |
| small | 208 | 210 | 213* | 208 | 210 | 211* | 215* | 220* | 224* | 208 | 210 | 211 |
| small-narrow | 312 | 313 | 317 | 312 | 312 | 316* | 316 | 318* | 332* | 313 | 313 | 315 |
| small-no-routines | 250 | 252 | 255* | 250 | 252 | 253* | 252 | 255* | 265* | 251 | 252 | 253 |
| small-no-ifma | 476 | 505 | 701 | 476 | 505 | 699 | 480 | 510* | 702 | 473 | 473 | 483 |
| small-avx2 | 490 | 509 | 693 | 489 | 510 | 696 | 494 | 513* | 702* | 470 | 471 | 472 |
| small-portable | 625 | 614 | 602 | 623 | 613 | 601 | 627 | 618 | 605* | 596 | 596 | 598 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 59.4* | 59.9 | 60.1 | 60.4* | 60.0 | 60.0* | 62.1* | 60.0 | 60.0 | 60.1 |
| aws-lc | 972 | 974 | 981 | 971 | 975 | 987 | 976 | 980* | 998* | 994 | 995 | 1017 |
| small | 253 | 256 | 259* | 253 | 256 | 260* | 268* | 291* | 330* | 254 | 257 | 282* |
| small-narrow | 379 | 380 | 383 | 379 | 380 | 384 | 384* | 389* | 400* | 380 | 381 | 416* |
| small-no-routines | 300 | 302 | 307 | 300 | 302 | 304* | 308* | 333* | 348* | 301 | 303 | 335* |
| small-no-ifma | 564 | 592 | 782 | 564 | 593 | 785 | 571* | 602* | 800* | 561 | 569 | 603* |
| small-avx2 | 568 | 590 | 772 | 569 | 590 | 776 | 578* | 601* | 801* | 550 | 561 | 593* |
| small-portable | 769 | 760 | 741 | 768 | 760 | 747* | 773 | 764* | 754* | 747* | 776 | 799* |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.6* | 59.9 | 59.9 | 57.9* | 59.9 | 59.7 | 61.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 509 | 512 | 526 | 508 | 514 | 523 | 510 | 515* | 525* | 527 | 528 | 530* |
| small | 63.2 | 64.2 | 67.2* | 63.1 | 64.4 | 67.2* | 64.6* | 67.9* | 75.1* | 63.6 | 64.5 | 64.9* |
| small-narrow | 87.6 | 88.7 | 92.9* | 87.6 | 89.3 | 93.1* | 89.4* | 91.4* | 101.2* | 88.3 | 89.1 | 89.7* |
| small-no-routines | 66.6 | 68.3 | 69.5* | 66.6 | 68.9 | 72.0* | 68.6* | 72.1* | 84.9* | 67.1 | 67.8 | 68.6* |
| small-no-ifma | 116.7 | 145.7 | 344 | 116.7 | 145.7 | 340* | 118.1* | 147.6* | 344* | 113.4 | 114.3 | 115.8* |
| small-avx2 | 101.6 | 133.2 | 336* | 101.6 | 133.7 | 337* | 102.7* | 135.2* | 342* | 97.9 | 98.7 | 102.8* |
| small-portable | 166.9 | 166.8 | 164.7* | 167.0 | 166.9 | 163.6* | 168.3* | 169.5* | 168.6* | 159.6 | 160.3 | 161.9* |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 30.3 (31.3) | 23.3 (24.1) | 56.3 | 45.5 |
| small-narrow | 48.5 | 39.0 | 73.1 | 63.8 |
| small-no-routines | 30.3 (31.3) | 23.3 (24.1) | 56.3 | 45.5 |
| small-no-ifma | 80.4 | 56.2 | 118.2 (122.1) | 82.2 (85.0) |
| small-avx2 | 64.1 (76.1) | 48.8 (58.0) | 81.6 (96.9) | 63.9 (75.9) |
| small-portable | 104.6 | 82.5 | 143.4 | 127.3 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 124.3 | 101.1 | 7549 | 134.3 | 86.9 | 11075 |
| fiat-crypto | 176.3 | 172.9 | – | 168.8 | 101.1 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 31.8 | 145.0 | 54.2 | 198.2 | 23.8 | 76.1 | 26.6 | 118.7 |
| boringssl | 136.8 | 247 | 160.2 | 244 | – | – | – | – |
| openssl3 | 40.0 | 179.0 | 69.2 | 226 | – | – | – | – |
| rustcrypto | 131.7 | 491 | 152.1 | 546 | – | – | – | – |
| graviola | 36.9 | 181.8 | 55.6 | 205 | – | – | – | – |
| ring | – | – | 63.5 | 203 | – | – | – | – |
