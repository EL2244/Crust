# Zen 5

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

AMD EPYC 9R45 (Zen 5, one thread per core) in a cloud virtual machine. All code ran at about 4.5 GHz. A read of twice the L2 cache does not displace all of it on this core, so the [sets of scenarios](../../README.md#running-it) with other libraries read four times its size (`-L 2048`).

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 374 | 1256 | 1262 | 1584 | – | 582 | 1764 | 373 | 1641 |
| aws-lc | 147.2 | 404 | 407 | 547 | 471 | 241 | 557 | 148.7 | 556 |
| boringssl | 1222 | 1221 | 1223 | 2361 | – | 1315 | 1312 | 1222 | 2449 |
| openssl3 | 2200 | 2157* | 2204* | – | 1726* | 2280* | 1871* | 2170* | 4365* |
| openssl3-nistp | 519 | 1076 | 1080 | – | 1346 | 630 | 1449 | 527 | 1609 |
| openssl4 | 2052 | 2057 | 2058 | – | 1711 | 2168 | 1818 | 2062 | 4125 |
| openssl4-nistp | 519 | 1075 | 1082 | – | 1346 | 629 | 1452 | 527 | 1609 |
| rustcrypto | 456 | 1835 | 1836 | – | 2019 | 503 | 2040 | 459 | 2298 |
| rustcrypto-fiat | 468 | 1566 | 1567 | – | 1689 | 623 | 1711 | 471 | 2040 |
| graviola | 414* | – | 433* | – | – | 452* | 824* | 417* | 850* |
| ring | – | – | – | – | – | 1126 | 2025 | – | 2088 |
| small | 15.4 | – | 87.4 | – | – | 31.3 | 94.0 | 18.2 | 105.8 |
| small-narrow | 35.0 | – | 185.0 | – | – | 51.9 | 202 | 37.7 | 223 |
| small-no-routines | 15.4 | – | 87.4 | – | – | 31.3 | 94.0 | 18.2 | 105.8 |
| small-no-ifma | 42.8 | – | 266 | – | – | 60.5 | 291 | 45.8 | 312 |
| small-avx2 | 42.9 | – | 266 | – | – | 60.6 | 291 | 45.8 | 312 |
| small-portable | 75.3 | – | 409 | – | – | 97.4 | 448 | 78.2 | 488 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 382 / 448* | 1265 / 1376 | 598 / 797* | 1776 / 1934 |
| aws-lc | 150.2 / 226* | 412 / 509* | 246 / 350* | 560 / 614 |
| boringssl | 1223 / 1260 | 1225 / 1265 | 1319 / 1378 | 1314 / 1357 |
| openssl3 | 2194 / 2259* | 2208* / 2217* | 2304* / 2450* | 1898 / 1979 |
| openssl3-nistp | 521 / 585 | 1084 / 1166 | 639 / 776 | 1454 / 1555 |
| openssl4 | 2054 / 2145 | 2068 / 2172 | 2178 / 2315 | 1826 / 1935 |
| openssl4-nistp | 521 / 585 | 1084 / 1170 | 639 / 775 | 1455 / 1553 |
| rustcrypto | 458 / 511* | 1837 / 1891 | 507 / 593* | 2044 / 2104 |
| rustcrypto-fiat | 472 / 545* | 1571 / 1648 | 628 / 764* | 1715 / 1801 |
| graviola | 425* / 658* | 463* / 1032* | 467* / 741* | 838* / 1139* |
| ring | – / – | – / – | 1130 / 1229 | 2028 / 2103 |
| small | 18.3* / 46.8* | 92.0 / 132.2* | 34.7* / 81.9* | 97.8 / 146.8* |
| small-narrow | 37.8* / 74.4* | 189.7 / 231* | 55.9* / 108.7* | 206 / 254* |
| small-no-routines | 18.1* / 46.6* | 92.3 / 131.1* | 35.1* / 83.6* | 97.8 / 145.4* |
| small-no-ifma | 45.9 / 72.0* | 270 / 297 | 64.1 / 103.9* | 294 / 326 |
| small-avx2 | 45.7 / 70.6* | 270 / 298 | 64.1 / 105.1* | 294 / 324 |
| small-portable | 77.1 / 107.0 | 412 / 445 | 99.9 / 143.9* | 451 / 487 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.1 | 63.2* | 60.0 | 60.1 | 66.4* | 60.0 | 60.0 | 62.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 147.8 | 148.4 | 146.6* | 147.7 | 148.4 | 159.2* | 148.4 | 148.8 | 166.3* | 148.6 | 149.2 | 149.9 |
| small | 15.7 | 15.9* | ? | 15.6* | 16.1* | ? | 16.5* | 17.8* | ? | 16.3 | 16.6* | 16.8* |
| small-narrow | 35.2 | 35.2 | ? | 35.2 | 35.5 | ? | 35.9* | 36.9* | ? | 35.6 | 35.9 | 36.1 |
| small-no-routines | 15.6 | 15.7* | ? | 15.6 | 15.7* | ? | 16.3* | 17.1* | ? | 16.3 | 16.5 | 16.7 |
| small-no-ifma | 43.2 | 43.4 | ? | 43.2 | 43.3* | ? | 43.8* | 44.3* | ? | 43.9 | 44.2 | 44.4 |
| small-avx2 | 43.2 | 43.6 | ? | 43.1 | 43.9* | ? | 43.9* | 44.8* | 57.0* | 43.8 | 44.2 | 44.5 |
| small-portable | 75.6 | 75.8 | 76.7* | 75.6 | 75.8 | ? | 76.2 | 76.6 | 83.3* | 79.5 | 79.8 | 80.2 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.6* | 64.0* | 60.0 | 60.1 | 61.3* | 60.0 | 60.1* | 63.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 408 | 409 | 416* | 410 | 410 | 416* | 410 | 411 | 419* | 410 | 411 | 412 |
| small | 87.4 | 88.0 | 92.5* | 87.6 | 88.2* | 91.0* | 89.6* | 90.5* | 97.5* | 88.1 | 88.7 | 89.7 |
| small-narrow | 185.0 | 186.0 | 192.6* | 185.2 | 185.6 | 189.5* | 187.0 | 188.0 | 199.0* | 185.5 | 186.1 | 187.2 |
| small-no-routines | 87.6 | 88.8 | 91.9* | 87.6 | 88.4 | 93.7* | 89.7* | 91.0* | 94.4* | 88.1 | 88.8 | 89.7 |
| small-no-ifma | 266 | 266 | 277* | 266 | 266 | 270* | 268 | 268 | 267* | 266 | 267 | 268 |
| small-avx2 | 266 | 266 | 272* | 266 | 266 | 266* | 267 | 268 | 280* | 266 | 267 | 268 |
| small-portable | 409 | 409 | 413* | 409 | 410 | 414* | 411 | 411 | 423* | 414 | 414 | 416 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.2 | 67.3* | 59.9 | 60.2* | 62.8* | 60.0 | 60.2 | 65.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 557 | 557 | 566* | 556 | 557 | 563* | 559 | 559 | 580* | 559 | 559 | 560 |
| small | 106.4 | 106.6 | ? | 106.1 | 106.8 | 114.6* | 117.1* | 113.2* | 131.8* | 106.8 | 106.8 | 107.7 |
| small-narrow | 224* | 224* | 232* | 224* | 225* | 232* | 230* | 230* | 250* | 224* | 224* | 225* |
| small-no-routines | 106.3 | 106.5 | ? | 106.2 | 107.2 | 109.9* | 121.8* | 116.3* | 132.9* | 106.7 | 107.0 | 107.7 |
| small-no-ifma | 312 | 312 | 312* | 312 | 313 | 312* | 317 | 316 | 328* | 313 | 313 | 313 |
| small-avx2 | 312 | 313 | 317* | 312 | 313 | 315* | 319* | 318 | 334* | 313 | 313 | 314 |
| small-portable | 488 | 488 | 502 | 488 | 489 | 492* | 494 | 495 | 513* | 492 | 493 | 494 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8* | 70.4* | 59.9 | 60.1* | 69.8* | 59.9 | 59.5* | 67.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 242 | 244 | 250* | 243 | 243 | 249* | 243* | 245* | 249* | 243 | 244 | 244 |
| small | 31.6 | 32.3* | ? | 31.7 | 32.0* | ? | 34.2* | 35.5* | ? | 32.0 | 32.9 | 33.3 |
| small-narrow | 52.3 | 52.8* | ? | 52.4 | 53.1* | ? | 53.9* | 55.0* | ? | 52.6 | 53.5 | 53.8 |
| small-no-routines | 31.7 | 32.2* | ? | 31.7 | 32.3* | ? | 34.5* | 36.2* | ? | 32.1 | 32.9 | 33.3 |
| small-no-ifma | 60.8 | 61.1 | ? | 60.9 | 61.6* | ? | 62.0* | 63.1* | ? | 61.4 | 62.3 | 62.6 |
| small-avx2 | 61.1 | 62.2* | ? | 61.2 | 61.8* | ? | 62.7* | 63.6* | ? | 61.5 | 62.4 | 62.8 |
| small-portable | 97.9 | 98.4 | ? | 98.0 | 99.2 | ? | 99.3* | 100.6* | ? | 98.8 | 99.5 | 100.1 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1349* | 5510* | 6437* | 6654* | – | 2130* | 8383* | 1633* | 8133* |
| aws-lc | 244 | 668 | 670 | 904 | 750 | 483 | 987 | 245 | 915 |
| boringssl | 3039 | 3038 | 3039 | 5830 | – | 3279 | 3298 | 3039 | 6071 |
| openssl3 | 5093 | 5068 | 5111* | – | 3846 | 5338 | 4190 | 5087 | 10084* |
| openssl3-nistp | 373 | 719 | 726 | – | 944 | 676 | 1237 | 381 | 1103 |
| openssl4 | 4884 | 4896 | 4908 | – | 3793 | 5205 | 4092 | 4900 | 9821 |
| openssl4-nistp | 381 | 723 | 729 | – | 955 | 684 | 1250 | 389* | 1121 |
| rustcrypto | 448 | 1656 | 1657* | – | 1769 | 522 | 1808 | 452 | 2232 |
| small | 19.7 | – | 126.1 | – | – | 38.1 | 137.1 | 22.8 | 149.2 |
| small-narrow | 57.2 | – | 291 | – | – | 76.8 | 318 | 60.3 | 352 |
| small-no-routines | 23.1 | – | 126.0 | – | – | 41.3 | 137.1 | 26.5 | 152.9 |
| small-no-ifma | 54.2 | – | 361 | – | – | 75.5 | 390 | 57.4 | 418 |
| small-avx2 | 54.2 | – | 361 | – | – | 75.4 | 390 | 57.4 | 418 |
| small-portable | 123.2 | – | 591 | – | – | 151.0 | 651 | 126.4 | 718 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1363* / 1465* | 6455* / 6574* | 2151* / 2357* | 8416* / 8595* |
| aws-lc | 248 / 345* | 673 / 735 | 488 / 617 | 994 / 1063 |
| boringssl | 3041 / 3081 | 3045 / 3090 | 3287 / 3349 | 3308 / 3349 |
| openssl3 | 5095 / 5170 | 5014* / 5136 | 5367 / 5544 | 4201 / 4308 |
| openssl3-nistp | 376 / 436 | 729 / 806 | 684 / 821* | 1247 / 1345 |
| openssl4 | 4893 / 4998 | 4915 / 5020 | 5218 / 5358 | 4100 / 4218 |
| openssl4-nistp | 378 / 440 | 734 / 814 | 692 / 828 | 1257 / 1355 |
| rustcrypto | 452 / 542* | 1659* / 1742* | 525 / 660* | 1814 / 1902 |
| small | 22.9* / 54.1* | 132.0* / 183.5* | 42.5* / 92.8* | 142.5 / 216* |
| small-narrow | 61.2 / 102.5* | 298 / 343* | 81.9 / 139.3* | 323 / 382* |
| small-no-routines | 26.6* / 69.5* | 131.8 / 181.9* | 45.8* / 107.2* | 141.7 / 215 |
| small-no-ifma | 57.7 / 96.1* | 365 / 398 | 80.0 / 133.7* | 394 / 440 |
| small-avx2 | 57.8 / 95.5* | 365 / 401 | 79.6 / 132.7* | 394 / 443 |
| small-portable | 125.1 / 158.4 | 595 / 631 | 153.9 / 201* | 653 / 700 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.3* | 64.2* | 59.9 | 60.0 | 61.7* | 60.0 | 60.1 | 64.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 245 | 245 | 253* | 244 | 245 | 242* | 245 | 246 | 254* | 245 | 245 | 247 |
| small | 19.9* | 20.0* | ? | 19.9* | 19.9* | ? | 22.6* | 24.4* | ? | 20.3* | 20.3* | 20.5* |
| small-narrow | 57.4 | 58.0* | ? | 57.5 | 58.0 | 64.3* | 58.9* | 60.7* | ? | 57.9 | 58.4 | 58.8 |
| small-no-routines | 23.4 | 23.8* | ? | 23.4 | 23.4* | ? | 24.4* | 25.9* | ? | 24.1 | 24.4 | 24.6 |
| small-no-ifma | 54.4 | 54.9* | ? | 54.5 | 54.6* | 55.7* | 56.1* | 57.1* | ? | 55.1 | 55.4 | 55.7 |
| small-avx2 | 54.5 | 55.0* | ? | 54.4 | 55.1 | 56.1* | 55.5* | 56.4* | ? | 55.1 | 55.5 | 55.7 |
| small-portable | 123.7 | 124.0 | 129.2* | 123.6 | 123.8 | 126.9* | 124.4 | 125.2* | 129.4* | 130.5 | 130.9 | 131.5 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.3 | 65.5* | 59.9 | 59.5 | 61.9* | 59.9 | 59.8* | 60.1* | 60.0 | 60.0 | 60.0 |
| aws-lc | 671 | 672 | 675* | 672 | 671 | 674* | 673 | 673 | 679 | 673 | 675 | 676 |
| small | 126.4 | 126.9 | 130.1* | 126.3 | 126.7 | 132.9* | 130.7* | 129.5* | 135.8* | 126.7 | 127.6 | 128.3 |
| small-narrow | 292 | 293 | 302* | 291 | 291 | 300* | 295 | 294 | 305* | 292 | 292 | 293 |
| small-no-routines | 126.4 | 126.5 | 132.2* | 126.2 | 126.6 | 128.6* | 130.1* | 129.7* | 143.7* | 126.8 | 127.4 | 128.2 |
| small-no-ifma | 361 | 362 | 362* | 361 | 361 | 362* | 362 | 363 | 369* | 362 | 362 | 363 |
| small-avx2 | 361 | 362 | 362* | 361 | 362 | 366* | 363 | 364 | 377* | 362 | 362 | 363 |
| small-portable | 591 | 592 | 599* | 591 | 592 | 593* | 592 | 593 | 593* | 599 | 600 | 601 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.6* | 66.6* | 59.9 | 60.1* | 66.7* | 59.9 | 59.8* | 62.5* | 60.0 | 60.0 | 60.1 |
| aws-lc | 916 | 917 | 925* | 916 | 917 | 946* | 919 | 922 | 941* | 918 | 919 | 919 |
| small | 149.6 | 149.3* | 157.8* | 149.9 | 149.4* | 151.7* | 181.5* | 168.7* | 182.3* | 149.2 | 150.0 | 151.0 |
| small-narrow | 353 | 353 | 364* | 353 | 351 | 366* | 368* | 361* | 380* | 352 | 353 | 354 |
| small-no-routines | 153.3 | 154.2* | 160.2* | 153.4 | 152.9* | 157.9* | 179.1* | 167.6* | 180.5* | 153.4 | 153.8 | 154.7 |
| small-no-ifma | 419 | 419 | 424* | 419 | 419 | 423* | 433* | 426 | 437* | 420 | 419 | 421 |
| small-avx2 | 419 | 419 | 423* | 420 | 421 | 429* | 432 | 427 | 450* | 420 | 420 | 421 |
| small-portable | 719 | 720 | 729* | 718 | 719 | 725* | 725 | 724 | 727* | 726 | 726 | 728 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.4* | 55.7* | 59.9 | 60.6* | 69.0* | 60.0 | 60.2 | 56.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 485 | 486 | 493* | 485 | 486 | 485* | 487 | 489 | 499* | 485 | 486 | 486 |
| small | 38.7 | 39.5* | ? | 38.6 | 39.6* | ? | 44.7* | 43.9* | ? | 38.7 | 38.7 | 39.7 |
| small-narrow | 77.4 | 78.2 | ? | 77.3 | 77.6 | ? | 79.1* | 80.4* | 90.1* | 77.4 | 77.6 | 78.7 |
| small-no-routines | 41.7 | 42.2 | ? | 41.8 | 42.1* | ? | 48.5* | 46.5* | ? | 41.8 | 41.9 | 43.0 |
| small-no-ifma | 76.2 | 76.8 | 86.3* | 76.0 | 76.7 | ? | 78.2* | 78.5* | 88.9* | 76.1 | 76.2 | 77.4 |
| small-avx2 | 76.1 | 77.2 | ? | 75.9 | 76.3* | ? | 78.3* | 79.5* | 94.3* | 76.0 | 76.2 | 77.3 |
| small-portable | 151.7 | 151.9 | 158.7* | 151.7 | 152.6 | ? | 152.8* | 153.3* | 169.1* | 152.2 | 152.4 | 153.6 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 20.3 | 15.4 | 28.6 | 23.1 |
| small-narrow | 43.2 | 34.9 | 65.1 | 57.1 |
| small-no-routines | 20.2 | 15.3 | 28.6 | 23.1 |
| small-no-ifma | 58.8 | 42.7 | 72.0 | 54.1 |
| small-avx2 | 58.8 | 42.7 | 72.0 | 54.1 |
| small-portable | 95.7 | 74.8 | 139.1 | 122.7 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 84.5 | 76.9 | 5663 | 106.8 | 79.3 | 8547 |
| fiat-crypto | 161.9 | 157.5 | – | 132.8 | 93.8 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 24.8 | 122.5 | 45.2 | 149.6 | 19.5 | 67.9 | 22.1 | 99.6* |
| boringssl | 120.4 | 227 | 141.0 | 226 | – | – | – | – |
| openssl3 | 30.3 | 132.0 | 57.2 | 170.4 | – | – | – | – |
| rustcrypto | 140.0 | 510 | 162.3 | 573 | – | – | – | – |
| graviola | 29.8* | 146.8 | 44.8 | 163.2 | – | – | – | – |
| ring | – | – | 51.9 | 153.0 | – | – | – | – |
