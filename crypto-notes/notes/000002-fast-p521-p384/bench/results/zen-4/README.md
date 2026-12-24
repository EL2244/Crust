# Zen 4

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

AMD EPYC 9R14 (Zen 4, one thread per core) in a cloud virtual machine. All code ran at 3.6 to 3.7 GHz.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 461 | 1572 | 1582 | 1978 | – | 725 | 2208* | 462 | 2057 |
| aws-lc | 176.8 | 494 | 499 | 668 | 585 | 293 | 694 | 178.3 | 677 |
| boringssl | 1631* | 1635* | 1633* | 3156* | – | 1748* | 1774* | 1631* | 3263* |
| openssl3 | 2602 | 2607 | 2617 | – | 2105 | 2748 | 2237 | 2622 | 5233 |
| openssl3-nistp | 646 | 1345 | 1353 | – | 1680 | 786 | 1813 | 657 | 2017 |
| openssl4 | 2619 | 2627 | 2633 | – | 2107 | 2763 | 2240 | 2633 | 5256 |
| openssl4-nistp | 646 | 1346 | 1351 | – | 1680 | 786 | 1812 | 657 | 2016 |
| rustcrypto | 681 | 2712 | 2714 | – | 2969 | 746 | 2995 | 685 | 3397 |
| rustcrypto-fiat | 576 | 1931 | 1932 | – | 2089 | 763 | 2117 | 581 | 2516 |
| graviola | 488 | – | 509 | – | – | 532 | 970 | 493 | 1006 |
| ring | – | – | – | – | – | 1491 | 2687 | – | 2771 |
| small | 18.9 | – | 114.2 | – | – | 37.8 | 121.8 | 23.3 | 137.5 |
| small-narrow | 37.3 | – | 187.3 | – | – | 58.2 | 201 | 41.7 | 229 |
| small-no-routines | 22.3 | – | 114.2 | – | – | 40.8 | 121.8 | 26.5 | 140.4 |
| small-no-ifma | 44.0 | – | 259 | – | – | 66.2 | 283 | 48.2 | 307 |
| small-avx2 | 44.0 | – | 259 | – | – | 66.2 | 283 | 48.3 | 307 |
| small-portable | 95.4 | – | 530 | – | – | 121.2 | 582 | 99.4 | 629 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 469 / 510 | 1584 / 1639 | 741 / 854 | 2222* / 2309 |
| aws-lc | 179.4 / 230* | 501 / 555 | 298 / 365 | 696 / 727 |
| boringssl | 1634* / 1665* | 1636* / 1668* | 1753* / 1802* | 1780* / 1814* |
| openssl3 | 2615 / 2674 | 2630 / 2706 | 2761 / 2863 | 2244 / 2338 |
| openssl3-nistp | 649 / 692 | 1357 / 1421 | 794 / 890 | 1816 / 1888 |
| openssl4 | 2629 / 2699 | 2642 / 2724 | 2776 / 2879 | 2252 / 2343 |
| openssl4-nistp | 649 / 691 | 1357 / 1421 | 794 / 889 | 1817 / 1890 |
| rustcrypto | 682 / 715 | 2718 / 2753 | 747 / 805 | 3001 / 3036 |
| rustcrypto-fiat | 578 / 617 | 1934 / 1978 | 765 / 834 | 2118 / 2166 |
| graviola | 489 / 581 | 510 / 749 | 536 / 653 | 972 / 1105 |
| ring | – / – | – / – | 1497 / 1561 | 2694* / 2752* |
| small | 20.7 / 43.6 | 118.1 / 139.4* | 40.1 / 73.5* | 124.2 / 155.7* |
| small-narrow | 39.3 / 67.7 | 191.4 / 222 | 60.6 / 99.3* | 204 / 244 |
| small-no-routines | 24.1 / 47.7 | 118.1 / 138.5* | 43.1 / 74.2* | 124.2 / 155.6* |
| small-no-ifma | 46.8 / 71.9 | 264 / 285 | 69.1 / 102.6* | 286 / 318 |
| small-avx2 | 46.9 / 71.9* | 264 / 283 | 69.2 / 103.5* | 286 / 319 |
| small-portable | 97.1 / 118.5 | 533 / 558 | 123.6 / 154.5 | 585 / 617 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1* | 59.8* | 60.0 | 59.8 | 62.6* | 60.3 | 61.4* | 65.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 177.9 | 179.7 | 186.7* | 178.0 | 178.9 | 184.7* | 182.2* | 185.8* | 191.2* | 180.1 | 180.7 | 184.3 |
| small | 19.4 | 20.2* | 28.4* | 19.4 | 20.5* | ? | 24.0* | ? | ? | 19.6 | 20.0 | 22.8* |
| small-narrow | 37.7 | 39.6* | 44.0* | 37.7 | 39.1 | ? | 43.3* | 46.5* | ? | 38.1 | 38.5 | 41.7* |
| small-no-routines | 22.6 | 23.5* | 29.4* | 22.7 | 23.7* | ? | 28.6* | 32.3* | ? | 23.1 | 23.5 | 27.1* |
| small-no-ifma | 44.8 | 45.7* | 54.1* | 44.7 | 46.1 | 51.7* | 48.9* | 51.7* | ? | 46.0 | 46.5 | 49.9 |
| small-avx2 | 44.8 | 45.8* | 61.0* | 44.7 | 46.3 | 52.7* | 49.3* | 55.5* | ? | 46.0 | 46.4 | 49.8* |
| small-portable | 96.0 | 96.9 | 100.2* | 96.0 | 96.6 | 104.4* | 100.8* | 103.4* | 120.2* | 100.1 | 100.6 | 103.7 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.3* | 61.7* | 59.9 | 60.3* | 62.2* | 60.3 | 60.5* | 85.1* | 60.0 | 60.0 | 60.0 |
| aws-lc | 500 | 502 | 519* | 500 | 501 | 512* | 507 | 510* | 537* | 505 | 506 | 509 |
| small | 115.1 | 116.2 | 114.6* | 115.0 | 116.2 | 126.0* | 120.8* | 123.3* | ? | 115.3 | 115.9 | 118.9 |
| small-narrow | 188.4 | 189.9* | 209* | 188.1 | 190.6 | 200* | 195.2* | 201* | ? | 188.5 | 188.8 | 192.5 |
| small-no-routines | 115.2 | 117.0* | 118.8* | 115.0 | 116.7* | 124.9* | 120.4* | 123.5* | ? | 115.4 | 116.0 | 119.4 |
| small-no-ifma | 262 | 261 | 262* | 262 | 264 | 275* | 268 | 269 | ? | 263 | 263 | 267 |
| small-avx2 | 262 | 262 | 304* | 262 | 263 | 267* | 269 | 271* | ? | 263 | 263 | 267 |
| small-portable | 531 | 533 | 576* | 531 | 533 | 542* | 540 | 542 | 571* | 537 | 537 | 540 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.1 | 60.3* | 64.2* | 60.0 | 59.8* | 59.8* | 60.3 | 60.5* | 66.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 680 | 681 | 698* | 679 | 682 | 691* | 694 | 698 | 712* | 684 | 685 | 692 |
| small | 138.8 | 140.0 | 151.4* | 138.5 | 140.6* | 150.7* | 156.4* | 161.7* | 177.7* | 138.0 | 138.5 | 144.6 |
| small-narrow | 230 | 231 | 246* | 230 | 232 | 239* | 245* | 248* | 271* | 229 | 230 | 236 |
| small-no-routines | 141.4 | 142.4 | 155.3* | 141.5 | 142.7 | 150.4* | 152.4* | 156.6* | 178.0* | 140.9 | 141.5 | 146.6 |
| small-no-ifma | 311 | 311 | 317* | 311 | 313 | 319* | 323 | 328 | 345* | 312 | 312 | 317 |
| small-avx2 | 311 | 311 | 326* | 312 | 313 | 321* | 322 | 326 | 344* | 312 | 312 | 318 |
| small-portable | 632 | 633 | 640* | 632 | 633 | 636* | 645 | 650 | 667* | 636 | 638 | 642 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 66.5* | 60.0 | 60.3 | 61.7* | 60.4 | 61.0* | 61.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 295 | 298 | 307* | 295 | 298 | 314* | 302 | 308 | 329* | 298 | 301 | 307 |
| small | 38.6 | 40.4 | ? | 38.7 | 40.3* | 46.6* | 48.9* | 53.6* | 71.0* | 38.9 | 39.8 | 44.8* |
| small-narrow | 59.2 | 61.3 | ? | 59.2 | 60.3 | 71.8* | 67.9* | 71.4* | 91.4* | 59.4 | 60.3 | 65.0 |
| small-no-routines | 41.6 | 43.1* | ? | 41.7 | 43.7* | 48.5* | 50.6* | 55.4* | 69.9* | 42.0 | 42.9 | 47.5* |
| small-no-ifma | 67.4 | 68.6 | ? | 67.4 | 68.7* | 70.2* | 77.1* | 79.7* | 97.0* | 68.1 | 68.9 | 73.9 |
| small-avx2 | 67.6 | 68.7 | ? | 67.3 | 68.7* | 76.1* | 75.3* | 77.7* | 93.9* | 68.3 | 69.0 | 74.3 |
| small-portable | 122.3 | 123.5 | 131.9* | 122.3 | 122.8 | 132.0* | 129.2* | 130.0* | 143.8* | 123.6 | 124.3 | 128.3 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 2057* | 7705* | 7534* | 9375* | – | 2615* | 9865* | 1978* | 9534* |
| aws-lc | 284 | 839 | 842 | 1116 | 899 | 593 | 1207 | 285 | 1129 |
| boringssl | 3922* | 3915* | 3918* | 7546* | – | 4229* | 4273* | 3916* | 7855* |
| openssl3 | 6244 | 6242 | 6266 | – | 4758 | 6646 | 5132 | 6272 | 12534 |
| openssl3-nistp | 472 | 972 | 979 | – | 1249 | 858 | 1618 | 482 | 1463 |
| openssl4 | 6269 | 6269 | 6286 | – | 4750 | 6664 | 5130 | 6289 | 12570 |
| openssl4-nistp | 472 | 970 | 977 | – | 1251 | 858 | 1621 | 482 | 1463 |
| rustcrypto | 568 | 2125 | 2122 | – | 2274 | 668 | 2321 | 573 | 3101 |
| small | 35.7 | – | 188.3 | – | – | 57.0 | 202 | 40.6 | 229 |
| small-narrow | 62.1 | – | 305 | – | – | 86.6 | 330 | 67.0 | 372 |
| small-no-routines | 35.7 | – | 188.3 | – | – | 57.0 | 201 | 40.6 | 229 |
| small-no-ifma | 56.3 | – | 350 | – | – | 82.8 | 380 | 61.2 | 411 |
| small-avx2 | 56.2 | – | 350 | – | – | 82.7 | 380 | 61.0 | 411 |
| small-portable | 149.3 | – | 750 | – | – | 181.6 | 826 | 153.9 | 904 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 2068* / 2143* | 7549* / 7629* | 2599* / 2737* | 9888* / 9981* |
| aws-lc | 287 / 352 | 844 / 888 | 597 / 682 | 1210 / 1252 |
| boringssl | 3921* / 3958* | 3936* / 3961* | 4234* / 4279* | 4277* / 4301* |
| openssl3 | 6262 / 6326 | 6283 / 6356 | 6661 / 6757 | 5144 / 5232 |
| openssl3-nistp | 474 / 518 | 984 / 1044 | 865 / 964 | 1623 / 1694 |
| openssl4 | 6287 / 6350 | 6304 / 6381 | 6676 / 6781 | 5141 / 5228 |
| openssl4-nistp | 475 / 518 | 982 / 1044 | 865 / 962 | 1626 / 1694 |
| rustcrypto | 569 / 645 | 2125 / 2173 | 671 / 775 | 2330 / 2373 |
| small | 37.9 / 65.2* | 192.3 / 216 | 59.6 / 99.0* | 205 / 247 |
| small-narrow | 64.3 / 95.8 | 310 / 344 | 89.3 / 130.2* | 334 / 384 |
| small-no-routines | 37.9 / 66.1* | 192.1 / 215 | 59.7 / 98.3* | 205 / 246 |
| small-no-ifma | 59.9 / 102.7 | 355 / 381 | 86.4 / 136.1* | 383 / 428 |
| small-avx2 | 59.6 / 99.0 | 355 / 380 | 86.3 / 132.8* | 383 / 427 |
| small-portable | 151.3 / 172.3 | 754 / 778 | 184.1 / 216 | 831 / 868 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.8* | 66.3* | 59.9 | 60.2* | 60.7* | 60.5 | 60.4* | 60.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 286 | 286 | 295* | 285 | 286 | 308* | 294 | 296* | 336* | 287 | 288 | 292 |
| small | 36.3* | 37.6* | ? | 36.2 | 37.2* | 46.3* | 44.7* | 48.1* | 74.8* | 36.5 | 37.0 | 42.1 |
| small-narrow | 62.8* | 64.3* | ? | 62.7 | 63.9* | 73.4* | 75.3* | 78.4* | 86.4* | 63.1 | 63.6 | 68.4 |
| small-no-routines | 36.5* | 37.8* | ? | 36.2 | 37.7* | 54.4* | 47.0* | 49.0* | 67.3* | 36.5 | 37.0 | 42.1* |
| small-no-ifma | 57.1 | 58.0* | ? | 56.9 | 58.3* | 71.1* | 66.2* | 68.7* | 101.3* | 58.1 | 58.5 | 62.9 |
| small-avx2 | 57.2 | 58.0* | ? | 56.9 | 58.7 | 62.7* | 62.3* | 61.9* | 95.6* | 58.0 | 58.6 | 62.5 |
| small-portable | 150.4 | 151.6* | 160.2* | 149.9 | 151.1 | 159.9* | 158.1* | 161.6* | 201* | 157.3 | 158.0 | 161.2 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 61.0* | 61.4* | 60.0 | 59.9* | 69.4* | 60.3 | 59.9* | 60.2* | 60.0 | 60.0 | 60.0 |
| aws-lc | 844 | 847 | 854 | 847 | 848 | 859* | 855 | 858 | 862* | 850 | 850 | 854 |
| small | 189.7 | 190.9* | 203* | 189.5 | 192.7* | 208* | 198.1* | 202* | 220* | 188.9 | 189.4 | 193.1 |
| small-narrow | 307 | 308* | 317* | 307 | 309 | 313* | 320 | 325* | 333* | 306 | 307 | 311 |
| small-no-routines | 189.5 | 191.5* | 197.4* | 189.4 | 191.0 | 198.4* | 197.9* | 198.9* | 236* | 188.9 | 189.5 | 193.3 |
| small-no-ifma | 353 | 353 | 362* | 353 | 355 | 366* | 363 | 364 | 382* | 354 | 354 | 358 |
| small-avx2 | 353 | 352* | 361* | 354 | 354 | 353* | 360 | 361 | 365* | 354 | 354 | 358 |
| small-portable | 753 | 754 | 766 | 753 | 757 | 762* | 765 | 768 | 768* | 762 | 762 | 766 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.7 | 59.5* | 59.9 | 60.1* | 60.2* | 60.3 | 60.0* | 67.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1133 | 1134 | 1146 | 1133 | 1135 | 1147* | 1156 | 1161 | 1183 | 1138 | 1138 | 1145 |
| small | 230 | 232 | 244* | 230 | 232 | 251* | 260* | 259* | 277* | 229 | 230 | 237 |
| small-narrow | 375 | 376 | 389* | 374 | 376 | 391* | 407* | 402* | 426 | 372 | 374 | 382 |
| small-no-routines | 230 | 232 | 243* | 230 | 233 | 245* | 259 | 255 | 284* | 229 | 230 | 237 |
| small-no-ifma | 417* | 416* | 425* | 417* | 417* | 429* | 445* | 442* | 457* | 417* | 422* | 426* |
| small-avx2 | 415 | 415 | 423 | 415 | 417 | 430* | 440* | 434 | 458* | 415 | 417 | 424 |
| small-portable | 908 | 910 | 919 | 907 | 909 | 920* | 929 | 936 | 951 | 918 | 918 | 924 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9* | 59.4* | 59.9 | 59.9 | 60.2* | 60.4 | 59.6 | 64.4* | 60.0 | 60.0 | 60.0 |
| aws-lc | 595 | 597 | 607* | 594 | 597 | 608 | 609 | 613 | 630* | 599 | 600 | 606 |
| small | 57.8 | 59.8* | 68.2* | 57.9 | 59.5* | 70.4* | 75.8* | 78.5* | 94.8* | 58.1 | 59.1 | 66.1 |
| small-narrow | 87.5 | 89.3 | 101.1* | 87.5 | 89.5 | 101.3* | 103.9* | 106.9* | 137.8* | 87.5 | 88.4 | 94.6 |
| small-no-routines | 57.8 | 59.7* | 67.0* | 57.9 | 59.8* | 69.7* | 73.1* | 75.3* | 94.5* | 58.2 | 59.0 | 65.5 |
| small-no-ifma | 83.9* | 85.3* | 93.7* | 84.5 | 85.6* | 93.7* | 100.0* | 101.3* | 122.1* | 84.6* | 85.4* | 92.2* |
| small-avx2 | 83.8 | 85.3 | 91.6* | 84.1 | 85.7* | 93.2* | 94.4* | 96.9* | 117.7* | 84.5 | 85.3 | 91.9 |
| small-portable | 182.8 | 185.1 | 189.7* | 183.5 | 185.7 | 189.5* | 194.0* | 196.7* | 209* | 184.3 | 185.2 | 189.9 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 28.3 | 22.1 | 43.7 | 35.6 |
| small-narrow | 44.6 | 37.1 | 70.0 | 62.0 |
| small-no-routines | 28.3 | 22.1 | 43.8 | 35.6 |
| small-no-ifma | 60.0 | 43.9 | 74.9 | 56.2 |
| small-avx2 | 60.0 | 43.9 | 74.9 | 56.2 |
| small-portable | 125.6 | 94.8 | 176.3 | 148.7 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 116.9 | 106.9 | 6580 | 145.9 | 92.0 | 9837 |
| fiat-crypto | 214 | 193.3 | – | 181.2 | 120.0 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 30.2 | 159.2 | 53.0 | 184.7 | 26.6 | 87.9 | 29.6 | 132.0 |
| boringssl | 146.7 | 282 | 170.2 | 274 | – | – | – | – |
| openssl3 | 37.7 | 166.9 | 69.1 | 213 | – | – | – | – |
| rustcrypto | 229 | 865 | 256 | 963 | – | – | – | – |
| graviola | 36.3 | 163.5 | 54.3 | 187.8 | – | – | – | – |
| ring | – | – | 63.9 | 192.3 | – | – | – | – |
