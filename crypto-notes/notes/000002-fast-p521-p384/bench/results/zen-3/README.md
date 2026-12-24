# Zen 3

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

AMD EPYC 7R13 (Zen 3, two threads per core) in a cloud virtual machine. All code ran at 3.6 GHz, except after sleeps of 0.1 ms and more: there the control takes 25% longer, and the sleep columns include this. With pauses of 0.3 ms and more, calls were [slowed](../../../writeup/11-machine.md#zen), those in vector code most.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 466 | 1586 | 1592 | 2000 | – | 747 | 2244 | 468 | 2082 |
| aws-lc | 184.1 | 515 | 519 | 698 | 601 | 304 | 712 | 185.5 | 705 |
| boringssl | 1648* | 1649* | 1649* | 3210* | – | 1771* | 1773* | 1650* | 3303* |
| openssl3 | 2668 | 2670 | 2679 | – | 2170 | 2825 | 2308 | 2677 | 5340 |
| openssl3-nistp | 653 | 1345 | 1352 | – | 1684 | 794 | 1816 | 663 | 2019 |
| openssl4 | 2716 | 2711 | 2726 | – | 2211 | 2868 | 2352 | 2727 | 5447 |
| openssl4-nistp | 652 | 1345 | 1353 | – | 1685 | 794 | 1817 | 662 | 2018 |
| rustcrypto | 708 | 2818 | 2820 | – | 3081 | 773 | 3107 | 712 | 3531 |
| rustcrypto-fiat | 610 | 2044 | 2045 | – | 2203 | 806 | 2228 | 614 | 2659 |
| graviola | 499 | – | 520 | – | – | 543 | 987 | 503 | 1028 |
| ring | – | – | – | – | – | 1537 | 2757 | – | 2837 |
| small | 47.6 | – | 274 | – | – | 70.7 | 203 | 52.1 | 329 |
| small-no-routines | 47.5 | – | 275 | – | – | 70.7 | 296 | 52.0 | 326 |
| small-avx2 | 47.5 | – | 277 | – | – | 70.7 | 296 | 51.9 | 327 |
| small-portable | 98.3 | – | 533 | – | – | 125.2 | 585 | 102.0 | 634 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 477* / 508* | 1598 / 1635 | 758 / 852* | 2267* / 2337 |
| aws-lc | 186.7 / 221* | 522 / 557 | 310 / 362* | 715 / 739 |
| boringssl | 1649* / 1660* | 1651* / 1674* | 1773* / 1801* | 1777* / 1798* |
| openssl3 | 2685 / 2739 | 2708 / 2774 | 2842 / 2930 | 2336 / 2412 |
| openssl3-nistp | 656 / 681 | 1358 / 1399 | 804 / 877* | 1823 / 1871 |
| openssl4 | 2735 / 2794 | 2754 / 2821 | 2889 / 2975 | 2382 / 2456 |
| openssl4-nistp | 655 / 681 | 1358 / 1399 | 803 / 875* | 1824 / 1869 |
| rustcrypto | 710 / 735 | 2835 / 2854 | 777 / 824 | 3122 / 3142 |
| rustcrypto-fiat | 613 / 656 | 2046 / 2080 | 809 / 880* | 2246 / 2277 |
| graviola | 500 / 568* | 524 / 707* | 547 / 637* | 991 / 1094* |
| ring | – / – | – / – | 1540 / 1562 | 2760 / 2779 |
| small | 50.7 / 69.6* | 281 / 297 | 73.5 / 98.9* | 206 / 248* |
| small-no-routines | 50.8 / 70.0* | 278 / 296* | 73.9 / 98.6* | 300 / 324 |
| small-avx2 | 50.7 / 69.3* | 278 / 294* | 73.9 / 99.2* | 299 / 324* |
| small-portable | 100.0 / 117.8* | 538 / 555 | 127.2 / 152.7* | 591 / 614 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1* | 60.3* | 59.9 | 59.9* | 61.4* | 60.7 | 59.7* | 66.0* | 60.0 | 75.0 | 75.1 |
| aws-lc | 196.4* | 211* | 247* | 195.0* | 214* | 236* | 212* | 251* | 259* | 203* | 245* | 267* |
| small | 57.4* | 79.7* | 101.1* | 59.0* | 80.9* | 97.4* | 77.8* | 99.9* | 154.8* | 72.4* | 82.2* | 95.4* |
| small-no-routines | 58.9* | 79.9* | 97.1* | 57.9* | 81.7* | 98.3* | 81.8* | 99.9* | 132.8* | 72.7* | 67.6* | 98.3* |
| small-avx2 | 58.5* | 78.8* | 97.3* | 58.4* | 80.8* | 104.8* | 75.7* | 96.1* | 140.4* | 72.5* | 76.1* | 101.0* |
| small-portable | 101.0 | 105.9* | 117.4* | 100.8 | 108.4* | 123.1* | 114.3* | 125.6* | 148.6* | 105.9* | 127.2 | 140.8* |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8* | 63.1* | 59.9 | 59.7* | 59.6* | 60.3 | 60.2* | 68.8* | 60.0 | 75.0 | 75.1 |
| aws-lc | 521 | 521* | 530* | 521 | 521 | 532* | 539 | 554* | 591* | 523 | 652* | 666 |
| small | 278 | 364* | 508* | 278 | 379* | 490* | 295 | 461* | 577* | 272 | 486* | 593* |
| small-no-routines | 279* | 368* | 518* | 279* | 372* | 504* | 298 | 485* | 578* | 272 | 455* | 569* |
| small-avx2 | 279 | 377* | 501* | 279 | 373* | 493* | 299 | 467* | 587* | 272 | 486* | 552* |
| small-portable | 535 | 537 | 564* | 535 | 537 | 566* | 552 | 573* | 601* | 537 | 671* | 688* |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1 | 61.2* | 60.0 | 60.2 | 60.6* | 60.2 | 59.8* | 59.9* | 60.0 | 75.0 | 75.0 |
| aws-lc | 709 | 722 | 739 | 709 | 722 | 742 | 742 | 777 | 816* | 717 | 768 | 968* |
| small | 331 | 396* | 544* | 331 | 404* | 559* | 352* | 517* | 627* | 324 | 571* | 724* |
| small-no-routines | 330 | 403* | 545* | 331 | 408* | 546* | 355* | 524* | 632* | 325 | 568* | 723* |
| small-avx2 | 330 | 404* | 543* | 331 | 406* | 549* | 351* | 521* | 628* | 326 | 569* | 717* |
| small-portable | 636 | 641 | 653* | 636* | 640* | 653* | 660* | 678 | 720* | 641* | 659* | 845 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.0 | 60.3* | 59.9 | 60.3 | 59.6* | 60.3 | 60.7* | 54.6* | 60.0 | 75.0 | 75.0 |
| aws-lc | 309 | 332* | 367* | 310 | 336* | 358* | 329* | 381* | 405* | 317 | 402* | 454* |
| small | 77.0* | 96.6* | 107.1* | 77.3* | 101.8* | 109.0* | 97.9* | 123.7* | 141.8* | 89.0* | 111.1* | 136.8* |
| small-no-routines | 77.5* | 96.2* | 104.0* | 77.0* | 98.8* | 109.2* | 97.4* | 121.8* | 154.9* | 88.6* | 110.4* | 134.6* |
| small-avx2 | 77.2* | 95.6* | 106.4* | 77.5* | 97.9* | 108.5* | 98.9* | 123.1* | 137.9* | 88.7* | 111.5* | 133.1* |
| small-portable | 126.3 | 131.6* | 139.0* | 126.7 | 132.1* | 142.3* | 143.7* | 153.5* | 177.7* | 130.9* | 162.8* | 175.9* |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1958* | 7544* | 7456* | 9340* | – | 2611* | 9769* | 1968* | 9454* |
| aws-lc | 293 | 851 | 854 | 1145 | 923 | 610 | 1234 | 294 | 1155 |
| boringssl | 4028* | 4027* | 4035* | 7766* | – | 4337* | 4354* | 4032* | 8081* |
| openssl3 | 6396 | 6396 | 6412 | – | 4897 | 6811 | 5274 | 6410 | 12786 |
| openssl3-nistp | 480 | 981 | 988 | – | 1264 | 870 | 1638 | 490 | 1479 |
| openssl4 | 6467 | 6478 | 6497 | – | 4939 | 6880 | 5326 | 6492 | 12966 |
| openssl4-nistp | 480 | 982 | 988 | – | 1264 | 869 | 1640 | 490 | 1481 |
| rustcrypto | 580 | 2148 | 2158 | – | 2291 | 691 | 2338 | 593 | 3137* |
| small | 59.2 | – | 277 | – | – | 86.4 | 312 | 63.4 | 342 |
| small-no-routines | 59.1 | – | 364 | – | – | 86.4 | 390 | 63.6 | 427 |
| small-avx2 | 59.1 | – | 360 | – | – | 86.4 | 390 | 63.6 | 427 |
| small-portable | 153.8 | – | 760 | – | – | 187.3 | 840 | 157.7 | 918 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1959* / 2014* | 7473* / 7514* | 2643* / 2739* | 9812* / 9932* |
| aws-lc | 296 / 351* | 856 / 885 | 617 / 688* | 1237 / 1268 |
| boringssl | 4034* / 4058* | 4060* / 4069* | 4380* / 4411* | 4374* / 4410* |
| openssl3 | 6422 / 6489 | 6448 / 6509 | 6837 / 6944 | 5314 / 5381 |
| openssl3-nistp | 483 / 508* | 993 / 1034 | 881 / 954 | 1645 / 1694 |
| openssl4 | 6494 / 6575 | 6535 / 6601 | 6912 / 7003 | 5356 / 5429 |
| openssl4-nistp | 483 / 508* | 993 / 1034* | 879 / 957 | 1645 / 1701 |
| rustcrypto | 583 / 650* | 2176 / 2209 | 695 / 781* | 2356 / 2398 |
| small | 62.8 / 89.1* | 282 / 329* | 90.9 / 123.3* | 319 / 382* |
| small-no-routines | 62.6 / 88.4* | 367 / 385 | 90.3 / 122.7* | 397 / 426 |
| small-avx2 | 62.5 / 88.1* | 367 / 386 | 90.4 / 122.5* | 396 / 425 |
| small-portable | 155.9 / 176.2* | 765 / 784 | 190.0 / 218* | 847 / 871 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.7* | 59.7* | 60.0 | 60.2 | 68.9* | 60.4 | 59.9* | 61.5* | 60.0 | 75.0 | 75.1 |
| aws-lc | 312 | 354* | 421* | 311* | 353* | 421* | 335* | 429* | 445* | 325* | 422* | 490* |
| small | 63.5* | 89.4* | 107.5* | 64.0* | 89.3* | ? | 92.2* | 121.9* | 137.9* | 82.2* | 102.4* | 131.7* |
| small-no-routines | 63.7* | 88.0* | 110.0* | 63.2* | 89.2* | ? | 100.8* | 130.3* | 162.8* | 82.0* | 97.8* | 133.0* |
| small-avx2 | 64.0* | 90.2* | 101.8* | 63.0* | 90.8* | ? | 93.3* | 121.5* | 152.8* | 82.0* | 100.6* | 132.9* |
| small-portable | 155.7 | 169.7* | 189.7* | 156.0 | 171.2* | 196.8* | 179.1* | 207* | 245* | 161.9 | 202* | 229* |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.1* | 64.3* | 60.0 | 60.3* | 58.5* | 60.8 | 58.3* | 67.2* | 60.0 | 75.0 | 75.0 |
| aws-lc | 854 | 858 | 870* | 858 | 858 | 898* | 876 | 882* | 936* | 859 | 991* | 1081* |
| small | 279 | 346* | 447* | 280 | 342* | 446* | 307* | 456* | 546* | 279 | 433* | 482* |
| small-no-routines | 365 | 421* | 540* | 365 | 422* | 554* | 386 | 524* | 619* | 361 | 538* | 604* |
| small-avx2 | 364 | 424* | 555* | 365 | 417* | 550* | 385 | 533* | 609* | 362 | 544* | 607* |
| small-portable | 762 | 769 | 807* | 763 | 767 | 801* | 787 | 808* | 854* | 765 | 886* | 989* |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 59.4* | 60.0 | 59.9* | 58.8* | 60.6 | 60.6* | 69.7* | 60.0 | 75.0 | 75.0 |
| aws-lc | 1161 | 1181 | 1248* | 1165 | 1185 | 1229* | 1208 | 1246* | 1350* | 1181 | 1275* | 1557* |
| small | 342 | 390* | 528* | 344 | 393* | 512* | 395* | 525* | 626* | 347 | 486* | 654* |
| small-no-routines | 428 | 461* | 635* | 429 | 456* | 604* | 468* | 591* | 686* | 428 | 632* | 791* |
| small-avx2 | 428 | 463* | 622* | 430 | 457* | 608* | 466 | 588* | 700* | 428 | 581* | 734* |
| small-portable | 917 | 926 | 966* | 920 | 925 | 956* | 961 | 980 | 1047* | 925 | 1044* | 1214* |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 60.0 | 60.2* | 59.9 | 60.4* | 62.5* | 60.3 | 59.9* | 51.4* | 60.0 | 75.0 | 75.0 |
| aws-lc | 620 | 656* | 772* | 623 | 648* | 762* | 656 | 792* | 848* | 634 | 801* | 955* |
| small | 89.8* | 115.9* | 133.9* | 89.6* | 116.6* | 127.9* | 124.5* | 155.5* | 199.3* | 102.6* | 128.7* | 164.3* |
| small-no-routines | 89.6* | 114.5* | 140.1* | 89.9* | 113.6* | 133.1* | 121.7* | 157.4* | 222* | 102.5* | 128.7* | 163.2* |
| small-avx2 | 89.9* | 114.2* | 137.5* | 89.9* | 113.7* | 137.3* | 121.9* | 153.7* | 193.8* | 102.7* | 127.8* | 160.2* |
| small-portable | 188.4 | 200* | 217* | 188.9 | 199.7* | 219* | 213* | 240* | 292* | 194.3 | 244* | 271* |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 62.8 | 47.8 | 77.3 | 59.2 |
| small-no-routines | 62.9 | 47.8 | 77.1 | 59.3 |
| small-avx2 | 63.0 | 47.8 | 77.1 | 59.2 |
| small-portable | 127.9 | 97.9 | 180.5 | 153.1 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 110.0 | 109.5 | 6603 | 149.0 | 108.9 | 9903 |
| fiat-crypto | 229 | 204 | – | 180.2 | 118.8 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 30.9 | 164.6 | 54.0 | 192.7 | 26.0 | 88.8 | 29.1 | 132.3 |
| boringssl | 147.3 | 292 | 171.1 | 284 | – | – | – | – |
| openssl3 | 39.1 | 172.6 | 71.9 | 219 | – | – | – | – |
| rustcrypto | 242 | 905 | 271 | 1001 | – | – | – | – |
| graviola | 37.1 | 167.6 | 54.2 | 193.3 | – | – | – | – |
| ring | – | – | 63.7 | 196.4 | – | – | – | – |
