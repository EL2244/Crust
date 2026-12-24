# Zen 2

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

AMD EPYC 7R32 (Zen 2, two threads per core) in a cloud virtual machine. All code ran at 3.15 to 3.3 GHz. With pauses of 0.3 ms and more, calls were [slowed](../../../writeup/11-machine.md#zen), those in vector code most.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 589 | 1979* | 1999* | 2548* | – | 891* | 2784* | 595* | 2613* |
| aws-lc | 191.8 | 542 | 547 | 729 | 630 | 314 | 742 | 193.2 | 740 |
| boringssl | 1727 | 1725 | 1724 | 3334 | – | 1849 | 1860 | 1730 | 3439 |
| openssl3 | 2930 | 2931 | 2942 | – | 2432 | 3083 | 2579* | 2937 | 5886 |
| openssl3-nistp | 809 | 1668 | 1675 | – | 2086 | 955 | 2223 | 820 | 2498 |
| openssl4 | 3066 | 3064 | 3082 | – | 2527 | 3221 | 2658* | 3073 | 6159 |
| openssl4-nistp | 809 | 1668 | 1675 | – | 2084 | 958 | 2227 | 820 | 2496 |
| rustcrypto | 598 | 2378 | 2382 | – | 2589 | 664 | 2617 | 602 | 2984 |
| rustcrypto-fiat | 686 | 2222 | 2226 | – | 2395 | 926 | 2418 | 689 | 2914 |
| graviola | 534* | – | 558* | – | – | 586* | 1060* | 539* | 1100* |
| ring | – | – | – | – | – | 1524 | 2743 | – | 2831 |
| small | 63.1 | – | 333 | – | – | 87.9 | 230 | 66.5 | 400 |
| small-no-routines | 63.1 | – | 347 | – | – | 88.0 | 385 | 66.1 | 414 |
| small-avx2 | 63.1 | – | 345 | – | – | 88.0 | 384 | 66.2 | 413 |
| small-portable | 107.5 | – | 572 | – | – | 137.1 | 630 | 110.8 | 683 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 598 / 801* | 2021* / 2921* | 901* / 1397* | 2815* / 3924* |
| aws-lc | 194.4 / 240 | 549 / 595 | 317 / 372 | 745 / 770 |
| boringssl | 1729 / 1743 | 1729 / 1744 | 1852 / 1893 | 1862 / 1876 |
| openssl3 | 2944 / 3001 | 2968 / 3023 | 3107 / 3187 | 2599 / 2666 |
| openssl3-nistp | 811 / 843 | 1680 / 1726 | 963 / 1038 | 2241 / 2287 |
| openssl4 | 3084 / 3135 | 3105 / 3158 | 3247 / 3325 | 2689 / 2750 |
| openssl4-nistp | 811 / 844 | 1682 / 1724 | 966 / 1045 | 2243 / 2294 |
| rustcrypto | 600 / 635 | 2399 / 2424 | 666 / 714 | 2630 / 2657 |
| rustcrypto-fiat | 688 / 752 | 2238 / 2277 | 929 / 1016 | 2430 / 2479 |
| graviola | 537* / 632* | 563* / 817* | 590* / 697* | 1065* / 1190* |
| ring | – / – | – / – | 1529 / 1546 | 2757 / 2779 |
| small | 66.2 / 91.5* | 338 / 372 | 91.6 / 122.8* | 234 / 299* |
| small-no-routines | 66.1 / 90.6* | 353 / 370 | 91.3 / 120.2* | 389 / 420 |
| small-avx2 | 66.1 / 91.0* | 353 / 370 | 91.5 / 121.4* | 389 / 421 |
| small-portable | 110.2 / 133.1* | 576 / 596 | 139.8 / 168.0 | 633 / 668 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.7* | 65.2* | 59.9 | 59.8* | 60.5* | 60.3 | 57.5* | 69.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 198.6* | 265* | 268* | 197.3* | 265* | 268* | 207* | 264* | 319* | 202* | 255 | 268* |
| small | 91.6* | 104.1* | 114.4* | 92.3* | 103.4* | 116.2* | 97.4* | 114.2* | ? | 93.7* | 99.8* | 109.2* |
| small-no-routines | 91.3* | 104.2* | 112.4* | 91.9* | 102.9* | 111.4* | 100.4* | 118.1* | ? | 94.0* | 99.6* | 108.5* |
| small-avx2 | 91.5* | 103.8* | 115.9* | 91.8* | 103.0* | 105.6* | 99.6* | 114.5* | ? | 94.2* | 99.9* | 109.3* |
| small-portable | 120.5 | 132.5* | 141.8* | 120.8* | 131.5* | 134.3* | 128.3* | 143.7* | ? | 122.2* | 130.6* | 140.4* |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.5* | 51.9* | 60.1 | 61.2* | 56.6* | 60.2* | 59.3* | 67.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 555 | 771* | 806* | 555 | 767 | 794* | 569* | 759* | 844* | 554 | 680 | 715* |
| small | 343 | 437* | 449* | 343 | 428* | 446* | 358* | 452* | 528* | 346 | 374* | 404* |
| small-no-routines | 354* | 582* | 603* | 354 | 579* | 608* | 369* | 587* | 679* | 357* | 520 | 537* |
| small-avx2 | 354* | 588* | 598* | 353* | 578 | 607* | 368* | 586* | 640* | 357* | 512* | 543* |
| small-portable | 579 | 707* | 710* | 579 | 696* | 707* | 595* | 706* | 745* | 584 | 640* | 669* |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.4* | 56.3* | 59.9* | 59.1* | 67.8* | 60.7* | 62.1* | 51.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 745 | 845* | 937* | 743* | 846* | 943* | 773 | 841* | 983* | 746 | 851* | 874* |
| small | 406 | 470* | 487* | 405* | 472* | 498* | 439* | 501* | 546* | 407 | 453* | 471* |
| small-no-routines | 416 | 573* | 629* | 416* | 576* | 617* | 440* | 587* | 643* | 419 | 567* | 579* |
| small-avx2 | 416 | 576* | 617* | 416* | 578* | 607* | 438* | 562* | 620* | 418 | 556* | 571* |
| small-portable | 687 | 736* | 774* | 689* | 730* | 765* | 710* | 750* | 786* | 690 | 742* | 755* |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9* | 59.6* | 51.5* | 59.5* | 59.7* | 53.7* | 60.6* | 62.0* | 74.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 315* | 362* | 365* | 314 | 351* | 369* | 331* | 358* | 396* | 317 | 361* | 380* |
| small | 97.7* | 116.8* | ? | 93.6* | 114.1* | ? | 104.0* | 126.9* | ? | 103.8* | 115.6* | 127.0* |
| small-no-routines | 97.1* | 116.6* | ? | 94.6* | 113.2* | ? | 106.8* | 129.9* | ? | 102.1* | 116.1* | 125.4* |
| small-avx2 | 98.2* | 117.8* | ? | 93.3* | 114.6* | ? | 104.0* | 130.7* | ? | 102.6* | 119.0* | 130.4* |
| small-portable | 143.1* | 150.6* | ? | 141.7* | 149.7* | 152.0* | 155.5* | 166.5* | ? | 146.2 | 152.8* | 163.3* |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1779* | 6359 | 6355 | 7872* | – | 2479* | 8569 | 1780* | 8173 |
| aws-lc | 321 | 921 | 925 | 1234 | 1053 | 651 | 1381 | 322 | 1248 |
| boringssl | 4395 | 4404 | 4394 | 8483 | – | 4726 | 4799 | 4392 | 8800 |
| openssl3 | 6930 | 6952 | 6944 | – | 5384 | 7359 | 5798 | 6952 | 13903 |
| openssl3-nistp | 503 | 990 | 999 | – | 1293 | 912 | 1691 | 514 | 1518 |
| openssl4 | 7086 | 7106 | 7103* | – | 5510 | 7511 | 5907 | 7117 | 14220 |
| openssl4-nistp | 503 | 989 | 1000 | – | 1292 | 916 | 1693 | 514 | 1519 |
| rustcrypto | 762* | 2898 | 2895 | – | 3111 | 862 | 3157 | 766 | 4034* |
| small | 77.9 | – | 363* | – | – | 106.2 | 414* | 80.3 | 444* |
| small-no-routines | 77.4 | – | 443 | – | – | 106.2 | 486 | 80.4 | 523 |
| small-avx2 | 77.6 | – | 443 | – | – | 106.3 | 486 | 80.3 | 523 |
| small-portable | 173.1 | – | 862 | – | – | 211 | 947 | 176.8 | 1039 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1785* / 2626* | 6368* / 7914* | 2486* / 3616* | 8620* / 10559* |
| aws-lc | 324 / 381 | 928 / 962 | 656 / 730 | 1384 / 1420 |
| boringssl | 4409 / 4428 | 4409 / 4428 | 4739 / 4776 | 4816 / 4836 |
| openssl3 | 6959 / 7019 | 6990 / 7048 | 7405 / 7477 | 5825 / 5903 |
| openssl3-nistp | 506 / 536 | 1004 / 1053 | 922 / 1005 | 1696 / 1741 |
| openssl4 | 7123 / 7172 | 7154 / 7216 | 7556 / 7645 | 5939 / 6006 |
| openssl4-nistp | 506 / 538 | 1004 / 1051 | 927 / 1014 | 1699 / 1748 |
| rustcrypto | 764 / 844* | 2918 / 2958 | 866 / 969* | 3172 / 3211 |
| small | 80.1 / 111.7 | 368* / 435* | 110.9 / 149.6 | 419* / 505* |
| small-no-routines | 80.2 / 112.2 | 447 / 469 | 111.1 / 150.3 | 490 / 529 |
| small-avx2 | 80.3 / 111.8 | 447 / 468 | 111.3 / 150.7* | 489 / 528 |
| small-portable | 175.2 / 198.4* | 865 / 886 | 214 / 244 | 951 / 982 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.1 | 59.3* | 59.2* | 60.0 | 60.1* | 60.1* | 60.6 | 60.5* | 61.1* | 60.0 | 60.0 | 60.0 |
| aws-lc | 340* | 492* | 509* | 339* | 490* | 498* | 356* | 506* | 530* | 336* | 464* | 482* |
| small | 88.6* | 107.1* | 106.3* | 87.9* | 106.5* | 108.3* | 103.6* | 125.9* | 138.6* | 93.3* | 104.5* | 113.6* |
| small-no-routines | 88.6* | 106.1* | 111.1* | 88.0* | 104.9* | 118.8* | 105.9* | 128.8* | 152.1* | 94.0* | 104.0* | 114.0* |
| small-avx2 | 89.2* | 105.8* | 112.3* | 87.5* | 106.9* | 133.8* | 105.0* | 130.5* | 145.9* | 92.9* | 106.4* | 114.1* |
| small-portable | 189.5* | 246* | 253* | 187.7* | 244* | 258* | 207* | 265* | 315* | 191.8* | 237* | 252* |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9* | 61.0* | 60.0 | 59.7* | 56.5* | 60.6 | 60.3* | 44.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 933 | 1202* | 1341* | 934 | 1213* | 1392* | 948 | 1193* | 1430* | 942 | 1112* | 1135* |
| small | 372 | 628 | 657* | 371 | 630* | 667* | 396* | 643* | 720* | 372* | 543* | 536* |
| small-no-routines | 446 | 564* | 616* | 445 | 566* | 620* | 461* | 555* | 698* | 446* | 524* | 527* |
| small-avx2 | 445 | 567* | 603* | 446 | 560* | 617* | 461 | 553* | 653* | 446 | 522* | 520* |
| small-portable | 868 | 1082* | 1237* | 866 | 1078* | 1310* | 882 | 1059* | 1293* | 870 | 1060* | 1072* |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.1* | 59.6* | 59.2* | 59.7* | 58.5* | 47.3* | 60.6* | 60.8* | 55.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1252 | 1284* | 1547* | 1250 | 1304* | 1607* | 1290* | 1366* | 1627* | 1269 | 1433* | 1504* |
| small | 448* | 556* | 628* | 448* | 570* | 702* | 494* | 623* | 756* | 453* | 630* | 645* |
| small-no-routines | 526 | 531* | 626* | 526 | 537* | 633* | 560* | 575* | 671* | 528 | 608* | 621* |
| small-avx2 | 525 | 537* | 640* | 526* | 536* | 655* | 565 | 576* | 709* | 528 | 603* | 620* |
| small-portable | 1039 | 1074* | 1266* | 1042 | 1088* | 1337* | 1076 | 1119* | 1432* | 1050 | 1196* | 1283* |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.5 | 60.2* | 59.8* | 59.8* | 59.5* | 59.9* | 60.2* | 59.4* | 58.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 655* | 739* | 806* | 657* | 720* | 757* | 684* | 756* | 793* | 658 | 745* | 767* |
| small | 108.9* | 127.3* | 150.5* | 109.2* | 124.9* | 141.1* | 137.2* | 155.4* | 198.1* | 112.3 | 121.3* | 133.0* |
| small-no-routines | 108.3* | 126.9* | 131.6* | 109.3* | 122.9* | 129.4* | 134.2* | 154.6* | 151.7* | 112.0 | 122.7* | 133.3* |
| small-avx2 | 108.4* | 125.5* | 143.6* | 109.0* | 123.2* | 134.6* | 133.0* | 149.5* | 174.8* | 111.6 | 121.8* | 132.2* |
| small-portable | 212 | 256* | 274* | 213* | 252* | 264* | 235* | 273* | 289* | 215 | 247* | 259* |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 83.6 | 62.7 | 99.2 | 77.6 |
| small-no-routines | 83.6 | 62.7 | 99.2 | 77.2 |
| small-avx2 | 83.6 | 62.7 | 99.2 | 77.3 |
| small-portable | 137.7 | 107.0 | 197.7 | 172.4 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 111.6 | 111.8 | 7381 | 142.0 | 103.7 | 11238 |
| fiat-crypto | 222 | 217 | – | 254 | 165.2 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 33.1 | 174.3* | 56.3 | 203 | 27.1* | 93.6 | 30.8* | 139.8 |
| boringssl | 202 | 327 | 225 | 313 | – | – | – | – |
| openssl3 | 41.1 | 181.0 | 75.9 | 230 | – | – | – | – |
| rustcrypto | 185.5 | 662 | 212 | 732 | – | – | – | – |
| graviola | 39.3* | 174.3 | 57.6 | 203* | – | – | – | – |
| ring | – | – | 65.9 | 203 | – | – | – | – |
