# Ice Lake

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Intel Xeon Platinum 8375C (Ice Lake) in a cloud virtual machine. Scalar code ran at 3.5 GHz, dense 256-bit code at 3.4.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 535 | 1850 | 1863 | 2320 | – | 845 | 2581 | 540 | 2408 |
| aws-lc | 190.6 | 526 | 530 | 710 | 609 | 319 | 728 | 191.9 | 721 |
| boringssl | 1780 | 1779 | 1781 | 3441 | – | 1912 | 1894 | 1782 | 3558 |
| openssl3 | 2885 | 2895 | 2909 | – | 2358 | 3051 | 2498 | 2905 | 5812 |
| openssl3-nistp | 553 | 1131 | 1139 | – | 1433 | 701 | 1573 | 561 | 1700 |
| openssl4 | 2931 | 2939 | 2950 | – | 2414 | 3092 | 2551 | 2946 | 5896 |
| openssl4-nistp | 554 | 1133 | 1140 | – | 1435 | 702 | 1574 | 561 | 1701 |
| rustcrypto | 624 | 2490 | 2492 | – | 2720 | 688 | 2746 | 626 | 3113 |
| rustcrypto-fiat | 600 | 2052 | 2054 | – | 2220 | 787 | 2245 | 603 | 2659 |
| graviola | 519 | – | 540 | – | – | 567 | 1031 | 521 | 1061 |
| ring | – | – | – | – | – | 1565 | 2816 | – | 2902 |
| small | 22.4 | – | 121.3 | – | – | 44.7 | 133.5 | 24.9 | 146.0 |
| small-narrow | 42.4 | – | 199.8 | – | – | 65.3 | 220 | 44.7 | 245 |
| small-no-routines | 25.7 | – | 121.0 | – | – | 47.4 | 133.3 | 28.2 | 149.4 |
| small-no-ifma | 60.6 | – | 329 | – | – | 86.3 | 366 | 63.0 | 393 |
| small-avx2 | 53.8 (55.4) | – | 288 (296) | – | – | 80.1 (82.5) | 318 (328) | 56.9 (58.6) | 345 (355) |
| small-portable | 96.7 | – | 506 | – | – | 124.9 | 558 | 99.1 | 605 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 554 / 589 | 1873 / 1917 | 882 / 1041 | 2626 / 2698 |
| aws-lc | 196.7 / 230* | 536 / 575 | 329 / 376 | 733 / 754 |
| boringssl | 1788 / 1808 | 1791 / 1812 | 1922 / 1953 | 1905 / 1925 |
| openssl3 | 2920 / 2980 | 2948 / 3024 | 3094 / 3185 | 2543 / 2617 |
| openssl3-nistp | 562 / 595 | 1152 / 1200 | 727 / 809 | 1587 / 1639 |
| openssl4 | 2964 / 3024 | 2992 / 3069 | 3131 / 3219 | 2591 / 2659 |
| openssl4-nistp | 562 / 593 | 1154 / 1203 | 727 / 807 | 1589 / 1639 |
| rustcrypto | 630 / 672 | 2510 / 2532 | 696 / 750 | 2763 / 2787 |
| rustcrypto-fiat | 609 / 656 | 2079 / 2106 | 799 / 862 | 2264 / 2293 |
| graviola | 527 / 596* | 562 / 740 | 581 / 665* | 1043 / 1133* |
| ring | – / – | – / – | 1580 / 1624 | 2833 / 2867 |
| small | 29.6* / 46.0* | 129.3 / 147.0 | 54.8 / 78.8 | 141.1 / 161.6 |
| small-narrow | 49.1* / 71.1 | 209 / 229 | 74.0 / 102.5 | 228 / 252 |
| small-no-routines | 33.0* / 54.2* | 129.1 / 147.0 | 56.9* / 86.0* | 140.9 / 161.6 |
| small-no-ifma | 67.3 / 92.1 | 336 / 349 | 95.3 / 126.4* | 372 / 386 |
| small-avx2 | 62.0 (63.9) / 79.6 (81.9) | 295 (304) / 309 (318) | 88.9 (91.5) / 112.8 (116.1) | 325 (334) / 340 (350) |
| small-portable | 103.4 / 123.7 | 515 / 533 | 133.3 / 159.7 | 565 / 584 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.8 | 58.1* | 60.0 | 59.8 | 63.3* | 59.9 | 60.3 | 54.4* | 59.9 | 59.9 | 59.9 |
| aws-lc | 191.4 | 191.7 | 209* | 191.3 | 192.0 | 194.2* | 192.2 | 192.0 | 203* | 192.0 | 192.3 | 206 |
| small | 22.7 | 23.1* | 74.0* | 22.7 | 23.3* | ? | 22.9* | 23.9* | ? | 23.1 | 23.4 | 78.1 |
| small-narrow | 42.7 | 43.1* | 45.8* | 42.7 | 43.2* | ? | 43.2* | 43.8* | ? | 43.2 | 43.5 | 45.1* |
| small-no-routines | 26.0 | 26.4* | 96.8* | 26.1 | 26.5* | ? | 26.2 | 27.8* | ? | 26.3 | 26.7 | 94.8 |
| small-no-ifma | 61.0 | 61.3 | 63.3* | 61.0 | 61.7* | ? | 61.5* | 62.3* | ? | 61.2 | 61.5 | 63.4* |
| small-avx2 | 60.1 | 88.0* | 190.5* | 60.0 | 88.7* | 157.9* | 60.6* | 89.7* | 191.8* | 57.6 | 58.0 | 187.6 |
| small-portable | 97.2 | 97.7 | 100.9* | 97.3 | 97.9 | 103.0* | 97.7 | 97.8 | ? | 97.7 | 98.1 | 100.8 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 61.8* | 60.0 | 59.6 | 59.8* | 59.9 | 60.0 | 58.0* | 59.9 | 59.9 | 59.9 |
| aws-lc | 531 | 530 | 533* | 531 | 530 | 536 | 532 | 532 | 536* | 531 | 531 | 533 |
| small | 121.8 | 122.3 | 368* | 121.7 | 122.9 | 125.7* | 122.3 | 123.2 | 396* | 122.5 | 123.0 | 371* |
| small-narrow | 201 | 201 | 203* | 201 | 201 | 200* | 202* | 202 | 215* | 201 | 202 | 204 |
| small-no-routines | 121.6 | 122.5 | 362* | 121.6 | 122.1 | 129.3* | 122.1 | 122.9 | 366* | 122.2 | 122.8 | 369* |
| small-no-ifma | 331 | 332 | 328* | 331 | 331 | 333* | 332 | 332 | 327* | 332 | 332 | 334 |
| small-avx2 | 302 | 329 | 674* | 302 | 330 | 414* | 303 | 330 | 678* | 299 | 299 | 546* |
| small-portable | 508 | 510 | 510* | 508 | 510 | 510* | 510 | 510 | 514* | 510 | 510 | 515 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.7 | 62.7* | 59.9 | 59.7 | 63.5* | 59.9 | 60.0 | 60.2* | 59.9 | 59.9 | 59.9 |
| aws-lc | 723 | 723 | 737 | 723 | 723 | 726 | 729 | 727* | 753* | 723 | 723 | 738 |
| small | 146.6 | 147.5 | 397* | 146.8 | 147.4 | 152.1* | 149.8* | 151.8* | 416* | 147.7 | 148.2 | 380* |
| small-narrow | 246 | 246 | 247* | 246 | 246 | 251* | 248* | 249* | 257* | 247 | 247 | 249 |
| small-no-routines | 149.9 | 150.7 | 396* | 149.9 | 150.3 | 156.0* | 151.4* | 154.6* | 407* | 150.6 | 150.9 | 382* |
| small-no-ifma | 394 | 395 | 398* | 394 | 395 | 396 | 397* | 398* | 418* | 395 | 395 | 398 |
| small-avx2 | 361 | 389 | 715* | 361 | 389 | 465* | 363* | 392* | 711* | 358 | 359 | 588* |
| small-portable | 609 | 609 | 621 | 609 | 609 | 616 | 615* | 611* | 618* | 609 | 611 | 614 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 62.0* | 59.9 | 59.8 | 57.3* | 59.9 | 60.0* | 58.2* | 59.9 | 59.9 | 59.9 |
| aws-lc | 320 | 320 | 338 | 320 | 320 | 325* | 322* | 323* | 341* | 321 | 321 | 338 |
| small | 45.2 | 45.8* | 116.5* | 45.3 | 46.0* | ? | 46.0* | 47.9* | 126.5* | 45.7 | 46.3 | 118.0 |
| small-narrow | 65.9 | 66.6 | 80.9* | 66.0 | 66.7 | 71.5* | 66.7* | 67.6* | 87.8* | 66.5 | 67.0 | 79.1 |
| small-no-routines | 48.0 | 48.7 | 135.8* | 48.0 | 48.5 | ? | 48.7* | 51.0* | 130.3* | 48.3 | 48.9 | 133.7 |
| small-no-ifma | 86.8 | 87.1 | 99.5* | 86.9 | 87.6 | 89.1* | 87.9* | 89.1* | 107.2* | 87.2 | 87.7 | 99.9 |
| small-avx2 | 86.8 | 115.4 | 231* | 86.8 | 115.5 | 181.2* | 87.4* | 117.1* | 237* | 83.6 | 84.2 | 232 |
| small-portable | 125.6 | 126.1 | 142.0* | 125.6 | 126.2 | 130.6* | 126.6* | 127.8* | 148.1* | 126.2 | 126.8 | 139.7 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 1639 | 6033 | 6105 | 7449 | – | 2374 | 8107 | 1637 | 7734 |
| aws-lc | 285 | 769 | 772 | 1045 | 888 | 607 | 1208 | 286 | 1059 |
| boringssl | 4239 | 4235 | 4261 | 8146 | – | 4575 | 4614 | 4239 | 8506 |
| openssl3 | 6678 | 6692 | 6698 | – | 5128 | 7078 | 5512 | 6689 | 13400 |
| openssl3-nistp | 497 | 993 | 1000 | – | 1289 | 890 | 1669 | 505 | 1505 |
| openssl4 | 6743 | 6751 | 6761 | – | 5181 | 7137 | 5570 | 6754 | 13529 |
| openssl4-nistp | 498 | 993 | 1000 | – | 1289 | 889 | 1668 | 505 | 1506 |
| rustcrypto | 600 | 2273 | 2270 | – | 2418 | 701 | 2458 | 602 | 3192 |
| small | 40.8 (42.0) | – | 195.1 (201) | – | – | 66.5 (68.5) | 214 (221) | 44.1 (45.4) | 239 (246) |
| small-narrow | 69.9 | – | 324 | – | – | 96.8 | 357 | 73.1 | 398 |
| small-no-routines | 40.8 (42.0) | – | 195.2 (201) | – | – | 66.5 (68.5) | 214 (221) | 44.1 (45.4) | 240 (247) |
| small-no-ifma | 94.0 | – | 487 | – | – | 124.9 | 545 | 96.9 | 585 |
| small-avx2 | 70.1 | – | 412 | – | – | 100.8 | 450 | 73.3 | 485 |
| small-portable | 156.3 | – | 746 | – | – | 191.2 | 824 | 159.4 | 906 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1668 / 1702 | 6136 / 6192 | 2454 / 2542 | 8194 / 8254 |
| aws-lc | 292 / 335 | 779 / 808 | 619 / 683 | 1215 / 1245 |
| boringssl | 4260 / 4280 | 4289 / 4307 | 4600 / 4621 | 4632 / 4655 |
| openssl3 | 6718 / 6785 | 6753 / 6811 | 7140 / 7223 | 5541 / 5637 |
| openssl3-nistp | 505 / 536 | 1012 / 1057 | 914 / 998 | 1685 / 1735 |
| openssl4 | 6785 / 6837 | 6816 / 6874 | 7189 / 7255 | 5613 / 5676 |
| openssl4-nistp | 505 / 534 | 1013 / 1057 | 915 / 996 | 1684 / 1735 |
| rustcrypto | 609 / 674 | 2287 / 2317 | 715 / 797 | 2469 / 2512 |
| small | 50.4 (51.9) / 76.4 (78.7) | 204 (210) / 222 (229) | 78.7 (81.0) / 115.1 (118.5) | 225 (231) / 247 (255) |
| small-narrow | 78.8 / 106.0 | 334 / 357 | 108.2 / 144.4 | 368 / 395 |
| small-no-routines | 50.5* (52.0) / 76.6* (78.9) | 204 (210) / 222 (229) | 78.8* (81.1) / 114.8* (118.2) | 225 (232) / 248 (255) |
| small-no-ifma | 102.5 / 124.0 | 496 / 509 | 135.5 / 165.5 | 553 / 570 |
| small-avx2 | 80.0 / 104.4 | 421 / 435 | 112.5 / 145.7 | 458 / 476 |
| small-portable | 164.2 / 186.3 | 755 / 770 | 201 / 232 | 832 / 851 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 59.8 | 57.2* | 59.9 | 60.2 | 58.8* | 59.9 | 59.7 | 60.7* | 59.9 | 59.9 | 59.9 |
| aws-lc | 286 | 286 | 307* | 286 | 286 | 290* | 287 | 287 | 308* | 286 | 286 | 302 |
| small | 46.2 | 74.8 | 153.6* | 46.1 | 74.7 | 144.7* | 46.6* | 75.9* | 153.2* | 43.2 | 43.6 | 149.8 |
| small-narrow | 70.5 | 70.7 | 73.7* | 70.5 | 70.8 | 73.3* | 71.6* | 72.6* | 78.3* | 70.8 | 71.1 | 72.8 |
| small-no-routines | 46.2 | 74.5 | 151.0* | 46.2 | 74.6 | 142.2* | 46.4* | 75.6* | 151.8* | 43.1 | 43.5 | 150.0 |
| small-no-ifma | 94.7 | 95.1 | 298* | 94.7 | 95.1 | 99.4* | 95.1 | 95.6* | 300* | 95.0 | 95.4 | 320 |
| small-avx2 | 70.7 | 70.7 | 264* | 70.7 | 71.3 | 75.4* | 71.2* | 72.6* | 268* | 71.0 | 71.4 | 269 |
| small-portable | 157.3 | 157.4 | 159.0* | 157.4 | 158.1 | 160.9* | 158.2 | 158.3 | 157.0* | 157.8 | 158.2 | 160.7 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 60.2 | 59.9* | 59.9 | 59.5 | 60.8* | 60.0 | 59.8* | 63.8* | 59.9 | 59.9 | 59.9 |
| aws-lc | 775 | 775 | 778 | 774 | 775 | 777 | 777 | 776 | 784* | 776 | 777 | 779 |
| small | 205 | 233 | 570* | 205 | 233 | 322* | 206 | 235 | 598* | 202 | 203 | 448* |
| small-narrow | 326 | 326 | 332* | 325 | 326 | 325* | 327 | 327 | 333* | 326 | 326 | 328 |
| small-no-routines | 206 | 234 | 590* | 206 | 234 | 320* | 207* | 235* | 579* | 203 | 203 | 449* |
| small-no-ifma | 489 | 489 | 734* | 488 | 489 | 498 | 490 | 491 | 743* | 489 | 490 | 725* |
| small-avx2 | 413 | 413 | 681* | 413 | 413 | 415 | 414 | 413 | 676* | 414 | 414 | 663* |
| small-portable | 749 | 748 | 756* | 748 | 748 | 753 | 752 | 751 | 754 | 749 | 749 | 754 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.8 | 58.6* | 59.8 | 60.5 | 60.4* | 59.9 | 60.1* | 62.2* | 59.9 | 59.9 | 59.9 |
| aws-lc | 1060 | 1060 | 1079 | 1061 | 1061 | 1065 | 1068* | 1069* | 1091* | 1065 | 1065 | 1083 |
| small | 251 | 280 | 614* | 251 | 280 | 369* | 254* | 285* | 628* | 248 | 248 | 497* |
| small-narrow | 399 | 399 | 404* | 399 | 399 | 401* | 404* | 407* | 419* | 399 | 400 | 402 |
| small-no-routines | 251 | 280 | 607* | 251 | 280 | 368* | 254* | 285* | 643* | 248 | 248 | 496* |
| small-no-ifma | 587 | 587 | 828* | 587 | 587 | 589 | 595* | 594* | 850* | 587 | 588 | 815* |
| small-avx2 | 487 | 487* | 738* | 488 | 488* | 491* | 493* | 492* | 738* | 487 | 488 | 735* |
| small-portable | 908 | 908 | 912 | 908 | 908 | 916* | 919* | 914* | 932* | 910 | 910 | 916 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.8 | 60.0 | 64.6* | 59.9 | 59.9 | 61.8* | 59.9 | 59.7* | 61.1* | 59.9 | 59.9 | 59.9 |
| aws-lc | 608 | 608 | 629* | 609 | 609 | 612 | 614* | 611* | 642* | 609 | 609 | 628 |
| small | 72.7 | 101.8 | 197.4* | 72.8 | 101.6 | 169.2* | 75.0* | 106.2* | 205* | 69.5 | 70.0 | 196.6 |
| small-narrow | 97.6 | 98.4 | 111.9* | 97.6 | 98.4 | 102.8* | 99.1* | 102.1* | 126.7* | 97.9 | 98.5 | 111.4 |
| small-no-routines | 72.8 | 101.4* | 202* | 72.8 | 101.0 | 170.1* | 74.9* | 104.0* | 200* | 69.5 | 70.0 | 196.9 |
| small-no-ifma | 125.7 | 126.6 | 329* | 125.7 | 126.3 | 132.6* | 128.9* | 130.4* | 342* | 126.0 | 126.5 | 334 |
| small-avx2 | 101.5 | 102.3 | 301* | 101.7 | 102.4 | 105.8* | 103.0* | 105.5* | 316* | 101.7 | 102.2 | 313 |
| small-portable | 192.1 | 192.9 | 211* | 192.1 | 192.8 | 193.8* | 194.0* | 196.0* | 219* | 192.6 | 193.2 | 206 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 33.1 | 25.7 | 49.5 (50.9) | 40.9 (42.2) |
| small-narrow | 51.8 | 42.3 | 79.1 | 70.0 |
| small-no-routines | 33.1 | 25.7 | 49.4 (50.9) | 40.9 (42.1) |
| small-no-ifma | 85.2 | 60.6 | 136.5 | 94.0 |
| small-avx2 | 71.7 (73.8) | 53.6 (55.2) | 90.3 | 70.0 |
| small-portable | 122.9 | 96.2 | 178.3 | 155.5 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 129.7 | 113.7 | 7407 | 146.0 | 89.6 | 10944 |
| fiat-crypto | 214 | 205 | – | 209 | 133.2 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 33.1 | 158.0 | 57.2 | 197.7 | 26.9 | 84.6 | 30.3 | 132.7 |
| boringssl | 143.6 | 279 | 168.6 | 270 | – | – | – | – |
| openssl3 | 42.8 | 181.7 | 74.7 | 231 | – | – | – | – |
| rustcrypto | 201 | 751 | 228 | 834 | – | – | – | – |
| graviola | 37.4 | 161.5 | 56.4 | 186.7 | – | – | – | – |
| ring | – | – | 66.6 | 203 | – | – | – | – |
