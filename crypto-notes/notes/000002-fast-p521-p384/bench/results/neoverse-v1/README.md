# Neoverse V1

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Neoverse V1 (AWS Graviton3, one thread per core) on a cloud host, at 2.6 GHz.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 421 | 1353 | 1356 | 1729 | – | 649 | 1916 | 421 | 1773 |
| aws-lc | 168.4 | 500 | 504 | 663 | 580 | 274 | 678 | 170.1 | 674 |
| boringssl | 1386 | 1386 | 1387 | 2675 | – | 1490 | 1491 | 1385 | 2771 |
| openssl3 | 2367 | 2364 | 2374 | – | 1882 | 2509 | 2020 | 2375 | 4750 |
| openssl3-nistp | 341 | 701 | 707 | – | 881 | 480 | 1015 | 348 | 1055 |
| openssl4 | 2374 | 2370 | 2379 | – | 1891 | 2514 | 2027 | 2380 | 4759 |
| openssl4-nistp | 341 | 701 | 707 | – | 880 | 479 | 1014 | 347 | 1054 |
| rustcrypto | 550 | 2236 | 2236 | – | 2425 | 598 | 2452 | 557 | 2790 |
| rustcrypto-fiat | 473 | 1657 | 1659 | – | 1772 | 600 | 1794 | 476 | 2134 |
| graviola | 493 | – | 514 | – | – | 534 | 972 | 495 | 1009 |
| ring | – | – | – | – | – | 1292 | 2317 | – | 2390 |
| small | 45.9 | – | 238 | – | – | 58.1 | 269 | 48.2 | 287 |
| small-no-routines | 45.9 | – | 238 | – | – | 58.0 | 269 | 48.2 | 287 |
| small-portable | 136.0 | – | 822 | – | – | 151.8 | 908 | 138.0 | 961 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 434 / 468 | 1361 / 1399 | 680 / 772 | 1961 / 2027 |
| aws-lc | 170.7 / 197.3 | 506 / 547 | 277 / 319 | 679 / 703 |
| boringssl | 1389 / 1408 | 1390 / 1412 | 1497 / 1527 | 1499 / 1520 |
| openssl3 | 2387 / 2435 | 2393 / 2452 | 2527 / 2604 | 2037 / 2100 |
| openssl3-nistp | 343 / 374 | 710 / 756 | 487 / 560 | 1020 / 1067 |
| openssl4 | 2393 / 2441 | 2396 / 2456 | 2533 / 2611 | 2045 / 2110 |
| openssl4-nistp | 343 / 373 | 711 / 755 | 486 / 558 | 1019 / 1067 |
| rustcrypto | 553 / 576 | 2246 / 2263 | 600 / 636 | 2460 / 2485 |
| rustcrypto-fiat | 476 / 503 | 1669 / 1691 | 603 / 651 | 1804 / 1832 |
| graviola | 495 / 577 | 524 / 719 | 539 / 642 | 981 / 1088 |
| ring | – / – | – / – | 1297 / 1347 | 2325 / 2358 |
| small | 47.7 / 57.0 | 241 / 262 | 59.6 / 75.9 | 276 / 305 |
| small-no-routines | 47.5 / 57.0 | 241 / 263 | 59.6 / 76.0 | 276 / 305 |
| small-portable | 138.1 / 152.3 | 826 / 843 | 153.8 / 175.4 | 917 / 939 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.1 | 61.2* | 60.0 | 60.0 | 61.4 | 60.4 | 60.5 | 59.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 168.7 | 169.2 | 171.1 | 168.6 | 169.1 | 170.7* | 175.3* | 182.3* | 190.8* | 169.3 | 169.4 | 170.1 |
| small | 46.6 | 46.8 | 47.2* | 46.6 | 46.8 | 48.7* | 59.1* | 63.2* | 74.2* | 46.7 | 46.9 | 47.5 |
| small-no-routines | 46.5 | 46.8 | 48.1* | 46.5 | 46.8 | 47.5* | 55.6* | 60.6* | 68.3* | 46.8 | 47.0 | 47.6 |
| small-portable | 136.3 | 136.7 | 138.2 | 136.3 | 136.6 | 138.5 | 143.5* | 148.8* | 162.3* | 137.0 | 137.0 | 137.7 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.4* | 60.0 | 60.0 | 59.8* | 60.3 | 60.2 | 60.9* | 60.0 | 60.0 | 60.0 |
| aws-lc | 504 | 504 | 505 | 504 | 504 | 505 | 512 | 520* | 530* | 504 | 505 | 505 |
| small | 239 | 239 | 240 | 239 | 239 | 240 | 245* | 251* | 274* | 240 | 240 | 240 |
| small-no-routines | 239 | 239 | 240 | 239 | 239 | 241 | 247 | 252* | 261 | 240 | 240 | 240 |
| small-portable | 822 | 823 | 825 | 822 | 823 | 824 | 834 | 838 | 846 | 823 | 824 | 828 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 59.9* | 60.0 | 60.0 | 60.7* | 60.2 | 60.6* | 61.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 674 | 674 | 675 | 674 | 674 | 676 | 688 | 697* | 723* | 675 | 675 | 676 |
| small | 288 | 289 | 292 | 288 | 289 | 292 | 303* | 315* | 329* | 289 | 290 | 291 |
| small-no-routines | 288 | 289 | 290 | 288 | 289 | 291 | 306* | 318* | 341* | 289 | 290 | 291 |
| small-portable | 961 | 962 | 963 | 961 | 962 | 964 | 979 | 988 | 1009 | 964 | 964 | 968 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 61.7* | 60.0 | 60.0 | 60.6* | 60.2 | 60.0 | 60.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 275 | 275 | 277 | 275 | 275 | 277 | 283 | 290* | 309* | 276 | 276 | 277 |
| small | 58.7 | 58.9 | 61.5* | 58.6 | 58.8 | 61.3* | 68.7* | 72.8* | 85.3* | 59.0 | 59.2 | 60.5 |
| small-no-routines | 58.6 | 58.8 | 60.0* | 58.6 | 58.8 | 61.2* | 69.4* | 76.0* | 89.8* | 59.0 | 59.2 | 60.1 |
| small-portable | 152.2 | 152.6 | 154.4 | 152.3 | 152.7 | 153.8 | 161.0* | 167.6* | 184.4* | 153.1 | 153.3 | 154.4 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 998 | 3353 | 3369 | 4226 | – | 1561 | 4756 | 1001 | 4390 |
| aws-lc | 281 | 787 | 791 | 1062 | 894 | 578 | 1188 | 283 | 1075 |
| boringssl | 3693 | 3695 | 3699 | 7095 | – | 3987 | 4038 | 3693 | 7390 |
| openssl3 | 6045 | 6042 | 6052 | – | 4540 | 6443 | 4930 | 6056 | 12107 |
| openssl3-nistp | 374 | 740 | 747 | – | 961 | 771 | 1350 | 381 | 1129 |
| openssl4 | 6055 | 6056 | 6067 | – | 4547 | 6459 | 4938 | 6067 | 12137 |
| openssl4-nistp | 375 | 741 | 747 | – | 962 | 771 | 1351 | 381 | 1130 |
| rustcrypto | 474 | 1816 | 1816 | – | 1936 | 554 | 1974 | 477 | 2503* |
| small | 58.1 | – | 344 | – | – | 73.4 | 390 | 60.1 | 405 |
| small-no-routines | 76.2 | – | 343 | – | – | 90.5 | 390 | 78.2 | 423 |
| small-portable | 134.0 | – | 630 | – | – | 155.8 | 697 | 136.3 | 769 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 1037 / 1085 | 3383 / 3433 | 1620 / 1720 | 4834 / 4901 |
| aws-lc | 285 / 324 | 794 / 825 | 583 / 636 | 1194 / 1225 |
| boringssl | 3705 / 3725 | 3707 / 3726 | 3999 / 4029 | 4046 / 4071 |
| openssl3 | 6067 / 6121 | 6072 / 6134 | 6469 / 6543 | 4956 / 5028 |
| openssl3-nistp | 377 / 408 | 751 / 796 | 780 / 852 | 1358 / 1409 |
| openssl4 | 6077 / 6130 | 6087 / 6149 | 6485 / 6559 | 4961 / 5033 |
| openssl4-nistp | 377 / 409 | 752 / 796 | 780 / 852 | 1359 / 1409 |
| rustcrypto | 479 / 515 | 1825 / 1850 | 561 / 610 | 1987 / 2020 |
| small | 60.3 / 78.6* | 347 / 370 | 75.4 / 98.2 | 399 / 429 |
| small-no-routines | 77.3 / 93.8 | 347 / 370 | 92.1 / 113.5 | 399 / 429 |
| small-portable | 135.8 / 150.0 | 635 / 652 | 157.6 / 178.5 | 706 / 726 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.3* | 60.0 | 60.0 | 60.0* | 60.3 | 60.2 | 62.8* | 60.0 | 60.0 | 60.0 |
| aws-lc | 282 | 282 | 285 | 282 | 282 | 284 | 293 | 300* | 314* | 283 | 283 | 284 |
| small | 59.1 | 59.3 | 61.1* | 59.1 | 59.3 | 61.1* | 71.8* | 79.8* | 96.2* | 59.6 | 59.7 | 60.8 |
| small-no-routines | 76.7 | 77.1 | 77.4* | 76.7 | 77.0 | 77.8 | 89.3* | 96.4* | 111.5* | 76.5 | 77.0 | 78.1 |
| small-portable | 135.0 | 135.2 | 137.0* | 135.0 | 135.3 | 137.2 | 145.6* | 150.4* | 163.3* | 135.2 | 135.5 | 135.8 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 59.9* | 60.0 | 60.0 | 60.3* | 60.3 | 60.3 | 63.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 791 | 791 | 792 | 791 | 791 | 793 | 799 | 802 | 812 | 792 | 793 | 796 |
| small | 344 | 344 | 346 | 344 | 345 | 346 | 357 | 367* | 381* | 345 | 345 | 348 |
| small-no-routines | 344 | 344 | 346 | 344 | 344 | 346 | 355* | 362* | 380* | 345 | 345 | 347 |
| small-portable | 631 | 632 | 634 | 631 | 632 | 633 | 642 | 647 | 659* | 633 | 633 | 636 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.6* | 60.0 | 60.0 | 59.8* | 60.2 | 60.2* | 61.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1075 | 1076 | 1076 | 1075 | 1076 | 1076 | 1091 | 1102 | 1126* | 1082 | 1082 | 1083 |
| small | 406 | 406 | 410 | 406 | 407 | 411 | 444* | 462* | 487* | 407 | 407 | 411 |
| small-no-routines | 423 | 424 | 426 | 423 | 424 | 427 | 446* | 463* | 489* | 425 | 425 | 427 |
| small-portable | 769 | 770 | 772 | 769 | 770 | 772 | 789 | 801 | 820* | 770 | 770 | 774 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.8* | 60.0 | 60.0 | 60.6* | 60.2 | 60.2 | 58.5* | 60.0 | 60.0 | 60.0 |
| aws-lc | 579 | 579 | 580 | 578 | 579 | 581 | 591 | 599* | 615* | 580 | 580 | 581 |
| small | 74.0 | 74.3 | 76.8* | 74.0 | 74.3 | 76.1* | 92.0* | 99.8* | 114.6* | 74.5 | 74.6 | 76.0 |
| small-no-routines | 91.6 | 91.9 | 93.9* | 91.6 | 91.9 | 93.5 | 104.9* | 113.1* | 130.1* | 91.5 | 91.9 | 93.3 |
| small-portable | 156.6 | 157.0 | 159.4 | 156.7 | 156.9 | 158.3* | 169.5* | 175.6* | 192.8* | 156.9 | 157.3 | 158.5 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 68.4 | 45.8 | 99.4 | 75.9 |
| small-no-routines | 68.3 | 45.7 | 99.3 | 75.9 |
| small-portable | 186.3 | 135.2 | 150.2 | 133.4 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 114.2 | 106.9 | 5852 | 140.7 | 98.0 | 8745 |
| fiat-crypto | 190.8 | 180.5 | – | 156.8 | 106.4 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 28.5 | 146.7 | 48.3 | 166.9 | 23.0 | 81.9 | 24.7 | 123.2 |
| boringssl | 79.2 | 217 | 99.1 | 225 | – | – | – | – |
| openssl3 | 34.7 | 153.1 | 60.4 | 194.6 | – | – | – | – |
| rustcrypto | 190.1 | 735 | 216 | 807 | – | – | – | – |
| graviola | 35.9 | 151.2 | 48.9 | 170.1 | – | – | – | – |
| ring | – | – | 56.6 | 176.1 | – | – | – | – |
