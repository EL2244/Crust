# Neoverse N1

Times of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.

The tables read as follows.

- *Rows.* small is the [C implementation](../../../code/small/C.md) of the note with the [backend](../../../code/small/README.md#backends) and [routines](../../../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](../../VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](../../README.md#scenarios)). The total cost, or [server cost](../../README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

Neoverse N1 (AWS Graviton2, one thread per core) on a cloud host, at 2.5 GHz.

## Tables

### P-384, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 919 | 3207 | 3214 | 4006 | – | 1374 | 4382 | 921 | 4132 |
| aws-lc | 262 | 773 | 781 | 1028 | 888 | 523 | 1139 | 263 | 1045 |
| boringssl | 3205 | 3207 | 3208 | 6165 | – | 3466 | 3517 | 3207 | 6415 |
| openssl3 | 5265 | 5266 | 5279 | – | 4019 | 5587 | 4330 | 5279 | 10554 |
| openssl3-nistp | 898 | 1835 | 1844 | – | 2322 | 1216 | 2630 | 909 | 2753 |
| openssl4 | 5281 | 5283 | 5298 | – | 4027 | 5604 | 4336 | 5296 | 10590 |
| openssl4-nistp | 898 | 1834 | 1844 | – | 2322 | 1215 | 2628 | 910 | 2753 |
| rustcrypto | 1173 | 4917 | 4922 | – | 5360 | 1246 | 5393 | 1177 | 6099 |
| rustcrypto-fiat | 840 | 3009 | 3013 | – | 3269 | 1033 | 3300 | 844 | 3859 |
| graviola | 1301 | – | 1357 | – | – | 1358 | 2584 | 1304 | 2660 |
| ring | – | – | – | – | – | 3068 | 5474 | – | 5661 |
| small | 76.7 | – | 421 | – | – | 99.4 | 468 | 78.8 | 500 |
| small-portable | 232 | – | 1389 | – | – | 263 | 1542 | 235 | 1627 |

### P-384, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 926 / 949 | 3227 / 3262 | 1402 / 1473 | 4411 / 4461 |
| aws-lc | 266 / 293 | 787 / 827 | 529 / 571 | 1144 / 1169 |
| boringssl | 3214 / 3233 | 3219 / 3238 | 3478 / 3507 | 3529 / 3545 |
| openssl3 | 5285 / 5332 | 5301 / 5357 | 5608 / 5681 | 4350 / 4408 |
| openssl3-nistp | 901 / 926 | 1858 / 1896 | 1230 / 1295 | 2645 / 2684 |
| openssl4 | 5299 / 5348 | 5319 / 5373 | 5626 / 5694 | 4360 / 4417 |
| openssl4-nistp | 901 / 926 | 1858 / 1895 | 1229 / 1294 | 2644 / 2680 |
| rustcrypto | 1178 / 1204 | 4930 / 4949 | 1253 / 1294 | 5401 / 5424 |
| rustcrypto-fiat | 844 / 873 | 3020 / 3042 | 1041 / 1090 | 3307 / 3334 |
| graviola | 1304 / 1359 | 1366 / 1504 | 1367 / 1437 | 2601 / 2677 |
| ring | – / – | – / – | 3082 / 3123 | 5487 / 5514 |
| small | 78.7 / 88.4 | 427 / 445 | 102.7 / 118.5 | 475 / 501 |
| small-portable | 235 / 250 | 1396 / 1410 | 267 / 287 | 1554 / 1573 |

### P-384, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.2* | 60.0 | 60.0 | 60.4* | 60.4 | 59.9* | 64.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 263 | 263 | 265 | 263 | 263 | 266 | 273* | 280* | 303* | 263 | 264 | 266 |
| small | 76.9 | 77.3 | 79.5* | 76.9 | 77.5 | 80.3* | 95.7* | 120.7* | 135.8* | 77.4 | 77.7 | 79.1 |
| small-portable | 233 | 233 | 235 | 233 | 233 | 235 | 246* | 264* | 282* | 233 | 234 | 235 |

### P-384, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.2* | 60.0 | 60.0 | 60.6* | 60.4 | 59.9* | 67.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 781 | 782 | 783 | 781 | 782 | 785 | 797 | 813* | 837* | 783 | 784 | 786 |
| small | 421 | 423 | 426 | 421 | 423 | 429 | 442 | 461* | 500* | 423 | 424 | 425 |
| small-portable | 1389 | 1390 | 1392 | 1389 | 1390 | 1393 | 1410 | 1427 | 1443* | 1399 | 1399 | 1402 |

### P-384, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.7 | 61.2* | 59.9 | 59.9 | 60.5* | 60.3 | 58.8* | 59.7* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1046 | 1047 | 1052 | 1046 | 1047 | 1055 | 1083 | 1111* | 1151* | 1055 | 1055 | 1057 |
| small | 501 | 502 | 505 | 501 | 502 | 507 | 536* | 559* | 588* | 502 | 503 | 505 |
| small-portable | 1625 | 1625 | 1629 | 1624 | 1625 | 1630 | 1657 | 1678 | 1695* | 1636 | 1636 | 1638 |

### P-384, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.8 | 60.0* | 60.0 | 59.7 | 59.8* | 60.3 | 59.9* | 67.3* | 60.0 | 60.0 | 60.0 |
| aws-lc | 523 | 524 | 528 | 523 | 525 | 530 | 545 | 562* | 577* | 524 | 527 | 529 |
| small | 99.9 | 100.6 | 103.0* | 100.0 | 100.6 | 104.2* | 116.4* | 130.6* | ? | 100.7 | 101.1 | 103.5 |
| small-portable | 263 | 264 | 266 | 263 | 264 | 268 | 280* | 298* | 308* | 264 | 265 | 267 |

### P-521, back to back

| | mul_base | mul | ecdh | mul2 | mul2_vt | sign | verify | keygen | ecdhe |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| go | 2281 | 8196 | 8193 | 10162 | – | 3374 | 11182 | 2280 | 10481 |
| aws-lc | 521 | 1681 | 1687 | 2189 | 1837 | 1275 | 2585 | 522 | 2209 |
| boringssl | 8945 | 8943 | 8948 | 17142 | – | 9697 | 9920 | 8947 | 17896 |
| openssl3 | 14374 | 14375 | 14390 | – | 10467 | 15330 | 11406 | 14389 | 28777 |
| openssl3-nistp | 1486 | 3062 | 3073 | – | 3897 | 2436 | 4833 | 1500 | 4572 |
| openssl4 | 14413 | 14409 | 14425 | – | 10487 | 15364 | 11422 | 14428 | 28853 |
| openssl4-nistp | 1485 | 3062 | 3073 | – | 3896 | 2436 | 4831 | 1500 | 4573 |
| rustcrypto | 1315 | 5253 | 5259 | – | 5631 | 1433 | 5687 | 1320 | 6951 |
| small | 108.9 | – | 510 | – | – | 138.2 | 578 | 111.5 | 623 |
| small-portable | 363 | – | 2069 | – | – | 405 | 2284 | 365 | 2435 |

### P-521, cold: L1 and L2 displaced / code and tables in memory

| | mul_base | ecdh | sign | verify |
|---|--:|--:|--:|--:|
| go | 2306 / 2335 | 8209 / 8256 | 3421 / 3491 | 11229 / 11284 |
| aws-lc | 525 / 561 | 1697 / 1728 | 1283 / 1335 | 2595 / 2627 |
| boringssl | 8952 / 8975 | 8960 / 8984 | 9712 / 9746 | 9931 / 9948 |
| openssl3 | 14390 / 14448 | 14419 / 14473 | 15358 / 15428 | 11425 / 11490 |
| openssl3-nistp | 1497 / 1524 | 3088 / 3125 | 2457 / 2524 | 4848 / 4887 |
| openssl4 | 14429 / 14480 | 14452 / 14508 | 15394 / 15461 | 11444 / 11514 |
| openssl4-nistp | 1496 / 1524 | 3088 / 3124 | 2458 / 2526 | 4843 / 4883 |
| rustcrypto | 1323 / 1375 | 5268 / 5290 | 1445 / 1523 | 5700 / 5726 |
| small | 111.8 / 123.6 | 516 / 535 | 142.1 / 161.1 | 587 / 617 |
| small-portable | 365 / 378 | 2081 / 2094 | 408 / 429 | 2294 / 2311 |

### P-521, mul_base, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 59.9 | 60.2* | 60.0 | 59.9 | 60.2* | 60.5 | 59.5* | 62.6* | 60.0 | 60.0 | 60.0 |
| aws-lc | 522 | 522 | 525 | 522 | 522 | 525 | 540 | 559* | 595* | 523 | 524 | 526 |
| small | 109.3 | 110.2 | 112.2 | 109.3 | 110.1 | 112.9* | 128.0* | 154.2* | 163.5* | 110.2 | 110.4 | 111.5 |
| small-portable | 363 | 363 | 366 | 363 | 363 | 367 | 382* | 395* | 406* | 363 | 364 | 365 |

### P-521, ecdh, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 60.0 | 60.0 | 60.4* | 59.9 | 59.9 | 60.4* | 60.5 | 60.6* | 63.1* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1686 | 1686 | 1688 | 1686 | 1686 | 1688 | 1704 | 1719 | 1740* | 1697 | 1697 | 1699 |
| small | 511 | 512 | 516 | 511 | 513 | 516 | 536 | 559* | 594* | 512 | 513 | 514 |
| small-portable | 2070 | 2070 | 2072 | 2070 | 2070 | 2073 | 2097 | 2121 | 2126 | 2082 | 2081 | 2083 |

### P-521, ecdhe, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.7* | 60.0 | 60.1 | 59.9* | 60.3 | 57.7* | 59.4* | 60.0 | 60.0 | 60.0 |
| aws-lc | 2212 | 2214 | 2216 | 2212 | 2214 | 2219 | 2253 | 2290 | 2353* | 2227 | 2225 | 2228 |
| small | 624 | 625 | 629 | 624 | 625 | 629 | 674 | 714* | 771* | 625 | 626 | 628 |
| small-portable | 2438 | 2437 | 2439 | 2437 | 2438 | 2440 | 2488 | 2518 | 2558 | 2449 | 2449 | 2451 |

### P-521, sign, with so many µs of other work between calls (total cost; after sleep, the call)

| | scalar 30 | scalar 300 | scalar 3000 | copy 30 | copy 300 | copy 3000 | walk 30 | walk 300 | walk 3000 | sleep 30 | sleep 300 | sleep 3000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| control 60000 cycles | 59.9 | 59.9 | 60.5* | 60.0 | 60.1 | 60.6* | 60.3 | 59.3* | 54.2* | 60.0 | 60.0 | 60.0 |
| aws-lc | 1276 | 1276 | 1280 | 1275 | 1277 | 1282 | 1307 | 1339 | 1378* | 1286 | 1286 | 1289 |
| small | 138.9 | 139.6 | 141.6* | 138.8 | 139.9 | 143.8* | 165.6* | 192.7* | 238* | 139.5 | 139.8 | 142.2 |
| small-portable | 405 | 406 | 408 | 405 | 406 | 409 | 430 | 448* | 487* | 406 | 406 | 409 |

### Stored tables, back to back

| | P-384 verify_one | P-384 ecdh_one | P-521 verify_one | P-521 ecdh_one |
|---|--:|--:|--:|--:|
| small | 101.4 | 76.3 | 147.0 | 108.6 |
| small-portable | 324 | 231 | 452 | 361 |

### Field arithmetic, cycles per operation in a dependent chain

| | P-384 fe_mul | P-384 fe_sqr | P-384 fe_inv | P-521 fe_mul | P-521 fe_sqr | P-521 fe_inv |
|---|--:|--:|--:|--:|--:|--:|
| aws-lc | 180.1 | 137.7 | 10283 | 292 | 205 | 17399 |
| fiat-crypto | 406 | 298 | – | 570 | 343 | – |

### Reference curves: P-256 and 25519, back to back

| | P-256 mul_base | P-256 ecdh | P-256 sign | P-256 verify | 25519 mul_base | 25519 ecdh | 25519 sign | 25519 verify |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| aws-lc | 61.9 | 251 | 108.7 | 383 | 49.3 | 111.6 | 52.5 | 273 |
| boringssl | 152.1 | 446 | 199.9 | 461 | – | – | – | – |
| openssl3 | 73.9 | 351 | 131.5 | 449 | – | – | – | – |
| rustcrypto | 307 | 1189 | 340 | 1314 | – | – | – | – |
| graviola | 80.8 | 413 | 96.9 | 459 | – | – | – | – |
| ring | – | – | 124.9 | 418 | – | – | – | – |
