# Summary

The main timings of [this note](../../README.md) on P-384 and P-521 follow, with the conditions of their measurement. They cover our [C, Rust and Go implementations](../../code/small/README.md) and other libraries. [Appendix E](../../writeup/E-results.md) discusses the results, and [README.md](../README.md#method) describes the method.

- *Calls back to back.* ECDH in the C implementation has a speedup over AWS-LC of 3.4 to 5.3 on six cores with IFMA and of 1.6 to 3.4 on seven cores without it ([by backend](#by-backend)).
- *Calls spaced apart.* [Work between calls](#work-between-calls) can cancel the gain of wide vector code. A call's [server cost](../../writeup/01-problem.md#timing-settings) is the time of a loop that runs the call and other work, less the time of that loop without the call. On Ice Lake the server cost of ECDH on P-521 with the backend ifma rises from 205 thousand cycles at 30 µs of work between calls to 705 at 0.7 ms and 570 at 3 ms. With ifma128 it stays near 330.
- *Verified Garbage.* In 96 cases (four operations, two curves, twelve cores) and with calls back to back, the C implementation is faster than [commit f1d1d33](#comparison-with-verified-garbage) of [Verified Garbage](https://github.com/pyca/verified-garbage), the Python Cryptographic Authority's Rust crate with formally verified assembly, by factors of 1.28 to 3.69. Timed in [separate processes](#rows-of-the-go-implementation) and without the cost of entering Go from our [benchmark program](../README.md), and [with cgo linked](../../go/README.md#speed), where it does not clear the signal stack, the Go implementation is faster than the commit in all of those cases, in one of them by less than the spread between processes.

## Tables by machine

The directory of each machine records the times of the C implementation and of other libraries under all [scenarios](../README.md#scenarios), and [headline.csv](headline.csv) collects them. The figures in this section are thousands of cycles at the scalar clock, which is to say time multiplied by the frequency at which scalar code runs. This way of counting charges code for any frequency drop it causes.

### By backend

Calls run back to back, and a bracketed figure is the speedup over AWS-LC. The row default is the C implementation in the configuration that it chooses for the processor, and the row programs is the same [backend](../../code/small/README.md#backends) without [routines](../../code/small/MACHINE.md#routines). The other rows force a backend and run no routine; the row portable is C compiled by gcc 13.

| | P-384 [k]G | ECDH | sign | verify | P-521 [k]G | ECDH | sign | verify |
|---|---|---|---|---|---|---|---|---|
| **Cascade Lake**, AWS-LC | 198 | 553 | 338 | 760 | 295 | 767 | 669 | 1,260 |
| portable | 109 (1.8×) | 561 (1.0×) | 138 (2.4×) | 619 (1.2×) | 183 (1.6×) | 869 (0.9×) | 219 (3.1×) | 959 (1.3×) |
| avx2 | 76 (2.6×) | 411 (1.3×) | 104 (3.2×) | 456 (1.7×) | 91 (3.2×) | 531 (1.4×) | 127 (5.3×) | 579 (2.2×) |
| programs | 65 (3.0×) | 345 (1.6×) | 92 (3.7×) | 383 (2.0×) | 102 (2.9×) | 532 (1.4×) | 134 (5.0×) | 595 (2.1×) |
| default | 53 (3.7×) | 264 (2.1×) | 80 (4.2×) | 302 (2.5×) | 102 (2.9×) | 453 (1.7×) | 133 (5.0×) | 524 (2.4×) |
| **Ice Lake**, AWS-LC | 191 | 530 | 319 | 728 | 285 | 772 | 607 | 1,208 |
| portable | 97 (2.0×) | 506 (1.0×) | 125 (2.6×) | 558 (1.3×) | 156 (1.8×) | 746 (1.0×) | 191 (3.2×) | 824 (1.5×) |
| mulx | 61 (3.1×) | 329 (1.6×) | 86 (3.7×) | 366 (2.0×) | 94 (3.0×) | 487 (1.6×) | 125 (4.9×) | 545 (2.2×) |
| avx2 | 55 (3.4×) | 296 (1.8×) | 83 (3.9×) | 328 (2.2×) | 70 (4.1×) | 412 (1.9×) | 101 (6.0×) | 450 (2.7×) |
| ifma128 | 42 (4.5×) | 200 (2.7×) | 65 (4.9×) | 220 (3.3×) | 70 (4.1×) | 324 (2.4×) | 97 (6.3×) | 357 (3.4×) |
| programs | 26 (7.4×) | 121 (4.4×) | 47 (6.7×) | 133 (5.5×) | 42 (6.8×) | 201 (3.8×) | 68 (8.9×) | 221 (5.5×) |
| default | 22 (8.5×) | 121 (4.4×) | 45 (7.1×) | 133 (5.5×) | 42 (6.8×) | 201 (3.8×) | 68 (8.9×) | 221 (5.5×) |
| **Sapphire Rapids**, AWS-LC | 168 | 471 | 257 | 625 | 260 | 700 | 500 | 1,010 |
| portable | 83 (2.0×) | 454 (1.0×) | 107 (2.4×) | 497 (1.3×) | 126 (2.1×) | 613 (1.1×) | 165 (3.0×) | 686 (1.5×) |
| mulx | 56 (3.0×) | 318 (1.5×) | 78 (3.3×) | 352 (1.8×) | 85 (3.1×) | 471 (1.5×) | 112 (4.5×) | 526 (1.9×) |
| avx2 | 58 (2.9×) | 329 (1.4×) | 84 (3.1×) | 361 (1.7×) | 76 (3.4×) | 467 (1.5×) | 97 (5.1×) | 507 (2.0×) |
| ifma128 | 39 (4.3×) | 196 (2.4×) | 59 (4.4×) | 216 (2.9×) | 64 (4.1×) | 311 (2.2×) | 87 (5.8×) | 343 (2.9×) |
| programs | 24 (6.9×) | 151 (3.1×) | 43 (6.0×) | 166 (3.8×) | 46 (5.7×) | 248 (2.8×) | 66 (7.6×) | 272 (3.7×) |
| default | 21 (7.9×) | 134 (3.5×) | 40 (6.4×) | 148 (4.2×) | 41 (6.3×) | 206 (3.4×) | 63 (8.0×) | 234 (4.3×) |
| **Emerald Rapids**, AWS-LC | 168 | 473 | 258 | 626 | 261 | 698 | 501 | 1,012 |
| portable | 83 (2.0×) | 453 (1.0×) | 107 (2.4×) | 497 (1.3×) | 125 (2.1×) | 595 (1.2×) | 157 (3.2×) | 659 (1.5×) |
| mulx | 56 (3.0×) | 319 (1.5×) | 78 (3.3×) | 353 (1.8×) | 86 (3.0×) | 457 (1.5×) | 112 (4.5×) | 516 (2.0×) |
| avx2 | 52 (3.2×) | 295 (1.6×) | 75 (3.4×) | 324 (1.9×) | 68 (3.8×) | 420 (1.7×) | 97 (5.2×) | 456 (2.2×) |
| ifma128 | 39 (4.3×) | 196 (2.4×) | 59 (4.4×) | 216 (2.9×) | 64 (4.1×) | 312 (2.2×) | 87 (5.8×) | 343 (3.0×) |
| programs | 22 (7.6×) | 124 (3.8×) | 40 (6.5×) | 136 (4.6×) | 44 (5.9×) | 203 (3.4×) | 64 (7.8×) | 222 (4.5×) |
| default | 22 (7.6×) | 124 (3.8×) | 39 (6.5×) | 136 (4.6×) | 40 (6.6×) | 185 (3.8×) | 61 (8.2×) | 212 (4.8×) |
| **Granite Rapids**, AWS-LC | 166 | 462 | 255 | 622 | 260 | 694 | 491 | 1,004 |
| portable | 81 (2.0×) | 439 (1.1×) | 106 (2.4×) | 481 (1.3×) | 125 (2.1×) | 590 (1.2×) | 156 (3.2×) | 649 (1.5×) |
| mulx | 54 (3.1×) | 304 (1.5×) | 76 (3.3×) | 337 (1.8×) | 86 (3.0×) | 482 (1.4×) | 115 (4.3×) | 536 (1.9×) |
| avx2 | 55 (3.0×) | 314 (1.5×) | 78 (3.3×) | 345 (1.8×) | 66 (4.0×) | 404 (1.7×) | 94 (5.2×) | 440 (2.3×) |
| ifma128 | 39 (4.3×) | 195 (2.4×) | 59 (4.4×) | 215 (2.9×) | 63 (4.1×) | 311 (2.2×) | 86 (5.7×) | 342 (2.9×) |
| programs | 23 (7.1×) | 123 (3.7×) | 41 (6.3×) | 135 (4.6×) | 34 (7.7×) | 194 (3.6×) | 55 (9.0×) | 213 (4.7×) |
| default | 20 (8.2×) | 123 (3.7×) | 38 (6.7×) | 135 (4.6×) | 34 (7.7×) | 181 (3.8×) | 55 (9.0×) | 205 (4.9×) |
| **Zen 2**, AWS-LC | 192 | 547 | 314 | 742 | 321 | 925 | 651 | 1,381 |
| portable | 107 (1.8×) | 572 (1.0×) | 137 (2.3×) | 630 (1.2×) | 173 (1.9×) | 862 (1.1×) | 211 (3.1×) | 947 (1.5×) |
| programs | 63 (3.0×) | 347 (1.6×) | 88 (3.6×) | 385 (1.9×) | 77 (4.1×) | 443 (2.1×) | 106 (6.1×) | 486 (2.8×) |
| default | 63 (3.0×) | 333 (1.6×) | 88 (3.6×) | 230 (3.2×) | 78 (4.1×) | 363 (2.5×) | 106 (6.1×) | 414 (3.3×) |
| **Zen 3**, AWS-LC | 184 | 519 | 304 | 712 | 293 | 854 | 610 | 1,234 |
| portable | 98 (1.9×) | 533 (1.0×) | 125 (2.4×) | 585 (1.2×) | 154 (1.9×) | 760 (1.1×) | 187 (3.3×) | 840 (1.5×) |
| programs | 48 (3.9×) | 275 (1.9×) | 71 (4.3×) | 296 (2.4×) | 59 (5.0×) | 364 (2.3×) | 86 (7.1×) | 390 (3.2×) |
| default | 48 (3.9×) | 274 (1.9×) | 71 (4.3×) | 203 (3.5×) | 59 (5.0×) | 277 (3.1×) | 86 (7.1×) | 312 (4.0×) |
| **Zen 4**, AWS-LC | 177 | 499 | 293 | 694 | 284 | 842 | 593 | 1,207 |
| portable | 95 (1.9×) | 530 (0.9×) | 121 (2.4×) | 582 (1.2×) | 149 (1.9×) | 750 (1.1×) | 182 (3.3×) | 826 (1.5×) |
| avx2 | 44 (4.0×) | 259 (1.9×) | 66 (4.4×) | 283 (2.5×) | 56 (5.0×) | 350 (2.4×) | 83 (7.2×) | 380 (3.2×) |
| ifma128 | 37 (4.7×) | 187 (2.7×) | 58 (5.0×) | 201 (3.4×) | 62 (4.6×) | 305 (2.8×) | 87 (6.8×) | 330 (3.7×) |
| programs | 22 (7.9×) | 114 (4.4×) | 41 (7.2×) | 122 (5.7×) | 36 (7.9×) | 188 (4.5×) | 57 (10.4×) | 201 (6.0×) |
| default | 19 (9.4×) | 114 (4.4×) | 38 (7.8×) | 122 (5.7×) | 36 (8.0×) | 188 (4.5×) | 57 (10.4×) | 202 (6.0×) |
| **Zen 5**, AWS-LC | 147 | 407 | 241 | 557 | 244 | 670 | 483 | 987 |
| portable | 75 (2.0×) | 409 (1.0×) | 97 (2.5×) | 448 (1.2×) | 123 (2.0×) | 591 (1.1×) | 151 (3.2×) | 651 (1.5×) |
| avx2 | 43 (3.4×) | 266 (1.5×) | 61 (4.0×) | 291 (1.9×) | 54 (4.5×) | 361 (1.9×) | 75 (6.4×) | 390 (2.5×) |
| ifma128 | 35 (4.2×) | 185 (2.2×) | 52 (4.6×) | 202 (2.8×) | 57 (4.3×) | 291 (2.3×) | 77 (6.3×) | 318 (3.1×) |
| programs | 15 (9.6×) | 87 (4.7×) | 31 (7.7×) | 94 (5.9×) | 23 (10.5×) | 126 (5.3×) | 41 (11.7×) | 137 (7.2×) |
| default | 15 (9.6×) | 87 (4.7×) | 31 (7.7×) | 94 (5.9×) | 20 (12.4×) | 126 (5.3×) | 38 (12.7×) | 137 (7.2×) |
| **Neoverse N1**, AWS-LC | 262 | 781 | 523 | 1,139 | 521 | 1,687 | 1,275 | 2,585 |
| portable | 232 (1.1×) | 1,389 (0.6×) | 263 (2.0×) | 1,542 (0.7×) | 363 (1.4×) | 2,069 (0.8×) | 405 (3.2×) | 2,284 (1.1×) |
| default | 77 (3.4×) | 421 (1.9×) | 99 (5.3×) | 468 (2.4×) | 109 (4.8×) | 510 (3.3×) | 138 (9.2×) | 578 (4.5×) |
| **Neoverse V1**, AWS-LC | 168 | 504 | 274 | 678 | 281 | 791 | 578 | 1,188 |
| portable | 136 (1.2×) | 822 (0.6×) | 152 (1.8×) | 908 (0.7×) | 134 (2.1×) | 630 (1.3×) | 156 (3.7×) | 697 (1.7×) |
| programs | 46 (3.7×) | 238 (2.1×) | 58 (4.7×) | 269 (2.5×) | 76 (3.7×) | 343 (2.3×) | 91 (6.4×) | 390 (3.1×) |
| default | 46 (3.7×) | 238 (2.1×) | 58 (4.7×) | 269 (2.5×) | 58 (4.8×) | 344 (2.3×) | 73 (7.9×) | 390 (3.1×) |
| **Neoverse V2**, AWS-LC | 162 | 469 | 244 | 618 | 271 | 740 | 503 | 1,065 |
| portable | 124 (1.3×) | 748 (0.6×) | 140 (1.7×) | 826 (0.7×) | 122 (2.2×) | 570 (1.3×) | 142 (3.5×) | 630 (1.7×) |
| programs | 35 (4.6×) | 201 (2.3×) | 47 (5.2×) | 221 (2.8×) | 56 (4.9×) | 282 (2.6×) | 69 (7.3×) | 314 (3.4×) |
| default | 31 (5.2×) | 174 (2.7×) | 42 (5.8×) | 198 (3.1×) | 51 (5.4×) | 282 (2.6×) | 64 (7.9×) | 314 (3.4×) |
| **Neoverse N3**, AWS-LC | 197 | 568 | 301 | 756 | 372 | 1,158 | 670 | 1,574 |
| portable | 145 (1.4×) | 847 (0.7×) | 160 (1.9×) | 937 (0.8×) | 145 (2.6×) | 642 (1.8×) | 167 (4.0×) | 710 (2.2×) |
| programs | 53 (3.7×) | 269 (2.1×) | 64 (4.7×) | 301 (2.5×) | 90 (4.1×) | 412 (2.8×) | 105 (6.4×) | 469 (3.4×) |
| default | 46 (4.3×) | 269 (2.1×) | 58 (5.2×) | 301 (2.5×) | 63 (6.0×) | 344 (3.4×) | 78 (8.5×) | 398 (4.0×) |

### Work between calls

Wide vector code does best when calls run back to back, for the reasons discussed in [chapter 11](../../writeup/11-machine.md#choosing-a-register-width). The server cost of one ECDH on the Intel cores is shown below, with 30 to 3,000 µs of scalar work between successive calls (columns scalar_*). A cell with too few undisturbed samples shows a dash.

| core | code | P-384: 30 µs | 300 µs | 3,000 µs | P-521: 30 µs | 300 µs | 3,000 µs |
|---|---|---|---|---|---|---|---|
| Cascade Lake | AWS-LC | 553 | 553 | 557 | 767 | 767 | 768 |
|  | portable | 562 | 563 | 573 | 870 | 870 | 874 |
|  | avx2 | 430 | 554 | 824 | 549 | 674 | 956 |
|  | programs | 345 | 346 | 351 | 533 | 533 | 607 |
|  | default | 264 | 265 | 266 | 455 | 455 | 523 |
| Ice Lake | AWS-LC | 531 | 530 | 533 | 775 | 775 | 778 |
|  | portable | 508 | 510 | 510 | 749 | 748 | 756 |
|  | mulx | 331 | 332 | 328 | 489 | 489 | 734 |
|  | avx2 | 302 | 329 | 674 | 413 | 413 | 681 |
|  | ifma128 | 201 | 201 | 203 | 326 | 326 | 332 |
|  | programs | 122 | 122 | 362 | 206 | 234 | 590 |
|  | default | 122 | 122 | 368 | 205 | 233 | 570 |
| Sapphire Rapids | AWS-LC | 472 | 473 | 478 | 700 | 700 | 699 |
|  | portable | 455 | 455 | 459 | 625 | 614 | 602 |
|  | mulx | 318 | 319 | 322 | 476 | 505 | 701 |
|  | avx2 | – | 378 | 578 | 490 | 509 | 693 |
|  | ifma128 | 196 | 198 | 198 | 312 | 313 | 317 |
|  | programs | 153 | 156 | 156 | 250 | 252 | 255 |
|  | default | 135 | 138 | 140 | 208 | 210 | 213 |
| Emerald Rapids | AWS-LC | 473 | 475 | 477 | 700 | 699 | 702 |
|  | portable | 455 | 456 | 461 | 598 | 598 | 600 |
|  | mulx | 320 | 320 | 326 | 480 | 500 | 499 |
|  | avx2 | 308 | 345 | 558 | 432 | 441 | 445 |
|  | ifma128 | 197 | 198 | 204 | 312 | 313 | 316 |
|  | programs | 127 | 130 | 133 | 215 | 224 | 226 |
|  | default | 127 | 129 | 135 | 187 | 190 | 195 |
| Granite Rapids | AWS-LC | 464 | 469 | 472 | 697 | 697 | 704 |
|  | portable | 441 | 440 | 445 | 597 | 594 | 599 |
|  | mulx | 304 | 305 | 310 | 490 | 507 | 712 |
|  | avx2 | 333 | 346 | 358 | 413 | 416 | 432 |
|  | ifma128 | 196 | 197 | 201 | 311 | 312 | 308 |
|  | programs | 124 | 125 | 129 | 201 | 205 | 217 |
|  | default | 124 | 126 | 130 | 182 | 182 | 191 |

Ice Lake powers down its wide units during long pauses, and the cost of ifma after such pauses differs by up to about 30% from host to host and from run to run ([pauses.csv](../clock/results/ice-lake-8375c/pauses.csv), [small.csv](small.csv)). A 1 KiB memcpy every 0.4 ms keeps the 256-bit unit powered up (columns copy_*; [appendix E](../../writeup/E-results.md#ice-lake)). Sapphire, Emerald and Granite Rapids show no comparable jump in ifma, whose multiplications are [paced by fences](../../writeup/11-machine.md#effect-of-the-fences) on these cores. The backends mulx and avx2, which these cores do not select, can lower their clock.

### Cold caches

A cold [k]G must wait for its code and tables. The table gives, for P-384 / P-521, the extra cost above a warm call. From memory, a larger library takes longer to flush, and the pause before its call grows accordingly (column gap_us of summary.csv).

| extra thousand cycles | L1 and L2 displaced: default | programs | AWS-LC | from memory: default | programs | AWS-LC |
|---|---|---|---|---|---|---|
| Cascade Lake | 9 / 10 | 7 / 10 | 7 / 8 | 23 / 26 | 27 / 26 | 35 / 43 |
| Ice Lake | 7 / 10 | 7 / 10 | 6 / 7 | 24 / 37 | 28 / 37 | 40 / 50 |
| Sapphire Rapids | 10 / 10 | 12 / 14 | 12 / 16 | 25 / 31 | 31 / 40 | 49 / 67 |
| Emerald Rapids | 8 / 10 | 8 / 13 | 13 / 15 | 24 / 29 | 25 / 37 | 58 / 78 |
| Granite Rapids | 10 / 19 | 10 / 19 | 12 / 15 | 29 / 41 | 29 / 39 | 70 / 90 |
| Zen 2 | 3 / 2 | 3 / 3 | 3 / 3 | 28 / 34 | 28 / 35 | 48 / 60 |
| Zen 3 | 3 / 4 | 3 / 3 | 3 / 3 | 22 / 30 | 22 / 29 | 37 / 58 |
| Zen 4 | 2 / 2 | 2 / 2 | 3 / 3 | 25 / 29 | 25 / 30 | 53 / 68 |
| Zen 5 | 3 / 3 | 3 / 4 | 3 / 4 | 31 / 34 | 31 / 46 | 79 / 102 |
| Neoverse N1 | 2 / 3 |  | 4 / 4 | 12 / 15 |  | 31 / 40 |
| Neoverse V1 | 2 / 2 | 2 / 1 | 2 / 4 | 11 / 20 | 11 / 18 | 29 / 43 |
| Neoverse V2 | 3 / 2 | 2 / 2 | 2 / 2 | 14 / 15 | 12 / 11 | 20 / 22 |
| Neoverse N3 | 2 / 5 | 2 / 3 | 4 / 10 | 31 / 30 | 23 / 22 | 52 / 58 |

### Other libraries

The baseline is AWS-LC, since at every operation on x86-64 it is the fastest of the other libraries in these tables or ties with the fastest. The closest to it are graviola, whose P-384 ECDH trails it by 0 to 11%, and RustCrypto, whose P-521 signing trails it by 8 to 33%. OpenSSL, built with its [nistp option](../VERSIONS.md), is slower than AWS-LC by factors of 1.1 to 4.2. Verified Garbage is timed [separately](#comparison-with-verified-garbage).

On Arm there are exceptions for P-521. In ECDH, AWS-LC is slower than that build of OpenSSL by a factor of 1.06 on Neoverse V1, 1.03 on V2 and 1.37 on N3; in verification on N3 it is slower than that build by a factor of 1.06. In signing, AWS-LC takes 1.04 times as long as RustCrypto on V1 and 1.15 times as long on N3. The C implementation needs less time than any of them in these calls.

As a point of reference, AWS-LC on Ice Lake spends 85 thousand cycles on X25519 and 158 on P-256 ECDH. On the same core, ECDH in the C implementation runs in 121 on P-384 and 201 on P-521.

### Conditions

- The machines, described in [RESULTS.md](../RESULTS.md#machines), are shared cloud hosts with server cores; the sets of one machine can come from different hosts of its type. Cycle counts are derived from time and a probe of the clock, since no run read performance counters.
- Every figure is the median over up to twelve processes. On cores with two threads, a sample is discarded if the window probe before or after it shows the SMT sibling thread running.
- The signing of the C implementation includes RFC 6979 with AWS-LC's HMAC, and its ECDH includes getrandom for the seed. Decoding and validating the point are part of both its ECDH and its verification.

## The C and Rust implementations

[small.csv](small.csv) gives the timings of the C, Rust and Go implementations in microseconds per call, rounded to four digits (the runs *go*, *go-std* and *ssbd* are rounded to three digits and give no spread). Its rows are produced by [small_rows.py](../small_rows.py). Tables are in [appendix E](../../writeup/E-results.md#the-c-and-rust-implementations) for the C and Rust implementations and in [the Go implementation's README](../../go/README.md#speed) for Go. A blank cell means that the operation is either not offered or was not timed.

Each row names its run in the first column. Two rows can be compared only if they were timed in the same run on the same processor. All runs except *mac*, which was timed on Apple processors, belong to [beside.sh](../beside.sh). The processors and clocks of the runs other than *alone* and *mac* are listed in [small-hosts.csv](small-hosts.csv).

| run | contents | statistic | randomness in the call |
|---|---|---|---|
| beside | the C and Rust implementations and AWS-LC | the median over processes of the lower quartile | keygen draws its scalar, and the ecdh of the C and Rust implementations draws its seed for the [random scale](../../writeup/04-variable-base.md#random-scale) (getrandom); in sign, they derive the nonce by RFC 6979 with AWS-LC's HMAC |
| builds | [builds](../VERSIONS.md#builds-of-the-c-implementation) of the C implementation with other CPU feature words, and the portable backend compiled by three compilers | as in *beside*; for scalar-3000, the median of the server cost | as in *beside* |
| three | the C and Go implementations and AWS-LC in one process | as in *beside*; for small-go, the cost of entering Go is deducted | as in *beside* and *go* |
| keys, combs | verification with the tables of 256 keys in turn; other layouts of the stored combs | as in *beside* | as in *beside* |
| alone | [code/small/tests/bench.c](../../code/small/tests/bench.c) | the least of the medians | none; the scalar, seed and nonce are given as inputs |
| mac | Apple M2 and M4 in virtual machines, on the performance cores except where named otherwise | the median of the medians of three to nine processes, from [mac/speed.c](../mac/speed.c) | drawn as in *beside*, but from arc4random; the nonce is SHAKE256 of the key, the digest and random bytes |
| go, go-std | [the Go implementation](../../go/README.md#speed) and Go's standard library, each next to AWS-LC | as in *beside*; for warm calls of small-go, minus the cost of entering Go | left to the libraries |
| ssbd | the Go implementation and AWS-LC on Ice Lake, Emerald Rapids and Granite Rapids, with speculative store bypass enabled (warm), disabled around the secrets of the Go implementation (ssbd-around) or disabled throughout (ssbd-thread) | as in *go*, in separate processes for each setting | as in *go* |

The other columns of small.csv are these.

- library: the names are described in [VERSIONS.md](../VERSIONS.md). The name small stands for the C or Rust implementation with all features that detection (`fastp_cpu`) reports.
- compiler, field: set for the C, Rust and Go implementations. The compiler rustc indicates the Rust implementation, and field gives the backend.
- scenario: warm has the meaning given in [README.md](../README.md#scenarios); cold-all denotes cold-mem (which flushes the library's code and static data from the caches) combined with `-H` (which also flushes the heap); sleep-1000 is a call made after a 1 ms sleep; and scalar-3000 is the scenario scalar with 3,000 µs between calls. On the Macs, cold follows a walk over 64 MiB of data and 512 KiB of code.
- processes: the smallest number of processes on which any one cell of the row is based; spread: the greatest ratio, over the cells of the row, of the slowest process to the fastest.
- operations: keygen, mul_base, ecdh, sign and verify match [adapter.h](../adapter.h). verify_one runs verification repeatedly with one key's per-key tables, and verify_table runs it with the per-key tables of 256 keys. ecdh_one performs ECDH with one peer's stored tables. prepare_key, prepare_peer and init are the functions with those names (in Go, NewPublicKey and NewPeer).

The runs *beside*, *builds*, *three*, *keys*, *combs* and *alone* used shared hosts of the types in the tables by machine, with six processes running at a time. On these hosts, Zen 4, Zen 5 and the Neoverse cores have one thread per core, and they run without the [window probe](../README.md#shared-cores) (option `-A`). Back to back, nine rows in ten have a spread of at most 1.05. Several things add variation.

- The clocks of some hosts changed between processes. When a run was repeated for that reason, the rows are taken from the run in which AWS-LC's times were steadier.
- On Zen 2 to Zen 5, up to about one copy of the shared object in a hundred is slow, taking up to 2.7 times as long as usual (1.17 times on Zen 3, 1.12 times on Zen 4; [copies.csv](copies.csv), from [copies.py](../copies.py)). Such a process is visible in the spread but not in the median.
- After a sleep, the times on Ice Lake, Zen 2 and Zen 3 depend on what else the host runs.
- On Zen 5, the P-521 times of processes running Go's standard library fall into two groups, and the rows show the faster group.

[loaded.csv](loaded.csv), from [loaded_rows.py](../loaded_rows.py), contains further runs on such hosts. The run *narrow* times ifma and ifma128 on Ice Lake with 1 ms between calls. The run *sibling* times calls while an empty loop of bash keeps the other thread of the core busy, and *sibling-dash* does the same with an empty loop of dash, selected with `LOOP=dash`. The rows of *sibling* on Sapphire Rapids combine 36 processes from two hosts.

## Comparison with Verified Garbage

[Verified Garbage](https://github.com/pyca/verified-garbage) is in most calls the fastest of the other libraries that we time. The file [verified-garbage-cores.csv](verified-garbage-cores.csv), from [beside_rows.py](../beside_rows.py), covers twelve cores, and Zen 2, a thirteenth core, has rows without the crate. The tables are in [appendix E](../../writeup/E-results.md#comparison-with-verified-garbage). The crate is timed in processes of three kinds:

- with AWS-LC (commit f1d1d33 and release 0.1.1, in the rows without a suffix);
- with AWS-LC and the C implementation (the commit only; rows small, and the suffix +c);
- with the Go implementation (rows small-go, and the suffix +go).

For calls back to back, the processes of a row agree within a factor of 1.08, except on Ice Lake, where the factor reaches 1.22, and on Emerald Rapids, where it reaches 1.11. On Ice Lake, the crate signs on P-384 in about 19.3 µs in some processes and in about 23.4 µs in the others, and the commit generates a key in about 12.0 or 14.5 µs. The rows of the commit belong to the slower groups. The other settings are noisy. The spread reaches a factor of 1.7 for calls from memory and 1.8 for calls after a sleep (2.0 and 2.4 in two rows of the Go implementation), and the server costs of short calls on Emerald and Granite Rapids differ between processes by a factor of up to 3.5 (columns low and high, [ratios-more.txt](ratios-more.txt)).

### Hosts and processes

- *Statistic.* Each figure, in microseconds, is the median over four to twelve processes of the lower quartile of each, and in scalar-1000 of the server cost of each. The column processes shows how many processes had enough samples.
- *Hosts.* All hosts are virtual machines: a Xeon 8481C (Sapphire Rapids, at 3.0 GHz), EPYC 7R32, 7B13, 9B14 and 9B45 (Zen 2 to 5), and a Cascade Lake, Ice Lake, Emerald Rapids, Granite Rapids, Neoverse N1, V1, V2 and N3. Zen 3 to 5 and the Neoverse cores run without the window probe. The V1 host used for the rows with AWS-LC and Go does not report SVE.
- *Processes with the C implementation.* The rows small and +c come from different machines of the same types, and one object held both curves of the C implementation. Warm times for the commit agree within 1.2% between the rows +c and the rows without a suffix, except for key generation and signing on Granite Rapids, which are 5% faster in the rows +c. Computed relative to these faster times, the Go implementation's ratios in those calls would be 1.10 to 1.30 and not 1.16 to 1.36.
- *Model number.* The C and Go implementations set up their IFMA code according to the model number, and on some Granite Rapids hosts the hypervisor reports a different one. On those hosts they were given the settings for Granite Rapids (`make small small-go ADD=1024 MODEL=0xa06d1`). The rows small, +c and small-go and the runs *go* and *ssbd* come from such hosts.

### Rows of the Go implementation

The rows small-go measure [the Go implementation](../../go/README.md) in separate processes alongside AWS-LC and, after a sleep and from memory, alongside the Verified Garbage crate (rows with the suffix +go). The processes of these rows and of the runs *go*, *go-std* and *ssbd* ran on machines of the same types as those used for the rows without a suffix ([clocks](small-hosts.csv)). After a sleep, the times depend on what else the host runs. The rows for Granite Rapids, Neoverse N1 and V1 come from the host on which AWS-LC's times were steadiest. Processes with Go have more memory to flush, so each of their calls from memory is preceded by a longer pause than in the other processes, and among these calls those of the Go implementation wait longest.

The cost of entering Go from the benchmark program, timed in the rows of the operation nothing, is subtracted from warm calls, where it is about 0.1 µs. After a sleep (1.4 to 4.6 µs) and from memory (2.8 to 8.7 µs) it stays in: subtracted, it would leave two calls faster after a sleep than back to back.

Sapphire Rapids, Zen 3, Zen 4, Zen 5, Neoverse V2 and N3 have no rows after a sleep or from memory for small-go, +go and the run *go*. The rows time the code in go/ that runs in a build with cgo, apart from one call and one test of a flag in each drain of the nonce generator; the flag selects [`drainSlowly`](../../go/README.md#constant-time), which no row calls. Relative to AWS-LC, the warm times of the run *three* agree with those of the run *go* within 2% on ten cores, within 3% on Sapphire Rapids, within 4% on Emerald Rapids and within 6% on Granite Rapids.

The times also depend on the link. A second build, linked with its functions in another order (`GOFLAGS=-ldflags=-randlayout=1 make small-go`), was timed beside the first. On one host, the times of warm key generation, ECDH, signing and verification differ by up to 1.1% between the two links, by up to 2% on Cascade Lake and Ice Lake, and by up to 2.5% on Zen 2. Two V1 hosts differ by up to 0.4% in one link ([go-links.csv](go-links.csv)).
