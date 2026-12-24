# Vector NTT

`ntt.h` has negacyclic number-theoretic transforms modulo 30-bit primes, with Shoup multiplication and Montgomery reduction. Its macro `BEST` gives the shortest of several runs, in ticks of the time-stamp counter.

It needs x86-64 and GCC's vector extensions. Choose the number of vector lanes with `-DW=4`, `-DW=8` or `-DW=16`. These need SSE4.1, AVX2 and AVX-512 respectively.

`selftest.c` compares products by the transform with schoolbook products, and `selftest.out` has its output for the three widths. [The key-switching benchmark](../../zero-knowledge/private-server-proving/keyswitch.c) for private proving on a server uses this header.
