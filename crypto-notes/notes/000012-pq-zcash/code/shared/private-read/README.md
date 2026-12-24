# Reading a record privately from one server

This prototype fetches a 1,638-byte record without telling the server which one. A first level selects the same position in each block of the table, and a second selects the block. Privacy rests on key-dependent Ring-LWE. Appendix A.4 of [the page on pruned epochs](../../../notes/sets/pruned-epoch-nonspend.md) specifies the scheme.

We follow [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), and use lattice parameters from their Table 1 with our own rounding. We also draw on [InsPIRe](https://eprint.iacr.org/2025/1352) and [ReinsPIRe](https://eprint.iacr.org/2026/1934), by Akhavan Mahdavi, Patel, Seo and Yeo.

- `read.c` builds tables, and makes, answers and decodes queries. `sh build.sh` compiles it with clang into `libread.so`, which `private_read.py` wraps for Python.
- `python3 test.py` reads 32 records back from a small table (`test.out`).
- `arith.h` has the arithmetic and sampling, `kernels.h` the server's matrix products, `pack.h` the packing of ciphertexts, and `wire.h` their encoding. They use AVX-512 where the compiler targets it, unless `-DNO512` is set.
- `failure_bound.py` computes the bound in Lemma 15 of that page on the probability that an honest reply decodes wrongly. `failure_bound.out` has it for these records and for the page's short entries.

Each read of a table needs its own secret seed `sd`, since two queries under one seed differ only at the positions that they ask for, which gives those away (the third line of `test.out`). A table holds at most 2,048 blocks, and a process can use only one public seed. A reply whose last byte is 255 stands for no reply: none of the four candidates for the block that the server builds online passed the test for smallness in that lemma's proof. To size and time a read of a large table, `gt_fill` repeats the blocks of a small one.
