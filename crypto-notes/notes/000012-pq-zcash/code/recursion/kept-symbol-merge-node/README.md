# Code for extracting from deep merges

These programs give the figures of [Extracting from deep merges with one kept symbol per node](../../../notes/recursion/kept-symbol-merge-node.md). The output of each is in the `.out` file of the same name.

`node.py` treats the concrete node of Proposition 17. It counts the bytes of a body, a stub and a cut and the hash calls of Check, and computes the round errors and the constants of Proposition 16. It then finds the work at which the whole bound of Theorem 1(a) reaches 1/2 and $2^{-20}$, with and without symbols on the leaves, and does the same for nested rewinding. Next come the count for keyed mode at the end of Section G and the bound for the large $D$ of Section E, with descent, where an entry of 0.0 means less than $2^{30}$ work. The last line is the loss from drawing the last challenge from 10 bits for each column (Section A). Run `python3 node.py`.

`bits.py` evaluates Theorem 1 for the folding scheme that Section J assumes. It prints the loss of the reduction, the bits that it proves against classical attackers, and the caps set by the 16-byte symbol and the keyed hash. For comparison it also prints the loss of nested rewinding without symbols, and the depth from which symbols do better. The bits leave out the decoding time; the script prints the work above which decoding is the smaller cost, by Gaussian elimination and with an estimate for fast interpolation. It ends with the figures for application hashes, the union bound, symbols on leaves and keyed mode. Run `python3 bits.py`.

`symbol.c` times the computation of one symbol by Horner's rule, with $2^{16}$ and $2^{18}$ coefficients, and prints the best of 20 runs. It does so over $GF(2^{128})$, and over a degree-4 extension of a 40-bit prime field, where a random matrix stands in for multiplication by the point. This is the cost of computing the symbol, and does not include proving it. The saved output is from one core of an Intel Xeon 8488C. On an x86 machine with carry-less multiplication, run:

```sh
gcc -O3 -march=native symbol.c -o symbol && ./symbol
```
