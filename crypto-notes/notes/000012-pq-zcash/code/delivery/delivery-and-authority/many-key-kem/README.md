# The many-key KEM

This is the KEM of Appendix B.5 in [Exact records for light wallets, and the price of not scanning](../../../../notes/delivery/delivery-and-authority.md). A wallet has 32 to 4,096 Module-LWE keys on one shared matrix. A trial ranks all of them in a subring, and decodes and re-encrypts once.

| File | What it holds |
|-|-|
| `kem.h`, `common.c` | The interface, the shared parameters, the hashes and the binary code |
| `ref.c` | A portable reference that follows the text and multiplies in the whole ring |
| `fast.c`, `lanes.h` | The vector code, compiled once for AVX2 and once for AVX-512 with VNNI |
| `test.c` | Round trips, agreement of all intermediate scores, and malformed, foreign and misdirected ciphertexts |
| `reference.py`, `vectors.txt` | An independent model in Python that recomputes the vectors, and opens OpenSSL's ML-KEM-1024 encapsulations to an address key |
| `mutants.py` | Plants faults in the sources, one at a time, and runs the quick tests and the vectors on each |
| `bench.c` | Times the table, single and batched trials, Enc and Fill |
| `bounds.py` | The terms of Lemma (no miss), the bias that the private offset removes, block sizes, and what the factor for many keys leaves of them |

`sh run.sh` builds everything and rewrites the outputs in a few minutes. `sh bench.sh` prints the times, and `bench.out` records them for one machine. The C code needs clang on x86-64 with AVX2, and BLAKE3's C sources at the path `BLAKE3`. The scripts need numpy and blake3, and OpenSSL 3.5 at the path `OPENSSL`.

## Encodings

Keys, $u$ and $v$ are packed as in FIPS 203, at 12, 10 and 4 bits. The matrix entry $A_{ij}$ is SampleNTT of the network's seed with the bytes $j,i$. The dithers for $u$ take the bytes $i,4$, and the one for $v$ takes $4,4$. Each public hash is BLAKE3 under the key derived from the context `many-key KEM TAG`.

A seed is a string of 256 bits that is zero at positions 0, 1, 2, 4, …, 128, where the code puts its checks. In a short vector, coefficient $4i+a$ of polynomial $m$ comes from nibble $16i+4m+a$ of the stream. The coins are $r$, $e_1$, $e_2$ and $\beta$, in that order. The pad of coefficient $4i+a$ is nibble $64a+i$, so the first ranking needs only its first 32 bytes. Ties go to the lowest index in the first ranking, and to the earlier finalist in the second.

The ledger derives the KEM seed and the tag of an address from the detection key. One call of keyed BLAKE3 stands in for each here. Enc expects a canonical seed and a key that has passed `ek_valid`, the modulus check of FIPS 203. The tests draw all keys and seeds from a counter.

## Limits on constant time

[The leak tests](../../../../bench/ct/README.md) cover both builds of the vector code. The reference is not constant-time, and stack buffers are not erased after a trial.
