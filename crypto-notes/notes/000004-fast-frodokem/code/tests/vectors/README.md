# Known-answer tests

The unit tests in [tests.rs](../../src/frodo/tests.rs) read their test vectors from [frodo.txt](frodo.txt), which contains 90 blocks in all. The expected values are all taken from other implementations: [Botan](https://github.com/randombit/botan) 3.13.0, from Jack Lloyd and the Botan authors, with FrodoKEM written by Lloyd, René Meusel and Amos Treiber, or [liboqs](https://github.com/open-quantum-safe/liboqs) 0.15.0. Botan is under the BSD 2-Clause License and liboqs under the MIT License.

| Kind | Blocks | Source |
|---|---|---|
| `kat` | 36 | Botan's `src/tests/data/pubkey/frodokem_kat.vec` (SHA-256 `d05df50e…07faa25`), generated from the known answers of the FrodoKEM team's reference code, [PQCrypto-LWEKE](https://github.com/microsoft/PQCrypto-LWEKE): the first 3 of the 25 cases of each set. `seed` seeds the AES-256 CTR_DRBG of NIST's generator, and the keys and the ciphertext are given as 16 bytes of SHAKE256. |
| `rsp` | 6 | liboqs's `tests/KATs/kem/kats.json`: its six FrodoKEM entries, which are the eFrodoKEM sets, each with the SHA-256 of the response file of 1 case and of 100. |
| `rejected` | 12 | Secrets that Botan decapsulates from the ciphertext of each set's first case with one bit changed: bit 0 and then bit 7 of each of the first two and last two bytes of c1 and of c2 and, where there is a salt, of its first and last byte. `ss_shake` is 16 bytes of SHAKE256 of the secrets, in that order. |
| `changed` | 36 | Three of those secrets for each set in full, for the ciphertext with `xor` XORed into byte `at`. |

The `kat` and `rsp` cases check the private key in the encoding given in the [FrodoKEM draft](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/). They also load the key from that encoding and decapsulate with it. In every set, the first `kat` case is run under several selections of assembly routines; together these selections exercise every FrodoKEM routine the processor can run.

Two longer tests over the complete sets are ignored by a plain `cargo test` and run by `check.sh full`. `botan_in_full` reads all 300 cases from the file that `FRODO_BOTAN_KAT` points to, while `liboqs_in_full` computes all 600 cases in the response files.

The file can be regenerated from the two source trees with [generate.py](generate.py). The script copies over the `kat` and `rsp` blocks. Before computing the other blocks with Botan, it confirms that Botan reproduces the first case of each set. `check.sh full` compares what the script produces with frodo.txt.

```
(cd "$BOTAN_SOURCE" && ./configure.py --minimized-build --enable-modules=ffi,frodokem,frodokem_aes && make libs)
python3 generate.py "$BOTAN_SOURCE" "$LIBOQS_SOURCE" | cmp - frodo.txt
```
