# Trial decapsulation with one re-encryption

This code scans records under many ML-KEM-1024 keys. It decrypts under each key, selects one by the record's tag, and re-encrypts once. [One re-encryption for many keys](../../../notes/delivery/trial-decapsulation.md) explains the method and proves its bounds. The record format is [the recursive design's eight-key memo](../../../notes/systems/recursive-design-specification.md#memo-the-default-payment-protocol), and the numbers passed to the hash `H` are the tags and arguments that it lists. In the code a record is an *entry*, and the public list that it points into is a list of *pairs*.

The scanner rejects invalid ciphertexts explicitly, which departs from FIPS 203's interface. Every other reader of the same account must do so too.

## Using the scanner

Include `setup.h`, and link `mlkem_ct.c` for key generation. `build.sh` generates the two headers that it also needs into `bin/`.

- `fs::open(a, fmt, g, t, net, chain, na, au, vr, nv)` builds the key tables in `a`. Here `fmt` is the memo version, and `net` and `chain` identify the network and the chain in every hash. It takes `na` distinct view roots `vr`, the secrets from which an account's keys derive, with `g` keys each. Each root is shared by `nv` accounts, listed in `au`, and a record has `t` 32-byte words of text. It returns 0 unless the roots are distinct, `g` is a power of two, `g * na` is at most 256, `nv` is 1 to 4 and `t` is 1 to 16.
- `fs::entries(a, es, n, recv, sent)` scans `n` records. It writes the payments received to `recv`, and those that the accounts sent, opened with their outgoing viewing keys, to `sent`. It returns 0 if a list has more than 4,095 pairs, since the tag would then be shorter than 124 bits.
- To wipe the secrets, call `entries(a, 0, 0, 0, 0)` in each thread and then `shut(a)`.

| Files | Contents |
| --- | --- |
| `scan.h`, `setup.h` | The scanner and its key tables |
| `lanes.h`, `blake3_lanes.h` | Vector arithmetic for AVX2, SSE4, NEON and plain C. The signed Montgomery reduction is [Seiler](https://eprint.iacr.org/2018/039)'s, and Barrett reduction uses the multiplier nearest to $2^{26}/q$, as CRYSTALS-Kyber does |
| `gen_keccak.py`, `gen_interleave.py` | Generators for Keccak, and for AArch64 assembly that overlaps it with BLAKE3 |
| `reference.h`, `mlkem_plain.c`, `blake3.h` | A plain writer, and a plain reader that decapsulates under every key |
| `baseline/` | Standard decapsulation key by key, with AWS-LC (the crate `aws-lc-sys`) and with [the library of note 000003](../../../../000003-fast-mlkem-mldsa/code/) |
| `terms.py` | The page's constants and bounds, and a day's scan from `timing.out`; its output is `terms.out` |

## Building and timing

`bash build.sh a` builds `test.cpp` for AVX2 as `bin/a`, and the script's first line lists the other targets. With `-DEVERY=1` the scanner re-encrypts under every key instead, for comparison.

| Command | What it does |
| --- | --- |
| `bin/a s 2 8 256` | Times a scan of 256 records, with 2 words of text, under 8 keys |
| `bin/a s 2 8 256 8 4095` | The same for eight accounts and a list of 4,095 pairs |
| `bin/a p 2 8 16` | Marks the scan's phases for a tracing tool (`marks.h`) |

`timing.sh` runs the scanner in all the page's settings, plus the baselines, and writes `timing.out`, which names the processor. The baseline needs Rust, CMake and note 000003 beside this one.

## Tests

The tests need Clang, LLD, the AArch64 cross compiler and QEMU in user mode.

`test.sh` writes `test.out`. On twelve builds, it compares the scanner with the plain reader on 23 kinds of record. They differ only on a payment made under the rejection key, which the scanner is meant to refuse. Nine deliberately weakened scanners all fail the comparison. With the tag cut down to a 6-bit position, the scanner misses 34.4% of valid records, against a predicted 33.8%. The script also checks that the arithmetic cannot overflow (`bounds.cpp`) and that secrets are wiped (`wipe.cpp`).

[The leak tests](../../../bench/ct/README.md) trace the keys and the records through the machine code of eleven of the twelve builds, in five public shapes, and time the scanner on the 23 kinds of record. `-DMUT=10` through `15` plant leaks for them to find.

They leave out key setup, where FIPS 203's matrix sampling takes a time that depends on the public key ([Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399)).
