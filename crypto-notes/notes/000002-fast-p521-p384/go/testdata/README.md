# Test data of the Go implementation

Vectors and expected values for the tests of the [Go implementation](../README.md) of [this note](../../README.md):

- `*_test.json.gz`: files from `testvectors_v1` of [Wycheproof](https://github.com/C2SP/wycheproof), unchanged, as shipped in the crate `wycheproof` 0.7.0 (`src/data`), compressed with `gzip -9n`. A file can be checked against upstream with `zcat F | sha256sum`. Apache 2.0; the licence is in LICENSE.wycheproof.
- `rfc.txt`: RFC 6979, A.2.6 and A.2.7 (key, nonce, digest, signature), and RFC 5903, 8.2 and 8.3 (key, peer, secret).
- `nist.txt.gz`: NIST CAVP (FIPS 186-3 ECDSA KeyPair, PKV, SigGen, SigVer; SP 800-56A KAS ECC validity), works of the United States government, taken from the Python package `cryptography_vectors` 50.0.2, one case per line with messages replaced by digests, as selected by [convert.py](../../code/small/testdata/convert.py).
- `slow.txt`: inputs that need many divsteps for one of the moduli and rules ([chapter 7](../../writeup/07-inversion.md#step-bounds)), of the kind that [slow_fixed.cpp](../../proofs/tools-divstep/slow_fixed.cpp) finds.
- `constants.txt`: for each curve and *backend* (`field` in the code: the arithmetic modulo p for one kind of multiplier, such as IFMA or AVX2), one hash of what the package sets up for that curve, whether at start-up or on first use (`TestConstants`). The tables of the base point are included; the fence instructions and register widths chosen per processor core are excluded. The hashes come from a build whose constants, other than these tables, the [Lean proofs of the package](../../proofs/NistP/GoSmall/README.md) read.
- `instructions.txt`: the instructions that the assembly may use, in [three classes](../ASSEMBLY.md#instructions-on-secrets) (`TestInstructions`).
- `paces.txt`: the numbers of fences and of 512-bit instructions in each call, for each core (`TestPaces`).

Scripts and their data:

- `fuzz.sh`: runs the fuzz targets for a long time.
- `modes.sh`: runs the tests in the default build and in the configurations in which other code paths run (the tag `purego`, for example, and arm64 under qemu at several vector lengths), and checks that an amd64 build for NetBSD selects no backend in assembly.
- `plugin/`: a plugin and the program that opens it, for one of these configurations.
- `conditions/`: the tool and the list of exceptions for the test which checks that every condition, in Go and in the assembly, is both met and missed.
- `count.sh`, `count.txt`: the counts of lines and of instructions that [the package's page](../README.md) and [ASSEMBLY.md](../ASSEMBLY.md) report.
- `fields.sh`, `fields.csv`: per-call timings for every backend that a processor runs.
