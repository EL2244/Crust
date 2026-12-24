# Test vectors

Published vectors for the AES-128, AES-128-GCM, SHA-3, SHAKE and ML-KEM-768 of `tf-core` and `tf-tcp`. The files in this folder are run by `cargo test` and, on builds for AVX2 and AVX-512, by `scripts/vectors.sh`. The format is that of [note 000003](../../../../000003-fast-mlkem-mldsa/vectors/README.md): one case per line, byte strings in hexadecimal, and `-` for an empty field. Three kinds of line are added here.

    aes key plaintext ciphertext                             one or more blocks, each encrypted alone
    gcm OK key nonce associated plaintext ciphertext tag     OK is 0 if the tag is wrong
    shake-monte BITS shortest longest seed output...         a chain of 100,000 hashes, with 16 bytes of every 1000th output

| Files | Source | Cases here | Complete |
| --- | --- | --: | --: |
| `acvp_kem.txt`, `wycheproof_kem.txt` | ACVP and Wycheproof, through note 000003 | 5, 24 | 70, 509 |
| `cavp_sha3.txt`, `cavp_shake.txt` | CAVP, through note 000003 | 28, 91 | 52, 3,182 |
| `edge_kem.txt`, `edge_shake.txt` | The constructed cases of note 000003 | 3, 2 | 3, 2 |
| `cavp_aes.txt`, `cavp_gcm.txt`, `cavp_monte.txt` | NIST's CAVP vectors, from the Python package cryptography_vectors 50.0.2 | 304, 87, 2 | 304, 4,083, 2 |
| `wycheproof_gcm.txt` | C2SP's [Wycheproof](https://github.com/C2SP/wycheproof) for GCM and GMAC, from the Rust crate wycheproof 0.7.0, under [its licence](LICENSE.wycheproof) | 136 | 136 |

Cases for operations that the code lacks are left out: other key and nonce lengths, SHA-3 on messages that are not whole 64-bit words, inputs of the wrong length (every length is fixed by the types), wrong tags below 128 bits, and checks of decapsulation keys along with keys that are malformed or not reduced (a party uses only the key it has just generated; the code has no encoding for it). Valid cases with tags below 128 bits must both give the first bytes of our tag and be refused on decryption.

[convert.py](convert.py) writes the files. It checks the sources of the last two rows against [sources.sha256](sources.sha256); note 000003 checks its sources itself. The complete sets, with `LINES` denoting the complete files of note 000003:

    pip download --no-deps cryptography_vectors==50.0.2 && unzip -q cryptography_vectors-50.0.2-*.whl
    curl -L https://static.crates.io/crates/wycheproof/wycheproof-0.7.0.crate | tar xz
    mkdir sources && ln -s ../cryptography_vectors sources/cavp && ln -s ../wycheproof-0.7.0/src/data sources/wycheproof
    path/to/vectors/convert.py sources LINES complete && path/to/scripts/vectors.sh complete

[results/vectors.md](../results/vectors.md) has the output of the last command.

`lean_faest.txt` is of another kind. It holds the 128-bit signatures of [kats_rejected.json and kats_wrap.json](../../../lean/TESTS.md), as lines `faest SET OK key message signature`, and is written by [make_vectors.py](../../../faest-v3-security/python/make_vectors.py).
