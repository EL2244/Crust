# Test vectors

The tests of the [C library and its Rust wrapper](../code/README.md#tests) and the [Lean contracts](../lean/Spec) both read the files in this folder. There is one case per line. Byte strings are written in hexadecimal, and an empty field is written as `-`.

    kem-keygen SET seed ek dk             seed = d ‖ z
    kem-encaps SET OK ek m c K
    kem-decaps SET OK dk c K
    kem-decaps-seed SET OK seed ek c K
    kem-check-ek SET OK ek
    kem-check-dk SET OK dk
    dsa-keygen SET seed pk sk
    dsa-sign SET OK sk|seed key pk FORM message context rnd signature
    dsa-verify SET OK pk FORM message context signature
    sha3|shake BITS message output

For ML-KEM, SET is 512, 768, or 1024; for ML-DSA it is 44, 65, or 87; BITS is the number in the name of the hash function. OK is 1 when the call must succeed and 0 when it must reject its input; an input of the wrong length is considered rejected. In `dsa-sign`, the keyword `sk` or `seed` indicates whether the field that follows holds an encoded private key or a key-generation seed. FORM is `pure` for ML-DSA.Sign with a context; `inner` when the message is the input M′ of Sign_internal (HashML-DSA cases are given this way); and `mu` when the message is μ.

## Published vectors

| files | source | cases here | complete |
|---|---|--:|--:|
| acvp_kem.txt, acvp_dsa.txt | NIST's [ACVP-Server](https://github.com/usnistgov/ACVP-Server), gen-val/json-files, commit 975de31eb83d | 21, 51 | 240, 615 |
| cavp_sha3.txt | NIST's byte-oriented [CAVP vectors](https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing) for SHA-3 and SHAKE, without the Monte Carlo tests | 164 | 4,042 |
| wycheproof_kem.txt, wycheproof_dsa.txt | C2SP's [Wycheproof](https://github.com/C2SP/wycheproof), testvectors_v1, commit 3fa63dd0344a, under [its licence](LICENSE.wycheproof) | 108, 282 | 1,725, 1,138 |

[convert.py](convert.py) generates these files from a folder SOURCES containing the files listed, together with their digests, in [sources.sha256](sources.sha256); the script's header lists their addresses. `./convert.py SOURCES . 1` writes the selection kept here. It contains the first case of each kind: of each test group and outcome in ACVP; of each file, result, and set of flags in Wycheproof, and, for the most part, of each comment as well; and, in CAVP, a short message for every eight bytes of length and for the two lengths immediately below a block. `./convert.py SOURCES OUT` produces the complete sets. Once rare_dsa.txt and edge_*.txt are copied to OUT, `make check VECTORS=OUT` in code/ runs all of them. The C library, the crate and the Lean contracts pass all 7,816 cases ([data](../results), from [record.sh](../code/tests/record.sh)).

## Constructed vectors

Two scripts generate cases that the published sets do not reach, and compute the expected results using straightforward Python implementations of the standards.

[rare.py](rare.py) takes a few minutes to print rare_dsa.txt to standard output. The file contains three ML-DSA-65 seeds for which an entry of s₁ or s₂ requires a third SHAKE256 block, along with six messages for which a signing attempt produces ω or ω + 1 hints.

[edges.py](edges.py) OUT writes edge_kem.txt, edge_dsa.txt, and edge_sha3.txt (21, 24, and 2 cases respectively). Between them they exercise decryption at the four values at which a message bit changes, unreduced coefficients in a decapsulation key, keys one step inside or outside a check, signatures under t₁ = 0 with chosen hints, and SHAKE outputs longer than three blocks.
