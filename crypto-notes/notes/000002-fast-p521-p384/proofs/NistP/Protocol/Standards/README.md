# The specification and the standards

This directory belongs to the Lean proofs of [this note](../../../../README.md) on fast P-384 and P-521. It ties the executable specification (our computable definitions of the schemes on byte strings, including those in `../ApiExec.lean`) to the standards, which [note 000014](../../../../../000014-standards/README.md) defines in Lean clause by clause. The `Thm` files prove, and Lean's kernel checks, that for P-384 and P-521 the executable specification computes the definitions that the [table below](#clauses-and-theorems) lists.

The functions of the executable specification that work on points and signatures return one of three statuses (ok, infinity, invalid), most of them with bytes. [`Link.lean`](Link.lean) has the terms of the comparison: how bytes, numbers and points pass into and out of such a function, which parameters and hash functions are meant, how our group of points is read as a curve of the standards, how a digest and a single nonce stand in the signing loop of SEC 1, and what the first number in the loop of RFC 6979 is. What stays trusted is that each definition of note 000014 means what its clause means ([the evidence](../../../../../000014-standards/SOUNDNESS.md)), `Link.lean`, and the statuses in the statements. [`faults.py`](faults.py) plants faults in the specification, in `Link.lean` and in definitions of note 000014, and each has to break a theorem here or one that these files import.

## Links to our implementations

* This directory connects the executable specification in `../ApiExec.lean` to the documents that define the curves and schemes. It also connects the executable SHAKE256 in `../Keccak.lean` to FIPS 202. The specification of the [example Schnorr scheme](../../../../examples/schnorr/SPEC.md) is built on this SHAKE256.
* [`Small/Pinned.lean`](../../Small/Pinned.lean) relates the specification of public keys, signing, verification and ECDH in the theorems on our [C and Rust implementations](../../../../code/small/README.md) to the executable one. It does so for points and signatures whose size matches the curve, with keys outside [1, n − 1] refused. For keys and nonces in range, [`Small/Standards.lean`](../../Small/Standards.lean) continues the connection to the standards. [`Pinned.lean`](../../Small/Extra/Pinned.lean) and [`Standards.lean`](../../Small/Extra/Standards.lean) in `Small/Extra` do the same for the specifications of the [further calls](../../../../code/small/C.md#further-calls) in C, up to SEC 1. They relate `fastp_multiples` to the executable specification only, for 2, 3 and 6 multiples. For batches, they cover what it means for a single claim to hold.
* The statements concerning this note's [Go implementation](../../../../go/README.md) take SHA-384, SHA-512, HMAC and the nonces from `../Sha2.lean`, `../Rfc6979.lean` and `../SignExec.lean`, and DER from `../Der.lean`. This directory connects them to the corresponding standards, and [`GoSmall/Trace/Standards.lean`](../../GoSmall/Trace/Standards.lean) connects the other terms of these statements.

## Clauses and theorems

The definitions are in the [files named after the documents](../../../../../000014-standards/lean/Standards/), whose heads give the editions; the folder of the same name has the clause table with each reading.

| clause | definition (`Standards.`) | theorem (`Tie.`) |
|---|---|---|
| SP 800-186, 3.2.1.4, 3.2.1.5: parameters | `Sp800186.P384`, `.P521` | `Nist.numbers`; the printed decimal values in `decimal` |
| SEC 1, 2.2.1, 3.2.1: addition, multiples, public keys | `Curve.add`, `.mul`, `Sec1.generateKeyPair` | `Nist.group`, `.arithmetic`, `.keyPair` |
| SEC 1, 2.3.2, 2.3.7, 2.3.8; FIPS 186-5, B.2.1 to B.2.3: strings and integers | `Sec1.octetsToBits`, `.integerToOctets`, `.octetsToInteger`, `Fips186.bitStringToInteger`, `.integerToBitString`, `.integerToOctetString` | `int_eq`, `octets_eq` |
| SEC 1, 2.3.5, 4.1.3; FIPS 186-5, B.2.4; RFC 6979, 2.3: lengths | `Sec1.mlen`, `.clog2`, `Fips186.len`, `.octetLength`, `Rfc6979.qlen`, `.rolen` | `Nist.lengths` |
| SEC 1, 2.3.3 to 2.3.6, 2.3.9: points as octets | `Sec1.pointToOctets`, `.octetsToPoint` | `Nist.encode`, `.decode`, `.round_trip`, `.decompress` |
| SP 800-186, D.2.1, E.3: compression | `Sp800186.compressPrime`, `.decompressPrime` | `Nist.liftX` |
| SEC 1, 3.2.2.1, 3.2.3.1; SP 800-56A, 5.6.2.3.3, 5.6.2.3.4; SP 800-186, D.1.1: key validation | `Sec1.validatePublicKey` and five more | `Nist.pointCheck`, `.takes_valid` |
| SEC 1, 3.3.1; SP 800-56A, 5.7.1.2: ECDH | `Sec1.DH`, `Sp80056a.ECC.CDH` | `Nist.ecdh`, `.ecdh_any` |
| SEC 1, 4.1.3, step 5: truncation of the digest | `Sec1.deriveInteger` | `Nist.digestToE` |
| SEC 1, 4.1.3, 4.1.4: ECDSA | `Sec1.sign`, `.verify` | `Nist.sign_turn`, `.sign_sec1`, `.verify_sec1` |
| X.690, 8.1, 8.3, 8.9, 10.1; SEC 1, C.5: signatures in DER | `X690`, `Sec1.ASN1.ECDSA_Sig_Value` | `element_eq`, `der_signature_eq`, `der_raw_eq` |
| RFC 6979, 2.3, 3.2, 3.6: nonces, with additional data read as entering both steps d and f | `Rfc6979.seed`, `.fill`, `.kAdditional` | `Nist.candidate_rfc`, `.finds_rfc`, `first_rfc` |
| FIPS 180-4: SHA-384, SHA-512 | `Fips180.SHA384`, `.SHA512` | `sha384_eq`, `sha512_eq`, `K_eq`, `iv_eq`, `pad_eq` |
| FIPS 198-1, RFC 2104: HMAC | `Fips198.HMAC`, `Rfc2104.HMAC` | `hmacSha_eq`, `Sha.hmac` |
| FIPS 202: SHAKE256 | `Fips202.SHAKE256`, `.KECCAK_p` | `shake256_eq`, `keccakP_eq`, `shake256_prefix` |

Note 000014 proves what concerns the documents alone: that the parameters [pass the validation](../../../../../000014-standards/theorems/Theorems/Sec1/Parameters.lean) of SEC 1, have [a base point of order n](../../../../../000014-standards/theorems/Theorems/Sp800186/Curves.lean) and meet [the other criteria](../../../../../000014-standards/theorems/Theorems/Sp800186/Generation.lean) of SP 800-186, C.1, that addition and multiplication follow SEC 1, 2.2.1 ([the rules](../../../../../000014-standards/theorems/Theorems/Sec1/Conversions.lean)), that ECDSA in FIPS 186-5 [agrees with SEC 1](../../../../../000014-standards/theorems/Theorems/Fips186/Ecdsa.lean), and that FIPS 202, B.1, [reads the lowest bit of a byte first](../../../../../000014-standards/theorems/Theorems/Fips202/Appendix.lean). The checks of that note cover these theorems.

Some definitions take fewer inputs than our functions, and the theorems that name them hold for these. Private keys and nonces lie in [1, n − 1], and multiples by other numbers are stated with `Curve.mul`. SHA-384 and SHA-512 take fewer than 2¹²⁸ bits, and this limit bounds the keys and messages of HMAC and the additional data of RFC 6979. Square roots are those of SP 800-186, E.3, and `Nist.round_trip` describes the decoded points without them. DER is compared for numbers of at most 800 bits.

SEC 1 signs a message under a hash function, and our functions take a digest of any length: the theorems hold for every hash function and message whose value gives the same integer e as the digest (the premise `Digest`), and every string is such a digest for some function and message (`digests`). The theorems on hash functions are about byte-aligned input and output and say nothing of security.

## Differences between the documents

FIPS 202 numbers the bits of a byte starting from the least significant one, and the other documents start from the most significant. ECDSA receives a digest from that family as its sequence of bytes, as in the published vectors, rather than as a FIPS 202 bit string.

SP 800-186 rejects as invalid a compressed point with y = 0 and an odd tag. SEC 1 has no matching step. No point on either curve has y = 0.

## Differences between the specification and the standards

The executable specification encodes points as x and y without a leading octet 04. The point at infinity has no encoding, and a signature packs r and s into 2L bytes, with L the length in bytes of an integer modulo n. `decompress` handles only the compressed form. For the point at infinity, ECDH in the standards gives an error, while `ecdh` returns the status infinity with an output of zeros.

Some functions take inputs that lie outside the standards. `mulBase`, `mul`, `mul2` (aG + bP) and `ecdh` interpret any string as a scalar modulo n, and the ECDSA functions take any string as the truncated digest e. `ecdsaSign` refuses keys and nonces outside [1, n − 1] (`Nist.sign_refuses`). `scalarInv` maps 0 to 0 and reduces larger numbers, whereas FIPS 186-5, B.1, returns an error. The statements for these cases and for `scalarAdd`, `scalarMul` and `scalarReduceWide` are in [`../Api.lean`](../Api.lean).

The C and Rust implementations use the same encodings, and none of their calls compresses. They refuse a private key outside [1, n − 1] in every call, not only in signing, and they report both infinity and invalid as a failure.

The standards recommend validation, or make it the caller's duty. The specification and the calls of the C and Rust implementations validate every point that they receive as bytes. Because the cofactor is one, partial and full validation coincide. Tables made from a point, such as the [per-key tables](../../../../writeup/08-verification.md#per-key-tables) that a verifier computes once for a key, are not validated again. No call checks that [stored multiples](../../../../writeup/08-verification.md#a-precomputed-multiple-of-the-key) are multiples of their key.
