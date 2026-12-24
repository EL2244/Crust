# FAEST′ at the byte level

There are three differences between FAEST′ and FAEST v3.0. The IV and the first challenge are bound to the key, where v3.0 binds them to the message. The message digest is hashed into the third challenge and is also added to part of the signature. As a result, almost all of signing can happen while the message is still unknown. Keys, parameter sets and signature sizes match v3.0. Signatures from single and threshold signers are checked by the same verifier. In the code the scheme is named "prime".

Every difference from the v3.0 specification is listed below for the four λ = 128 parameter sets.

## Conventions

All lengths are in bytes; `||` denotes concatenation and `^` denotes XOR. `H(d, m, n)` is the first `n` bytes of SHAKE128(`m || d`), where `d` is a domain byte. Version 3.0 uses the domain bytes 0, 1, 3, 4, 5 and 8 to 11, and FAEST′ adds 7 (`iv_pre`) and 12 (`lbl`, below). Names not defined here (`com`, `c`, `c_mult`, `u_hi`) follow the specification's signing algorithm.

The identifier `vid` is two bytes long. Its first byte is 1, and its second is the row of the parameter set in Table 3.2 of the specification: 1 for 128s, 2 for 128f, 7 for EM-128s and 8 for EM-128f. A key must be used with a single `vid` only, and must not also be used with v3.0.

    pk  = x || y
    mu  = H(8, pk || msg, 32)          as in v3.0
    lbl = H(12, vid || pk, 32)

Both `x` and `y` have 16 bytes, and a verifier rejects a public key or a signature of the wrong length, so that every concatenation parses in one way. A signer computes `lbl` from its own public key and never takes it from a caller.

The QuickSilver coefficients (ã in the specification) are `a_0` to `a_6`, each of 16 bytes, and `a` is `a_0 || ... || a_6`. The counter `ctr` is a 4-byte little-endian integer starting at 0. The secret key is `k`, and the signer uses 16 bytes of randomness `rho`.

## Changes to signing and verification

| | v3.0 | FAEST′ |
| --- | --- | --- |
| `iv` | H(4, iv_pre ‖ mu, 16) | H(4, iv_pre ‖ **lbl**, 16) |
| `chall_1` | H(9, mu ‖ com ‖ c ‖ c_mult ‖ iv_pre, 136) | H(9, **lbl** ‖ com ‖ c ‖ c_mult ‖ iv_pre, 136) |
| `chall_3` | H(11, chall_2 ‖ a ‖ ctr, 16) | H(11, chall_2 ‖ a ‖ **mu** ‖ ctr, 16) |
| in the signature | a_1 ‖ a_2 | (a_1 ‖ a_2) **^ mu** |

The verifier removes `mu` from `a_1 || a_2` immediately after parsing the signature, and both OWFVerify and `chall_3` use the unmasked values.

The masking in the last row keeps a signature from being valid for two messages. Without the mask, such a signature would need only a collision in the 16-byte `chall_3`.

A signer that knows the message derives its coins, the root `r` of the tree and the salt `iv_pre`, as follows. The derivation is not visible to the verifier.

    r || s = H(3, vid || k || mu || rho, 48)      r is 16 bytes, s is 32
    iv_pre = H(7, s || mu, 16)

Before returning a signature, the signer recomputes H(7, s ‖ mu, 16) and checks that the signature contains it.

Without a fault, outputs are the same with or without the check; if the check fails, the signer returns no signature. The check catches a fault that reuses old coins or alters the stored `mu` partway through signing. It is not a general countermeasure against faults.

Threshold signers, and any signer that starts before the message is known, sample `r` and `iv_pre` uniformly instead. Such coins serve one message only, since using them for two reveals the key. The root `r` stays secret, and `a` stays secret until the message is fixed. Both kinds of signer derive the extra mask bits `u_hi` from `r` by the v3.0 rule, and take the first counter whose `chall_3` the verifier accepts.

## Interpretation of the v3.0 specification

Where the specification can be read in more than one way, we adopt the reading of the reference code published by the FAEST team (version 3.0.3).

* Bit `i` of a string is bit `i mod 8` of byte `i / 8`, counting from the least significant bit. Integers and field elements are little-endian.
* In `H_3(sk || mu || rho)`, `sk` is `k` and not `x || k`.
* The CRT tables, which are the public linear maps and gates of the specification's Section 6.2, are regenerated from Appendix B by `tools/crt_tables.py`. The text leaves some gates open. Signatures depend on the gates, so for those we follow the reference code. The number of gates is the one in the specification, and every size and cost follows from it.

