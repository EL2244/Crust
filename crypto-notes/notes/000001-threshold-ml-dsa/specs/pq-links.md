# Post-quantum peer links

This file specifies ML-DSA identities and a post-quantum handshake for Commonware's peer links. It defines the identity signature IdSign (with its three labels and its framing), the messages and steps of the handshake, the key derivation Keys and what is required of the caller. It ends by comparing the handshake with the classical one used by Commonware. The [proof](../proofs/pq-links.md) builds on these definitions to state and prove that the handshake is secure.

The handshake implements two traits, `commonware_stream::Handshake` and the `Handshake` trait of the discovery network. Through the latter, that network signs peer records with the identity key. That lets the record layer (CUPS, version 1, with ChaCha20-Poly1305) and the discovery and lookup networks run on top of the handshake without modification. The implementation lives in [commonware/handshake](../commonware/handshake) and [commonware/links](../commonware/links).

Post-quantum links for Commonware have been explored before. One pull request parameterises SAKE by a KEM and instantiates it with ML-KEM-768 ([O'Grady, 2026](https://github.com/commonwarexyz/monorepo/pull/5183)). An issue suggests combining X25519 with ML-KEM-768 ([Commonware, 2026](https://github.com/commonwarexyz/monorepo/issues/5905)). [Blockula](https://github.com/jackdishman/blockula) uses ML-DSA-65 to authenticate peers over a hybrid exchange of X25519 and ML-KEM-768. This handshake uses ML-KEM-1024 with ECDH on P-521. [NSA's advisory of December 2026](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF), on the move to post-quantum cryptography, names curves other than P-384 and P-521, for ECDH and ECDSA, among the algorithms not approved in CNSA 2.0 or 1.0.

## Building blocks

| Name | Definition |
|-|-|
| KeyGen, Sign, Verify | ML-DSA ([FIPS 204](https://doi.org/10.6028/NIST.FIPS.204)), deterministic variant, empty context string |
| Composite.Gen, Composite.Enc, Composite.Dec | [the composite KEM](#the-composite-kem), which joins ML-KEM-1024 and ECDH on P-521. Encapsulation keys and ciphertexts have 1,701 bytes, and secrets 32 |
| cSHAKE(label, x, n) | n bytes of cSHAKE256 ([SP 800-185](https://doi.org/10.6028/NIST.SP.800-185)) on x, with an empty function name and label as the customization string |
| KMAC(k, label, x, n) | n bytes of KMACXOF256 on x under the key k, with label as the customization string |
| frame(ns, m) | Commonware's `union_unique`: the length of ns as a varint, then ns, then m |

A *namespace* ns is a byte string that names the deployment. The p2p networks pass their configured namespace with a suffix.

## The composite KEM

Encapsulation keys, ciphertexts and the combiner follow id-MLKEM1024-ECDH-P521-SHA3-256 of [the IETF draft on composite ML-KEM](https://datatracker.ietf.org/doc/draft-ietf-lamps-pq-composite-kem/), as Bouncy Castle 1.85.2 implements it. How keys and ciphertexts come from a seed and from coins is defined here. ML-KEM-1024 is that of [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203). P-521 is the curve of [SP 800-186](https://doi.org/10.6028/NIST.SP.800-186) over the field of p = 2^521 − 1 elements, and its points form a group of prime order ℓ with base point G. A point travels as the byte 04 and its coordinates x and y, each in 66 bytes. Coordinates and draws are written high end first.

```text
Scalar(u)   = (v mod (ℓ − 1)) + 1, where v is the number in the last 521 bits of the 66 bytes u
Valid(P)    = the 133 bytes P are 04 ‖ x ‖ y with x < p and y < p, and (x, y) lies on the curve
DH(u, P)    = the x-coordinate of Scalar(u)·P, in 66 bytes
Combine(ss_M, ss_T, ct_T, ek_T) = SHA3-256(ss_M ‖ ss_T ‖ ct_T ‖ ek_T ‖ "MLKEM1024-P521")

Composite.Gen(seed):
 1. dk ← SHAKE256(seed), 162 bytes, read as d ‖ z ‖ u ‖ r of 32, 32, 66 and 32 bytes
 2. (ek_M, dk_M) ← ML-KEM.KeyGen_internal(d, z); ek_T ← Scalar(u)·G
 3. return dk and ek = ek_M ‖ ek_T

Composite.Enc(ek = ek_M ‖ ek_T, coins = m ‖ w ‖ r of 32, 66 and 32 bytes):
 1. refuse unless Valid(ek_T), ek_M passes the check of FIPS 203, 7.2, and ek_M is not blank
 2. (ss_M, ct_M) ← ML-KEM.Encaps_internal(ek_M, m); ct_T ← Scalar(w)·G
 3. return ct = ct_M ‖ ct_T and ss = Combine(ss_M, DH(w, ek_T), ct_T, ek_T)

Composite.Dec(dk, ct = ct_M ‖ ct_T), with dk_M, u, r and ek_T as in Gen:
 1. refuse unless Valid(ct_T)
 2. return Combine(ML-KEM.Decaps(dk_M, ct_M), DH(u, ct_T), ct_T, ek_T)
```

Scalar is the conversion of [FIPS 186-5](https://doi.org/10.6028/NIST.FIPS.186-5), A.2.1, on 521 bits, and not the key generation of SP 800-56A, 5.6.1.2. It gives a value from 1 to ℓ − 1 on every input, so no draw is refused. Scalar, DH and the multiples of G must be computed in constant time. Valid is the partial validation of [SP 800-56A](https://doi.org/10.6028/NIST.SP.800-56Ar3), 5.6.2.3.4, and DH is its primitive of 5.7.1.2. The point at infinity has no encoding that passes. [Blank](definitions.md#blank-keys) keys are those of the definitions. Each received point is tested before DH reads it, and the test reads public bytes alone. DH has a value on each point that passes. If the library that computes it reports a failure all the same, Enc or Dec refuses, and so does the step that called it, which makes this verdict public. Such a failure, from a fault or an error in the library, may depend on the draw and lies outside the proofs. No result depends on r: the code gives these bytes to the one call of DH in Enc or Dec, as the seed of the [random scale](../../000002-fast-p521-p384/writeup/04-variable-base.md#random-scale) at which its library holds the peer's point. A seed must serve one call, so a dk serves one call of Dec and coins one call of Enc.

## Identities

An identity is one ML-DSA key pair (pk, sk), stored as its 32-byte seed. One deployment fixes the parameter set and one of two forms of *name*.

| Form | Name | Signature on m under ns | Bytes of name, signature (ML-DSA-65; -87) |
|-|-|-|-|
| whole key | pk | sig = Sign(sk, frame(ns, m)) | 1,952, 3,309; 2,592, 4,627 |
| digest | cSHAKE("pq-links/name", pk, 48) | pk ‖ sig | 48, 5,261; 48, 7,219 |

In the digest form a verifier first checks that the carried key hashes to the name, and then verifies sig under it. In both forms it refuses a [blank](definitions.md#blank-keys) key ([test](../commonware/handshake/tests/blank.rs)). A signer makes each signature twice, compares the two and verifies them before release, and stops if a check fails.

Where names appear without signatures, as in peer sets, committees, logs and metrics, the digest form is much smaller. A signed peer record is about the same size in both forms, because it holds one key and one signature. Under ML-DSA-65, each further signature under a key the verifier already holds is 1,952 bytes shorter in the whole-key form.

Below, IdSign(ns, m) and IdVerify(name, ns, m, s) are the calls of the chosen form.

## Messages

Each message is one frame: its length as a canonical varint, then its bytes. A receiver refuses a frame of any other length than the table gives, and a longer one before it reads the body. Let a be the length of a name and b the length of a signature.

| Message | Direction | Fields | Bytes | ML-DSA-65, digest; whole key |
|-|-|-|-|-|
| Hello | dialer to listener | D | a | 48; 1,952 |
| Syn | dialer to listener | ek | 1,701 | 1,701 |
| SynAck | listener to dialer | ct ‖ s_L ‖ c_L | 1,733 + b | 6,994; 5,042 |
| Ack | dialer to listener | s_D ‖ c_D | b + 32 | 5,293; 3,341 |

The dialer sends Hello and Syn together, so establishing a link takes the same number of flights as the classical handshake. There is no negotiation.

## Steps

D and L are the names of dialer and listener. Each party holds hedge = cSHAKE("pq-links/hedge", IdSign("pq-links/hedge", empty), 32), formed once and never shown. For each run it takes 32 fresh bytes e from its random source, and the time t in nanoseconds as 8 bytes, high end first.

```text
Body(L, D, ek, ct) = L ‖ D ‖ ek ‖ ct
Keys(ss, ns, body) = KMAC(ss, "pq-links/keys", body ‖ ns, 96), read as c_L ‖ c_D ‖ key

DialStart(ns, L):
 1. seed ← KMAC(e, "pq-links/dialer-seed", hedge ‖ t ‖ L ‖ ns, 32)
 2. (dk, ek) ← Composite.Gen(seed)
 3. send Hello(D) and Syn(ek); keep ek, and dk in its expanded form of 162 bytes

ListenStart(ns, Hello(D), Syn(ek)):
 1. refuse unless D decodes as a name, the application admits it, the first 1,568 bytes of ek pass the check of FIPS 203, 7.2, and are not blank, and the last 133 bytes are Valid
 2. coins ← KMAC(e, "pq-links/listener-coins", hedge ‖ t ‖ D ‖ ek ‖ ns, 130)
 3. (ct, ss) ← Composite.Enc(ek, coins), or refuse if it refuses
 4. body ← Body(L, D, ek, ct); (c_L, c_D, key) ← Keys(ss, ns, body)
 5. s_L ← IdSign(ns ‖ "pq-links/listener", body)
 6. send SynAck(ct, s_L, c_L); keep body, c_D, key

DialEnd(SynAck(ct, s_L, c)):
 1. body ← Body(L, D, ek, ct)
 2. refuse unless IdVerify(L, ns ‖ "pq-links/listener", body, s_L)
 3. ss ← Composite.Dec(dk, ct), or refuse if it refuses; (c_L, c_D, key) ← Keys(ss, ns, body)
 4. refuse unless c = c_L, compared in constant time
 5. s_D ← IdSign(ns ‖ "pq-links/dialer", body)
 6. send Ack(s_D, c_D); accept with peer L and key

ListenEnd(Ack(s_D, c)):
 1. refuse unless IdVerify(D, ns ‖ "pq-links/dialer", body, s_D)
 2. refuse unless c = c_D, compared in constant time
 3. accept with peer D and key
```

On acceptance both sides hand the record layer `Transcript::resume(key)`, version 1, which is BLAKE3 keyed by key. On refusal the connection closes.

## Duties of the caller

1. Give each deployment its own namespace.
2. Sign with an identity key only through IdSign, and, outside this handshake, sign nothing under a namespace that ends in "pq-links/listener", "pq-links/dialer" or "pq-links/hedge". A protocol that signs with the key under a context of its own lies outside the proof. The hedge is a signature, so no other party may see the signer's outputs, as the keeper of a remote signer does. Erase each copy of the signature behind the hedge, since a later reader of one has the hedge. The code's signing calls do so for their own copies in both forms, as a best effort and unless a panic breaks them off, and `Hybrid::new` in commonware/links also overwrites the stack that the hash used. A caller that forms the hedge itself must do the same, and another signer can leave copies.
3. Run each step once for a connection, draw e as 32 fresh bytes for each run, and set a deadline on the whole handshake. Two theorems say what survives a source that [repeats in secret](../proofs/pq-links-records.md#2-a-source-that-repeats-in-secret) or [is known](../proofs/pq-links-records.md#3-a-source-that-is-known). If e, the time and the peer's bytes all repeat, a recorded run replays under its old keys.
4. Treat the name in Hello as a claim until ListenEnd accepts, and refuse the node's own name there, since a handshake of a party with itself completes.
5. Erase e, seed, coins and ss at the end of their step, dk at the end of the run, key, and c_D unless it already stands in an Ack, when a run ends with no acceptance, and key when the record layer has its ciphers.
6. Limit the rate of inbound handshakes, since ListenStart encapsulates, with two multiplications on P-521, and signs before the dialer is authenticated.
7. Accept the classical handshake for none of these names, or an attacker picks the weaker one.
8. Use the session key for the record layer alone, keep one sender and one receiver for it, call each one at a time, and drop the connection after a call that failed or was cancelled. The [proof for the record layer](../proofs/pq-links-records.md#1-records) takes this as a premise. With tags of 16 bytes, it bounds a forged record of 64 kB at about $`2^{-91}`$ for each link and direction ([what this is enough for](../security/machinery.md#9-hashes-and-links)).
9. With the code, keep [the duties that come with its library for P-521](../commonware/handshake/README.md#duties-that-come-with-fastp): the settings of the build, the measures for some processors, the care of signal stacks and the single use of seeds.

## Differences from the classical handshake

| | Classical (SAKE, version 1) | This handshake |
|-|-|-|
| Exchange | X25519 | ML-KEM-1024 with ECDH on P-521 |
| Signed string | a 32-byte BLAKE3 summary | the body itself |
| Freshness | timestamps and the last confirmation | a fresh value of the verifier under each signature |
| Clock | within a window of the peer's | only an input to the draws |
| A stranger who claims an admitted name costs the listener | one verification | one encapsulation, two signings and two verifications |

## Test vectors

[handshake.txt](../commonware/handshake/vectors/handshake.txt) holds one run for each form of name, and [composite.txt](../commonware/handshake/vectors/composite.txt) vectors of the composite KEM. The latter are not the draft's own, and their coins leave out r. [Bouncy.java](../commonware/handshake/vectors/Bouncy.java) checks them against Bouncy Castle 1.85.2, those at the edges of the draw in one direction only.
