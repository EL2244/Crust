# Glossary

These tables explain the terms that appear in the documents and code of the implementation. For how FAEST signs and how Potluck uses it, see the [README of the note](../../../README.md). The paper of [note 000010](../../../../000010-single-framework/README.md#related-work) sets its terms beside those of notes 000001, 000006 and 000008, in its section on prior work.

## Parties

| Term | Meaning |
| --- | --- |
| Key holder | One of the `n` parties that hold a key share |
| Helper | A party that takes part in the MPC without holding a share. If corrupt, it counts towards the `t - 1` corruptions. |
| Committee | The parties that run one MPC |
| Signer set | The key holders that can sign with a given presignature, by default all key holders of the committee that made it |
| Pool | The unused presignatures that a signer set shares |
| Quorum | The members of a signer set, at least `t` of them, that sign one message |
| Coordinator | As in FROST, the party that collects the signers' responses and assembles the signature |
| Session, batch | A run of a protocol; the presignatures made in one session |

## FAEST

| Term | Meaning |
| --- | --- |
| OWF | The AES-based one-way function that computes `y` in the public key `(x, y)`. A signature is a zero-knowledge proof of knowledge of the key `k`. |
| Parameter sets | The `f` sets are faster, and the `s` sets have shorter signatures. The `EM` sets use AES in the Even-Mansour form, `y = AES_x(k) + k`, and the other sets use `y = AES_k(x)`. |
| Tree | A binary tree of seeds expanded from one secret root. A signature reveals all but a few leaves. The tree is the counterpart of a Schnorr nonce, and the key leaks if it is opened for two challenges. |
| VOLE | Vector oblivious linear evaluation: the relation `q = v + u Delta`, in which the prover knows `u` and `v`, and the verifier knows `q` and `Delta` |
| VOLECommit | The step that derives `u` and `v` from the tree. It accounts for most of the work in the MPC. |
| Witness | The key, together with some intermediate values of the OWF |
| QuickSilver | The proof that the witness satisfies the constraints of the OWF. It consists of seven field elements, the QuickSilver coefficients `a`. The signature carries six, and the verifier recomputes `a_0`. |
| `mu` | The digest of the public key and the message |
| Counter | A number that the signer increments (grinding) until the third challenge has the required form. Such a counter is *admissible*. |
| Presignature | The values that FAEST′ signing computes before the message is known: public values, and the tree and `a`, which stay secret. It is used for one message. |
| Single use | The condition that all complete requests for one presignature are for the same message. A request is complete once every honest member of its quorum has answered round 1, even if the attempt then appears to fail. `tfaest` offers three [rules against reuse](protocols/threshold.md#single-use). |
| Secret | The data that a signer stores for one presignature: its seed, the second challenge, the signer set, threshold and node code, and a checksum, 111 bytes in total |
| Record | The message digest that a signer writes next to the secret when it consents |
| Ticket | In Potluck, `a` together with a one-time MAC that lets a signer check it |

## MPC

The security notions are the standard ones. Semi-honest security is guaranteed only when all parties follow the protocol. Active (malicious) security covers arbitrary behaviour by the corrupt parties. Under security with abort, the corrupt parties can halt a session, possibly once they have seen its output, yet they cannot cause an incorrect output. An honest majority means that fewer than half of the committee is corrupt.

| Term | Meaning |
| --- | --- |
| Arithmetic black box (ABB, `Abb`) | The MPC as an ideal functionality. It stores secret values, adds and multiplies them, and reveals (*opens*) a value on request; corrupt parties can learn it once one honest party has requested it. |
| Backend | A protocol that implements the ABB |
| Product, gate | A multiplication of secrets, or a small non-linear function such as the AES S-box. These operations require communication, whereas XOR and other linear maps are computed locally on shares. |
| Row, lane | Secrets are bit matrices. A row is one wire of a circuit, and a lane (column) is one copy of the circuit. |
| Plane | One of the bit matrices that form a party's share of a secret matrix |
| Round | In the MPC, a step of messages sent in one direction, that is, half a round trip. Each of the two signing rounds is one such step if the signers communicate directly, and a round trip if they use a separate coordinator. |
| Round price | The setting for how many additional bytes to send in order to save one round |
| Statistical error | The probability that a deviation passes a check by chance. It does not grow with computing power, but every session is a new attempt. |

## Names in the code and in the paper

| Code | Paper |
| --- | --- |
| `prime`, `v3` | FAEST′, FAEST |
| `sign-v3` | direct signing |
| `Abb` | the functionality F_abb |
| `rep3`, `shamir` | the protocols for three parties and for larger committees |
| `pool` | the signer set S |
| `stock` | the pool |
| `Record` in `tf-threshold` | the secret, not the record |
| `Store::bind` | writing the record |
| `external`, `allot`, `overlap` | rules (a) an agreed message, (b) fixed quorums, (c) large quorums |
| round price `0`, `low`, `high` | least traffic, default, fewer rounds |
| `--nodes sketch`, `NodeCode::Sketch` | the compact form |
| `tag` | theta |
| `chall1` to `chall3` | ch₁ to ch₃ |

