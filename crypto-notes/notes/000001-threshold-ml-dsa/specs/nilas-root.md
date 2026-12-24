# Short-lived keys under a root: specification

This specification defines the certification of short-lived keys by a long-term ML-DSA key. Its scope is the approver placed in front of each party of the root, the string that the root signs for each kind of key in the plain and X.509 formats, and the duties of an implementation. The proof in [proofs/nilas-root.md](../proofs/nilas-root.md) and its Tables A to C depend on this document, and the specifications of [Flurry](flurry.md) and [range keys](range-keys.md) also depend on it. The implementation can be found in [code/nilas-root](../code/nilas-root).

**See also:** [page](../ideas/test-skipped/nilas-root.md), [proof](../proofs/nilas-root.md), [Lean statement](../lean/NilasRoot/Statement.lean), [crate](../code/nilas-root).

By *root* we mean any signer holding a long-term ML-DSA key `rpk`. This can be a single signer or a threshold scheme whose output is accepted by the FIPS 204 verifier. If a scheme can sign only under the empty context ([Glaze](glaze.md) is one example), it is limited to the X.509 format, and in that case the root has no free uses. The root signs a single string per short-lived key.

A verifier stores one public key. It checks two signatures, both acceptable to an unmodified FIPS 204 verifier, namely the root's signature on the short-lived key and that key's signature on the message.

Neither the root's protocol nor [Nilas](nilas.md) is modified. The only addition is one step, and it runs before an honest party of the root approves such a string. In that step the party's *approver* checks the vouches on the key, meaning the member signatures that Nilas's certificate carries, and constructs the string itself.

Terms and encodings are those of Nilas's specification. Certification of [Flurry](flurry.md) keys works the same way. It uses Flurry's `lid`, which also binds the digest of the KEM keys, and runs all of Flurry's CheckCertificate.

## 1. The approver

Each party of the root has an approver in front of it. In this file the *calling program* is what runs a party and calls its approver, together with its stores. All processes that serve one party count as one calling program.

An approver holds a clock and entries, and it holds no secret. An entry has seven parts:

- a member list;
- the one kind of key that the list may certify;
- for Flurry, the digest of the KEM keys;
- for range keys, the deployment's `rho`;
- the format;
- the key `rpk`, with one record of it (section 4);
- a policy.

No request chooses the kind, format, key, digest or `rho`. The calling program may keep an entry's format, `rpk` and record, as a caller of the crate does, under the same rule.

```text
Approve(list, cert, now):                        run by each party that is asked to sign
 1. abort unless the approver holds list;  lid = the scheme's name of the held list
 2. (pk, terms) = CheckCertificate(list, cert)   # all T vouches
 3. abort unless the policy of list allows terms at the time now
 4. str = String(lid, pk, terms)                 # section 2 or 3
 5. approve (rctx, str) to the party, for the entry's record of the key rpk
```

A policy has three values: `longest`, `skew` and `suffix`. Terms pass when all three tests below hold.

- `not_after - not_before <= longest`.
- `not_before` lies within `skew` of `now`, in either direction.
- The free bytes equal `suffix`, or `suffix` starts with a dot and the free bytes are a DNS name as in section 3 that ends with `suffix`.

An empty `suffix` therefore passes only empty free bytes, and a list with no name certifies no name. The clock and the list's dates use one unit, which for X.509 is the second. An approver holds one entry for a member list. A [blank](definitions.md#blank-keys) key must not serve as `rpk`. CheckCredential tests this. A stock X.509 validator does not, so whoever sets up its trust anchor makes the test. Once the string is approved, the root signs `str` under the context `rctx` by its own protocol, and anyone may publish the result.

**Gated keys.** A [gated Flurry key](flurry.md) has 1 as its first free byte. A policy for a Flurry list also names the form, gated or plain. It refuses keys of the other form, and it refuses gated keys with a second free byte below 32. For a gated key the suffix test skips the first byte only. For a plain key it reads all the free bytes.

The plain format keeps this byte. The X.509 format removes it from the terms, which then have one free byte fewer, before it forms the name and the serial number. Under X.509, approvers therefore test the byte and validators cannot.

**Reserved contexts.** Whichever format is in use, the empty context and every context that starts with `nilas-root/` are reserved. A party of the root must approve a message under one of them only through step 5. This holds for a direct approval, and also for a signed approval that other parties act on, as in [Gyre](gyre.md).

The party must compute the message representative from the context and the message itself. It must not sign a representative that it is handed (external $`\mu`$) or a pre-hashed message, since either one hides what is signed.

A helper holds no approval. It may serve a session that other parties must approve when the root's own scheme allows it, as in [helped Moulin](moulin-helped.md) or [Pingo for helpers and larger groups](glaze-helped.md). The helper takes its role and the message, or $`\mu`$, as that scheme prints them.

A context that the root's own scheme reserves stays with that scheme. All other contexts stay free for other uses of the root. So does the key file that some roots form themselves after a key generation or a resharing, provided its formatted message begins with the byte 255.

## 2. The plain format

`rctx` names the kind of key:

- `nilas-root/certificate` for Nilas;
- `nilas-root/flurry` for Flurry;
- `nilas-root/range-keys` for [range keys](range-keys.md).

Each further kind takes a context of its own under this prefix. The context `nilas-root/freshet` serves [Freshet](freshet.md), whose string is defined in [its proof](../proofs/freshet-root.md) and not by the layout below. The layout below is for ML-DSA-65 keys. Nilas keys in ML-DSA-87 count as a further kind, and no context or layout is defined for them. A further kind for which section 3 names no organizational unit, such as Freshet, takes the plain format only.

X.509 reads the numbers in the terms as seconds since 1970. It therefore serves a range key only if that key's terms are in seconds, and the certificate then bounds time, not height. A verifier takes a credential only under the context of the kind that it expects, and never under a free context.

```text
String(lid, pk, terms) = lid (64) || pk (1,952) || terms
Credential             = String || root signature

CheckCredential(rpk, cred):                      once for each key
 1. parse terms at offset 2,016; abort unless they parse; the rest is the signature
 2. abort if pk = rpk or if rpk is blank
 3. abort unless ML-DSA.Verify(rpk, String, signature, rctx)
 4. return (lid, pk, terms)
```

Messages are then checked by Nilas's `Verify(pk, terms, now, ctx, M, sig)`. For a range key on heights, `now` is the height that the message names, as in [its specification](range-keys.md#5-verification). A verifier that means one group must compare `lid`, or a name in the free bytes, with what it expects. Empty free bytes name no group, so for a list with no name only `lid` serves.

## 3. The X.509 format

`rctx` is empty. `String` is the DER encoding of a TBSCertificate, following RFC 5280 with the identifiers of RFC 9881. The root key therefore signs none of the following: a revocation list, a status response, another certificate, a CMS message or a handshake. So the key of an existing authority cannot serve as the root.

A path validator that follows RFC 5280 serves as the verifier, if it meets three conditions:

- it takes one certificate below the anchor;
- it never takes the anchor itself;
- it demands no revocation list and no status response, since the root signs neither.

Validators that enforce the profile of the Web PKI ask for a name, so a key meant for them needs free bytes.

The certificate fields are built from the following definitions.

- `G(label, x)` is cSHAKE256 with the customization string `"nilas-root/" || label`.
- `d = G(anchor, rpk)`, 56 bytes.
- A name is one attribute, dnQualifier, encoded as a PrintableString of lower-case hexadecimal digits.
- Algorithm identifiers have no parameters.

| Field | Value |
|-|-|
| version | 3 |
| serial number | 20 bytes of `G(serial, plain String)`, with the first byte `x` replaced by `(x & 0x3f) \| 0x40` |
| signature algorithm | that of `rpk` |
| issuer | the name of `d[40..56)` |
| validity | `not_before`, `not_after` as seconds since 1970 (UTCTime through 2049, GeneralizedTime after) |
| subject | the name of `lid`; for the other kinds, an attribute organizationalUnitName (PrintableString `flurry` or `range-keys`) comes first, as a name component of its own |
| subject public key | ML-DSA-65, `pk` |
| extensions, in order | basicConstraints (critical, not a CA), keyUsage (critical, digitalSignature), extKeyUsage (not critical; serverAuth and clientAuth if there are free bytes, else documentSigning, 1.3.6.1.5.5.7.3.36), authorityKeyIdentifier `d[0..20)`, and subjectAltName with the free bytes as one dNSName, if there are any |

`String` aborts if `pk` equals `rpk`, and unless two conditions hold:

- `not_before <= not_after <= 253402300799`, the end of the year 9999;
- the free bytes are empty, or a DNS name in its one spelling.

Such a name has at most 253 bytes. It is made of labels of 1 to 63 bytes drawn from `a-z`, `0-9` and inner hyphens, joined by single dots, and its last label does not start with a digit. Nobody chooses any other field.

Running the root a second time on the same string can give a different signature, and hence a second certificate with the same issuer and serial number, a pair that RFC 5280 treats as naming one certificate.

The trust anchor is `rpk` with the issuer's name. Some validators take an anchor only as a certificate. For them the anchor has these fields:

- serial number `d[20..40)`, with the first byte replaced as above;
- that name as issuer and subject;
- dates 0 and the last second;
- an empty signature;
- extensions basicConstraints (critical, CA, path length 0), keyUsage (critical, keyCertSign) and subjectKeyIdentifier `d[0..20)`, in this order.

The root never signs the anchor.

Nilas leaves the context of a message to the application. So a certified key signs in the pure mode of FIPS 204 under any context, the empty one included, within the duties of section 4.

## 4. What an implementation must ensure

[Tables A to C of the proof](../proofs/nilas-root.md#7-tables-of-inputs) give these duties step by step, for operators, calling programs, verifiers and applications. They are binding in the same way as the rows below, including where they say more than a row. The script [root_gate_inputs.py](../code/calc/variants/root_gate_inputs.py) plays attacks on these duties, each with a rule dropped and with it kept, and [its output](../code/calc/variants/root_gate_inputs.out) lists the plays.

In the table below, a *retirement note* is what a calling program keeps of a list that it has retired. The proof's tables call it a *mark*, and call the calling program a *host*.

| Duty | Else |
|-|-|
| Lists reach approvers, and `rpk` reaches verifiers, by an authentic path | A false list gets any key certified |
| Each honest party runs its own approver, and approves only the string that it formed itself | A coordinator gets a string with its own key in it signed |
| A calling program takes a share under `rpk` only from the party's own run, or from the dealer that its operators named. If it already holds another record under `rpk`, it takes the share only if the operators approved the take as a move, repair or recovery of that key. A take replaces no share. An approval stays with the record for which it was given. An entry names one record from such a take. Only the operators of the calling program add entries or point them at a record. The reserved contexts bind every record under `rpk` | A second dealer's copy of `rpk` gets any key certified |
| A verifier that means one group compares `lid` or a non-empty name | A key of any list under the root passes |
| A validator takes one certificate, which is not the anchor, is no CA and has the key usage digitalSignature, and it verifies the signature under `rpk`. A verifier of either format refuses a certified key that equals `rpk`. CheckCredential tests this, and no approver forms an X.509 string for such a key, since a stock validator need not test it | The anchor passes as a path, and each free signature of the root passes as a message of a certified key |
| From the first use of `rpk`, and for as long as a verifier holds it, nothing else is approved under a reserved context and no external $`\mu`$ or pre-hashed message is signed (section 1 gives the part of a helper). So operators take as `rpk` only a key that has kept these rules since it was made | A coordinator gets a string with its own key in it signed, by another use of the root |
| The root's keys and seeds are kept apart from identity keys and from Nilas's seeds | A use of one scheme becomes a forgery in the other |
| For Flurry's adaptive claim, every approver of the list serves the gated form, or applications accept only gated terms | The coordinator picks the plain form |
| An application that trusts only one kind of key tests the kind. A stock X.509 validator does not read it | The weakest kind counts |
| Each name belongs to one list, at all approvers of the root. This holds until that list counts as retired under this root or its last date has passed | One group gets a certificate in another's name. A name that passes to a new list names both lists on the dates that their certificates share. Those dates begin up to the new `skew` before the passing. They end at the old list's last date, or sooner as the last row bounds. One calling program that does not confirm its retirement note to the operators holds the name back up to this last date |
| An application that ascribes a message to a group signs its own name or `lid` with the message, in one field that all uses under this context fix. The verifier ascribes the message only to the group of the credential that it checked, and tests that the field names this group. TLS meets both duties by hashing the certificate into the handshake | $`T`$ members of another list certify the same key in their own name, and the message verifies as theirs. Or their own key signs a message that names another group |
| Under the empty context, the signers of a key with a DNS name approve only a handshake of their own service. Their application forms its bytes, and they never approve bytes that a requester chose | A requester gets the CertificateVerify of a TLS 1.3 handshake signed, and speaks under that name. Even with this duty kept, the server that holds the ephemeral secret of an approved handshake speaks under the name on that connection and on those that resume it. So for TLS the threshold does not tolerate the corruption of any server from which the signers take handshakes |
| Approvers test dates against a clock. Before dropping a retired list's entry, each calling program of the root writes a retirement note for the list. The note goes in a store that no restart or restore sets back. The calling program passes no request on a list with such a note. A calling program gets all retirement notes when it takes a share. A calling program that was down, or lost this store or a part of it, gets them before it serves again. The store keeps a head from the operators and a checksum over all its parts; a store with no head or a failed checksum counts as lost | $`T`$ leaked identity keys certify keys for all periods up to the list's last date. This happens also at a calling program whose backup brings a dropped entry back ([forgery under the root, 3 of 3](../code/calc/security/attacks-nilas-keys.py)). With the date test and the retirement notes, a certificate outlives the last of these notes by at most the largest `skew + longest` that an entry for the list had at any calling program, read on that program's clock. An instruction to retire that is held back delays this time |

## 5. Sizes and test vectors

With an ML-DSA-65 root and no free bytes, a credential has 5,342 bytes and an X.509 certificate for a Nilas key with dates through 2049 has 5,659, as [a test](../code/nilas-root/tests/root.rs) checks. The vectors are in [code/nilas-root/vectors](../code/nilas-root/vectors/nilas-root.txt).
