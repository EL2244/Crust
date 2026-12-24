# nilas-root

Related documents: [page](../../ideas/test-skipped/nilas-root.md), [specification](../../specs/nilas-root.md), [proof](../../proofs/nilas-root.md), [Lean statement](../../lean/NilasRoot/Statement.lean), [refinement proof](../../lean/TIES.md#nilas-under-a-root-key).

## Overview

A fixed root key certifies the short-lived keys of [nilas](../nilas). A verifier holds the root's public key throughout the deployment and checks two standard signatures, one by the root on the credential and one by the short-lived key on the message.

The crate implements two certificate formats, plain and X.509, and the approver. An approver stands in front of each party of the root. A Nilas run signs statements, called vouches, for a new short-lived key. The approver checks these vouches against its member list and policy, and its party may sign only after that check. The specification is in [specs/nilas-root.md](../../specs/nilas-root.md), the proof in [proofs/nilas-root.md](../../proofs/nilas-root.md).

## Running the demo and tests

    cargo run --release -p nilas-root --example demo
    cargo test -p nilas-root

Rime acts as the root in the demo, and the crate `rustls-webpki` as a standard X.509 validator. The tests add majority Moulin, unaided Moulin, Gyre, Graupel and a single standard signer outside the group as roots. When Gyre, Graupel or unaided Moulin is the root, the tests stick to the X.509 format. The tests run Graupel's engine in the clear.

## API

| Step | Function |
|-|-|
| Approve | `Approver::plain`, `Approver::x509`, under a `Policy` |
| Form the string | `plain::string`, `x509::string` |
| Assemble | `plain::credential`, `x509::certificate`, `x509::Anchor::certificate` |
| Verify | `plain::check` once per key (`plain::check_under` for other kinds of key, and only under a reserved context), then `Certified::verify`; or an X.509 validator that keeps the duties below |

## Caller requirements

The crate assumes what Nilas and the root scheme assume. Section 4 of the specification states the caller's obligations, and [section 7 of the proof](../../proofs/nilas-root.md#7-tables-of-inputs) presents them step by step. The list below gives them in short, and the specification and the tables bind where they say more.

### Approver and verifier setup

- The caller equips each approver with an authentic member list, a policy on terms and a clock. It fixes, list by list, the kind of key, the format and the root's key (and, for [Flurry](../../specs/flurry.md), the digest of the KEM keys, and for range keys the deployment's domain), and no request gets to choose any of them.
- The caller provides each verifier with the root's authentic key and a clock. It refuses a [blank](../../specs/definitions.md#blank-keys) root key before it sets up an X.509 trust anchor: `check` and `check_under` make this test, and `x509::Anchor::new` and a standard validator do not.

### Shares of the root key

- The caller accepts a share of a root key only from its own run or from the dealer that its operators named, since a second dealer can copy a public key.
- Where the caller has another record under the same key, it accepts such a share only if its operators approved a move, repair or recovery. It stores each approval with its record.
- No one but the operators adds lists.

### Verifiers and validators

- Each verifier compares the list's hash, or a non-empty name, with the expected value. The comparison is needed because `check` accepts any list under the root.
- Each X.509 validator accepts one certificate below the anchor, which is not a CA, has the key usage digitalSignature and verifies under the root's key, and never the anchor itself. Like `check` and `check_under`, it rejects a certified key equal to the root's key. A standard validator need not make this test (`rustls-webpki` does not), and no approver forms an X.509 string for such a key.
- An application that trusts only one kind of key tests the kind, which in X.509 is the organizational unit of the subject (none for Nilas). A standard validator ignores it, and without this test the weakest kind counts.

### Key separation, names and retired lists

- Identity keys and Nilas's seeds are kept separate from the root's keys and seeds.
- Each name stays assigned to one list until that list counts as retired under the root, which needs each serving holder of a share, of an approved take or of an entry for the list to confirm its mark, or until its last date has passed (suffixes never overlap).
- Before it drops the entry of a retired list, each caller marks the list in a store that no restart or restore rolls back, and it never serves a marked list. It gets all marks when it takes a share. After it was down, or lost any part of this store, it serves nothing until it has all marks.

### Messages

- When an application attributes a message to a group, it signs its own name or its list's hash along with the message. A verifier attributes such a message only to the group of the checked credential, which the message must name.
- Under the empty context, a key with a DNS name signs only the handshakes of its service.
- A party of the root approves a message only if its approver formed it, or if `free` accepts its context and that context is not reserved by the root's own scheme. It approves no pre-hashed message and no externally supplied μ.

### Lifetime of the root key

- The rule for approving messages (the last requirement above) is in force from the first use of the root's key until no verifier holds that key any longer. A key that has ever signed, or received approvals, outside that rule may not be the root, since no verifier can tell when a string was signed.

## Verification

[The refinement proof](../../lean/ties/Refine/NilasRoot) establishes that the approver, both strings and the plain verifier compute the model's functions on all bytes, except that the verifier also refuses the root key and the X.509 writer the key of its anchor (`refines`). Any win against these calls is a forgery against the root or a win in the game of Nilas, up to 2^-256 for each identity key (`carried`, `secure`, `secureStock`, `secureStockQuantum`). This takes the premises of the game on the code of [nilas](../nilas), among them that each vouch of a run is signed by `Statement::vouch`, random oracles, ideal draws, no leak of a run, a root that is a model on ideal parts with the verifier of ML-DSA-65, and fixed lists and policies with no mark on a retired list, of which those of one threshold and parameter set count. The crate has no host, so the game itself tests each request to sign that bypasses the approver, and a party that signs without this test is not covered. The premises appear in full in [the table of refinement proofs](../../lean/TIES.md#nilas-under-a-root-key). The games draw a challenge from 256 bytes of the hash stream and settle for a lighter one if those bytes run out ([bounds](../../lean/BOUNDS.md#s3)). For identity keys of FIPS 204, its loops are capped at the bounds of `mldsa` ([on bytes](../../lean/BOUNDS.md#s4)). For X.509, the model's reader takes the place of a validator. The game does not count any string whose subject names an organizational unit, which confines it to validators that refuse such a subject, and no claim covers a stock X.509 validator. The proofs do not cover the compiler, the translators or their models of the standard library. `mutants.tsv` lists changes that the proofs reject, and two harmless ones that they accept.

## Tests

The tests drive the crate under each root listed above and, on samples, compare the X.509 path with the standard validator. For other kinds of keys, the strings are pinned byte for byte, and no claim in Lean bounds forgeries under their X.509 form. The mutations that the tests reject, whether in the crate or in the roots that the tests drive, are listed in [tests/mutants.tsv](tests/mutants.tsv).

## Limitations

- A certificate can be obtained with few honest approvals. Under a root that tolerates all but one of its threshold being corrupt, a single approver holding a false list certifies any key. Under majority Moulin or Gyre, the threshold minus the number of corrupt parties is how many such approvers are needed.
- A credential names no signer and cannot be revoked before its last date. While the first date lies within `skew` of the clock, a replay of the vouches can extract a second signature of the root on the same string. A block on the hash of the first credential or certificate does not catch the second, which in X.509 carries the same issuer and serial number.
- Each new short-lived key costs one run of the root, and all of the root's limitations apply.
- The approver in this crate is the one for Nilas. The approver for range keys lives in [range-keys](../range-keys) and is built on `Policy::allows` and on the strings of this crate. The bound under a root is proved for [the model of range keys](../../lean/RangeKeys/Main.lean). Under a threshold root it counts nothing once commands to move the root's key, refused or not, have ended that key's protection. The bound is not transferred to that approver's code, whose calls the refinement theorem [`Refine.RangeKeys.Main.approves`](../../lean/ties/Refine/RangeKeys/Main.lean) covers.
