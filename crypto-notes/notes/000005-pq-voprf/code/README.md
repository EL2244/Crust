# Code

The Rust implementation of Sylvanite is a workspace of eight crates. Applications use `sylvanite`, whose interface [USE.md](../writeup/USE.md) describes. The crates marked as translated keep to [a subset of Rust](../tools/README.md#translated-subset-of-rust) that Aeneas translates to Lean; the claims of [SOUNDNESS.md](../SOUNDNESS.md) are theorems about these translations.

| Crate | Contents | Translated |
|---|---|---|
| [core](core) | the OPRF of [SPEC.md](../writeup/SPEC.md): arithmetic, hashing, samplers, both proofs, keys and sessions | yes |
| [tokens](tokens) | Privacy Pass: messages, lists of keys, issuer, origin and token client, without I/O | yes |
| [pw](pw) | password hardening: the web server's and the service's steps, without I/O | yes |
| [bridge](bridge) | the client that counts rejected responses, and the operations of the browser module | yes |
| [reduce](reduce/README.md) | the reductions as programs; no part of the library | yes |
| [sylvanite](sylvanite) | the interface, with coins, stores, locks, clocks and examples | no |
| [ct](ct) | value barriers, erasure, modes of the processor and the choice of vector instructions | lib.rs only |
| [wasm](wasm/js/README.md) | the browser module and its TypeScript | no |

`cargo test --workspace` in the folder above runs the tests, which read [vectors/](../vectors/README.md); a few expected values in them come from NIST's examples, Python's hashlib and the reference implementation of Argon2. Unsafe code is confined to ct and wasm.
