# yardsticks

This crate implements the schemes that the constructions are compared with, benchmarked the same way as the constructions. They are FROST and threshold BLS (the classical threshold signatures), aggregate BLS, a single unmodified ML-DSA-65 signer, and a plain list of ML-DSA-65 signatures. FROST is implemented here from [RFC 9591](https://www.rfc-editor.org/rfc/rfc9591). BLS is taken from commonware-cryptography, which follows the [BLS signature draft](https://datatracker.ietf.org/doc/draft-irtf-cfrg-bls-signature/). ML-DSA ([FIPS 204](https://csrc.nist.gov/pubs/fips/204/final)) is provided by AWS-LC. For a discussion of the figures, see [ideas/ground/yardsticks.md](../../ideas/ground/yardsticks.md).

## Running

    cargo run -p yardsticks --example demo
    cargo test -p yardsticks
    cargo bench -p yardsticks --bench rows -- quick
    bash yardsticks/runs/native.sh    # x86-64: 17 of 25 under the usual flags and for the processor's own instruction set

## Correspondence with the specifications

The table maps each step of the specified schemes to the functions that implement it.

| Step | Function |
|-|-|
| RFC 9591, Appendix C: trusted dealer | `frost::deal`, `frost::deal_polynomial` |
| 5.1: commitment | `frost::KeyShare::commit` |
| 5.2: checking the commitment list | `frost::Group::prepare`, `frost::KeyShare::prepare` |
| 4.4 to 4.6 and 5.2: binding factors, challenge, signature share | `frost::KeyShare::sign` |
| 5.3: aggregation, and a check of each share if it fails | `frost::aggregate` |
| Key generation in the shape of [ChillDKG](https://github.com/BlockstreamResearch/bip-frost-dkg) | `frost_keygen::start`, `combine`, `Dealt::sign`, `group`, `Signed::finish` |
| Threshold BLS | `bls::deal`, `bls::KeyShare::sign`, `bls::Group::recover`, `bls::verify` |
| Its key generation, by the library's Joint-Feldman ceremony | `bls_keygen::start`, `route_dealings`, `Started::acknowledge`, `route_answers`, `Acknowledged::log`, `group`, `Acknowledged::finish` |
| Aggregate BLS with proofs of possession | `bls::Registry::new`, `certify`, `verify`, `bls::verify_certificate` |
| The same with one message for each signer (draft 06, 2.9) | `bls::Registry::aggregate_each`, `verify_each`, `bls::aggregate_verify` |
| List of stock signatures | `list::Signer::sign`, `list::certify`, `list::verify` |

## Security model

FROST and BLS are based on discrete logarithms; both are broken by a quantum computer. Both key generations additionally depend on Diffie-Hellman pads under SHA-512 and on signatures over Ed25519's curve. Each scheme tolerates T - 1 corrupt parties together with a corrupt coordinator; threshold BLS key generation tolerates N - T, matching the library's fault model.

Cheater identification works only over authenticated channels (for FROST, see RFC 9591, section 5). When a party reports a cheater, the report holds only if the reporting party is honest and the coordinator forwarded the reported party's message unchanged. Blame is attributed by position in both key generations and in `frost::aggregate`, `Registry::new` and `aggregate_each`, so the coordinator must place one message from each sender in that sender's position. In every call the coordinator must drop any late reply to an earlier request, and a party must pass to each state of a BLS ceremony only that ceremony's messages. Refusing amounts to sending nothing. In both key generations, an empty message in a party's position identifies no one. In the other calls an empty message can identify the party that refused, so there the coordinator must leave such a party out or stop.

## Obligations of the caller

The caller must:

- supply fresh secret bytes for every seed (`commit`, `deal`, both `start` functions, which draw only from the seed, the weights of batch checks, and the key constructors), and never restore a nonce from a copy;
- approve every message before a party signs it (RFC 9591, 7.7);
- give each party the correct host keys (the long-term keys that parties use to decrypt shares and to sign the transcript), and never use the number of a BLS ceremony twice with the same keys and threshold, even after a failed ceremony;
- guard a host key as carefully as a share, because in every past key generation that key decrypts the shares sent to its party (and, for BLS, the shares its party sent);
- admit each aggregate key along with its proof of possession, or rely on whoever admitted it, and never list a key twice: `Registry::new` refuses a repeat and identifies no one for it, but `verify_certificate`, `aggregate_verify` and `list::verify` would count it twice.

## Testing and verification

Nothing in this crate has a refinement proof in Lean. FROST is checked against the RFC 9591 test vector in Appendix E.1, and ed25519-dalek's strict verifier accepts its signatures. Under the standard proof-of-possession ciphersuites, BLS signatures and certificates are accepted by blst's verifier, with the message framed by the namespace (its length, the namespace, the message); commonware itself is built on blst. AWS-LC's verifier accepts every list, and for each list one of its signatures passes three off-the-shelf verifiers as well. Runs of FROST and BLS from fixed seeds are pinned by digest. Lists are not, since AWS-LC draws its own signing randomness. Every change listed in `tests/mutants.tsv` makes a test fail.

## Limitations

- The crate is a cost baseline. `ct.sh` runs every scheme and both dealers. It finds no secret-dependent branch, address or division in the crate's code; the crates called from it are not assessed. FROST and BLS keep keys, shares and nonces in boxes wiped on drop (`tests/freed.rs`). Holding and freeing the keys of a list is AWS-LC's responsibility. During the BLS ceremony, each call that a party makes on secrets overwrites the stack below it, to a depth set for the release profile (`tests/stack.rs`, at 2 of 3). For thresholds between roughly 11 and 31, the library's sums of public commitments extend below that depth, leaving their frames on the stack. The stack is overwritten nowhere else. A BLS ceremony state can hold stale stack bytes, also from the frames of the call that made it, and the crate does not wipe heap blocks that the library frees while a key is dealt or generated. Tests in `tests/` cover how the crate rejects hostile input.
- FROST's key generation retains ChillDKG's rounds and message layout on Ed25519 but drops its encodings. It lacks a Taproot tweak, recovery, and any step that identifies the dealer of a false share. As a result, such a share aborts the run without identifying anyone, and a party whose certificate is withheld ends up without the key. Its benchmark rows appear under the design frost.
- The library expects the caller of its ceremony to provide private channels and a common log. In the wrapping used here, pads hide the shares, the first T parties deal, and a log is accepted only once all N acknowledgements are in. As a consequence no share is revealed, any fault aborts the run, and a party whose logs are withheld is left without the key. This wrapping of the library's ceremony, in which cheaters can bias the key, is not covered by any proof. Key-generation rows are measured at f = N - T.
- Every Ed25519 point is validated by multiplying it by the group order, in variable time. A group of prime order would not need this check, so FROST's times here include a cost that such a group avoids. Signatures are checked with ed25519-dalek, whose equation has no cofactor; the cofactored equation that section 6.1 of the RFC asks for follows from it.
- RFC 9591 sends FROST's list of commitments together with the message, but the benchmark sends it before the message, so the signers are fixed in advance. Total rounds and bytes stay the same, while the list's 66T bytes and the work on them are moved to before the message. The rows count a stored state consisting of the list and the two nonces, and signing rows are measured at stock = 1.
- With N parties, BLS uses a threshold of N - floor((N - 1) / 3) or N - floor((N - 1) / 2).
- When there is one message per signer (rows with messages = each), the verifier holds the pairs of signer and message, and for that reason the sum is the only part counted as read. As the draft specifies, `aggregate_verify` checks that every key lies in the subgroup. Rows with cached keys skip this check. Above 1,024 parties the rows with messages = each rest on three runs of one aggregate and five checks.
- BLS and AWS-LC rely on assembly, while FROST relies on curve25519-dalek's vector code. Because the constructions are written in portable Rust, single signers are additionally timed with the portable crates mldsa (the one the constructions use), fips204 and ml-dsa.
- AWS-LC expands each key at every check, so a second row for lists times mldsa on expanded keys. Each party in a list is counted as storing 4,032 bytes, namely the expanded key it signs with.
- Beyond 100 parties, a row reports the mean time per party (cpu-party-mean) rather than the busiest party's time.

## Benchmark rows

[Rows of bls-aggregate](../../benchmarks/designs/bls-aggregate.md), [rows of bls-threshold](../../benchmarks/designs/bls-threshold.md), [rows of frost](../../benchmarks/designs/frost.md), [rows of list-certificate](../../benchmarks/designs/list-certificate.md), [rows of mldsa](../../benchmarks/designs/mldsa.md).
