# Threshold FAEST

The Rust code in this directory implements the paper [*Potluck: Threshold Signatures from FAEST*](../paper.pdf). With it, t of n key holders can sign together without a dealer, under FAEST v3 or under FAEST′, which is the variant proposed in the paper. The single-signer verifier checks the output without being able to tell that the key is shared, a property that FROST also has. Third-party crates are used only in test tools; the code is organised in layers, each reusable independently.

## Overview

Each FAEST signature opens most of a tree of thousands of secret AES keys, and two distinct openings of the same tree reveal the signing key (see [the front page](../../README.md) for the scheme). The tree lacks any algebraic structure that could be shared. That leaves a group without a dealer no choice but to compute much of it in a multiparty computation (MPC) on secret-shared values. With the default parameter set, EM-128f, the MPC computes 3.4 million AES S-boxes per signature, and the other sets take up to 49 million ([vole-commit.md](docs/protocols/vole-commit.md)).

FAEST v3 makes the tree depend on the message. In [FAEST′](docs/faest-prime.md) the message is hashed into the last challenge, which means the MPC can run before anyone knows the message. The MPC outputs a presignature, and each presignature may serve for only one message, a restriction that also applies to FROST nonces. FAEST′ signatures are the same size as v3's, and a v3 verifier rejects them. Over [six runs](docs/results.md#single-signer), the median signing time differs from v3's by +0.2 to +1.1% on the fast (`f`) sets and by −1.1 to +1.7% on the small (`s`) sets. The table below contrasts FROST with [Potluck](docs/protocols/threshold.md), the threshold protocol for FAEST′.

| | FROST | Potluck |
| --- | --- | --- |
| Before the message | Nonces are generated locally by each signer | A committee of 2t - 1 or more parties (all of them by default) runs an MPC of a few hundred rounds to generate a batch of presignatures |
| Signers | Any t | Any t key holders from that committee (a quorum), as permitted by the [rule against reuse](#deployment-requirements) in force |
| After the message | One round | Two signing rounds and no MPC, about 2 kB per signer |
| One-time state | Every signer keeps its nonces safe | The signers must in addition ensure that no two quorums apply one presignature to different messages |
| Misbehaviour | Identifiable abort | Abort, without identifying who misbehaved |

Direct signing, available as `sign-v3` in the command-line tool `tfaest`, accepts unmodified v3 keys. In that mode all of the MPC takes place after the message is known, and signing requires every member of the committee to be online.

The MPC assumes an honest majority, which is why a committee has no fewer than 2t - 1 members, and `tfaest` rejects any smaller committee. By default, committee size decides which MPC protocol, known as the backend, is used. [`rep3`](docs/protocols/three-party.md) employs replicated secret sharing among three parties, and for larger committees [`shamir`](docs/protocols/shamir.md) employs Shamir sharing.

## Building and running

The target platform is Linux with glibc on an x86-64 CPU with AES-NI, PCLMULQDQ and AVX2, and the code is faster when AVX-512 is present. Each build is compiled for the build machine's CPU and stops with a message if that CPU lacks these instructions. Building needs a C linker (`cc`) and Rust 1.89 or newer; `rust-toolchain.toml` selects 1.99.0 under rustup. The Python tools need Python 3.10 or newer. Run these commands from this directory.

    scripts/demo.sh              # 2-of-3 on this machine: generate a key, presign, sign, verify
    tools/lifecycle.py           # after the demo: split one key, refresh it, and move it to other groups
    scripts/test.sh              # known-answer and fault-injection tests
    scripts/reproduce.sh         # the measurements
    scripts/reference.sh DIR     # sign v3 in the MPC, verify with the FAEST team's reference code built in DIR/build
    scripts/differential.sh DIR  # compare the single signer with that code on random and extreme inputs

The demo compiles the command-line tool `target/measure/tfaest` and echoes the main commands while running them. Every command is documented by `tfaest help`. The commands for building the reference code are in [the README of the Python implementations of FAEST](../../faest-v3-security/python/README.md#the-reference-code). A few tools need more:

| Tool | Needs |
| --- | --- |
| `scripts/taint.sh` | Rust 1.99.0, since it relies on unstable compiler options, with the component `rust-src`; `addr2line` from binutils; for `memcheck`, Valgrind 3.22 |
| the [mutants](docs/testing.md#mutants) | cargo-mutants 27.1.0, `ps` and a processor with AVX-512 |
| `fuzz/`, `tools/miri.py` | [cargo-fuzz and Miri](docs/testing.md#fuzzing-and-miri) |
| `tools/lifecycle.py --crashes` | `strace` |
| `tools/mlkem_vectors.py` | OpenSSL 3.5 or newer |
| `crates/tf-tcp/tests/data/gcm_vectors.py` | the package `cryptography` of [requirements.txt](../../requirements.txt) |

## Performance

All figures refer to EM-128f with security against t - 1 malicious parties; times are medians, which for presigning and direct signing leave out the slower first session of each process. Each party is allotted one core of an AMD EPYC 9R14. The parties share a single machine and communicate over emulated networks: a LAN with 10 Gbit/s and a round-trip time of 0.2 ms, and a WAN with 1 Gbit/s and 50 ms. Per-party costs of one presignature are in the first table; there, a round of the MPC is one message in one direction.

| Group | Backend | Sent | Rounds | CPU | LAN | WAN | Memory |
| --- | --- | --: | --: | --: | --: | --: | --: |
| 2-of-3 | `rep3` | 13.0 MB | 200 | 0.06 s | 0.08 s | 5.2 s | 41 MB |
| 3-of-5 | `shamir` | 18.5 MB | 283 | 0.18 s | 0.21 s | 7.4 s | 134 MB |
| 11-of-21 | `shamir` | 94.5 MB | 302 | 0.57 s | 0.60 s | 8.7 s | 150 MB |

The second table reports 2-of-3 signing latency after the message becomes known. As in FROST, a coordinator collects the signers' responses and assembles the signature. The first row uses our [example service](docs/service.md), a set of servers that sign while they generate presignatures. A single signer, by comparison, needs 0.51 ms.

| Signing mode | LAN | WAN |
| --- | --: | --: |
| Potluck through a separate coordinator (during batch generation; 2.4 ms on the LAN when idle): two round trips | 4 ms | 103 ms |
| Potluck with the signers communicating directly (`tfaest sign`): two one-way messages | 3 ms | 53 ms |
| Direct signing for unmodified v3 (`tfaest sign-v3`): the entire MPC | 77 ms | 5.2 s |

For the complete tables see [docs/results.md](docs/results.md); [docs/measurements.md](docs/measurements.md) explains the measurement method.

## Security model

Up to t - 1 parties, fixed in advance, may deviate arbitrarily. The protocols are designed so that these parties can neither forge nor learn the key, although any one of them can cause a session to fail. A signing attempt that fails can still leave them with the signature, so a party's answer in the first signing round, or its part in a run of `sign-v3`, counts as its consent to the message. In the two signing rounds a coordinator, who may be one of the signers, collects the signers' responses. The protocols place no trust in the coordinator, or in the storage that holds the public parts of presignatures. If an owner splits an existing key into shares, the threshold offers no protection until the original has been erased. `tfaest` does not perform this erasure; it falls to the owner, and is done only once every party has saved its share.

Beyond the security of FAEST and of the channels, Potluck assumes that SHAKE is secure both as a pseudorandom function and as a hash function. Each backend adds the following assumptions.

| Committee | Backend | Additional assumptions |
| --- | --- | --- |
| 3 members, t = 2 | [`rep3`](docs/protocols/three-party.md) | AES is pseudorandom |
| At least 2t - 1 | [`shamir`](docs/protocols/shamir.md) | The same, and SHAKE is collision resistant |

When a group has too few key holders, it can designate [helpers](docs/protocols/threshold.md#helpers): parties that join the MPC without holding a share. A corrupt helper is counted among the t - 1 corrupt parties. A 2-of-2 key with one helper, say, can use `rep3`, but then the helper together with either holder can learn the key. Nothing in the code stops a group from designating t or more helpers, who could learn the key among themselves.

The checks of the MPC work in a 128-bit field, so statistical security is slightly below 128 bits: a deviation escapes detection with probability below 2^-120 per session, aborted sessions included ([three-party.md](docs/protocols/three-party.md), [shamir.md](docs/protocols/shamir.md)). The parties draw their masks from streams of AES in counter mode, which never repeat a block. This adds a further term to the simulation error of the MPC, up to 2^-87 per stream and EM-128f presignature (about 2^-83 for 128s), and more for large batches. `cargo run --release -p tf-cli --example counts` prints the term. [shamir.md](docs/protocols/shamir.md) shows why this term hardly affects a forgery bound.

### Deployment requirements

The proofs assume the conditions listed below, and violating any one of them can leak the key. The library cannot ensure these conditions by itself. In practice the first two are the most important, because for these two a routine operational error is enough to lose the key.

1. *Single use.* Each presignature is used for at most one message, and all signers must follow the same rule to ensure this. `tfaest` sets no default and offers [three example rules](docs/protocols/threshold.md#single-use). Large quorums (`overlap`) and one fixed quorum per presignature (`allot`) are enforced by the signers themselves and need no external component. A log supplied by the deployment (`external`) lets any t signers use any presignature, and must then be trusted.
2. *No rollback or re-execution.* Neither the store of a signer (its secrets and its presignature records) nor any log of presignatures already used may ever be restored from a backup. Under `external` without a log, the same holds for the coordinator's directory of unused presignatures. After a restore, [honest parties alone](docs/service.md#trust-assumptions) can reveal the key. If a host has to be restored, every presignature at every party is [discarded](docs/service.md#the-coordinator) before any server starts again. A copy that misses one record is a rollback, so a server is stopped before its store is [moved or copied](docs/service.md#records). A party resumed from a copy of its memory must be counted as corrupt, also in `sign-v3`. The store needs the same protection as the key shares.
3. *Fresh randomness.* If a party uses the same randomness in two runs, one corrupt party can learn that party's share. If t parties are in this position, an outsider on the network can recover the key. As a [partial countermeasure](docs/protocols/threshold.md#snapshots), the time is mixed into each draw. Neither this nor reseeding the random generator makes a copy taken during a run safe.
4. *Private, authenticated channels to one agreed list of members.* One leaked channel key can suffice for t - 1 corrupt parties to learn the key, so channel keys need the same protection as shares. Anyone who decrypts the traffic of a presigning run, even later, learns the key; the example transport adds ML-KEM to the channel keys for [forward secrecy](docs/protocols/channels.md#assumptions). If honest parties hold different lists of members, corrupt parties can relay between them and read their channels, which the proofs do not cover, even if each list has an honest majority. `tfaest` compares the lists, but each operator must check that every name belongs to the party that shares the corresponding channel key.
5. *Identical source code.* All honest parties run the same source code, for the whole lifetime of a presignature. The library compares a 64-bit checksum of the sources in this workspace, which guards against accidents only and does not cover the compiler or the processor. An upgrade invalidates all presignatures, and an upgrade that changes the scheme also requires a new key.
6. *One scheme per key.* No key may be used with both v3 and FAEST′, or with two parameter sets.
7. *Authentic new group in resharing.* A holder that is misled about the new members discloses its share. Shares left behind by a failed import of an existing key, or by a failed resharing, stay valid until the operator erases them ([resharing.md](docs/protocols/resharing.md#limits), [service.md](docs/service.md#resharing)).
8. *Fault-free hardware.* One flipped bit at an honest party can suffice for t - 1 corrupt parties to learn the key. The stored secret of a presignature is checked each time it is used, but faults elsewhere in memory, or in a computation, can go undetected.

## Scope and limitations

The code supports the four 128-bit parameter sets and groups of 32 or fewer parties. Sessions have no overall deadline, so one slow member can keep a session open for hours. Secrets are written to disk unencrypted. In memory, [clearing them](docs/testing.md#erasure-and-durability) is best effort.

The proofs in the paper and in Lean are about the protocols. In the code, the single signer (given its coins) and the verifier are the only parts [proved equal to their models](../../lean/ties/README.md), with the functions of the crate `tf-core` taken as models. Tests link everything else to the protocols: [docs/testing.md](docs/testing.md) describes the test suite and how far constant-time behaviour is checked, and [lean/TESTS.md](../../lean/TESTS.md) compares the code's output with the Lean definitions.

For the test vectors and for 8,192 random and extreme keys, v3 signatures are identical to those of the FAEST team's reference software (version 3.0.3). That software does not implement FAEST′, so FAEST′ signatures are compared only with our own code: the Lean definitions, and `tools/faest.py`, a second implementation. Both use the same FAEST v3 constant tables as the Rust code; agreement does not rule out a misreading shared by all three.

## Documentation

[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) presents the layers and their interfaces. The transport, the store, the servers and the rules against reuse serve as examples, and any of them is replaceable. The documents in [docs/protocols](docs/protocols) specify the protocols and indicate which steps of each backend come from published work. [docs/glossary.md](docs/glossary.md) is a glossary of the FAEST and MPC terms. Library use is documented by `cargo doc -p tf-threshold` and by the [complete example](crates/tf-cli/examples/two_of_three.rs).

## Sources

The code builds on the work in the table below, and the documents in `docs/protocols` cite further sources. Numbers of the form 2016/768 are IACR ePrint archive identifiers.

| Part | Sources |
| --- | --- |
| Signature scheme | The FAEST team's specification, version 3.0 |
| Design goal | FROST (Komlo and Goldberg, SAC 2020; RFC 9591) |
| Pairwise masks | Threshold Raccoon (EUROCRYPT 2024); PRAWNS (2026/2142) |
| S-box and large fields | Canright (CHES 2005); Cascudo, Cramer, Xing and Yuan (CRYPTO 2018); Montgomery (IEEE Transactions on Computers, 2005) |
| Three parties | Araki et al. (2016/768); MAESTRO (2024/1317) |
| Larger committees | Damgård and Nielsen (CRYPTO 2007); Cramer, Damgård and Ishai (TCC 2005) |
| Checking products | Boneh et al. (2019/188); Goyal and Song (2020/134); Gruen (2024/108) |
| Fewer rounds | ASTRA (2019/429); ABY2.0 (2020/1225); ATLAS (2021/833); Ishai and Kushilevitz (ICALP 2002) |
| Channels | TLS 1.3 (RFC 8446); ML-KEM (FIPS 203) |
| AES key expansion with AES-NI | The method of Gueron's white paper on Intel's AES instructions |
| Taint tracking | ctgrind (Langley); Valgrind's client requests, written in inline assembly in [marks.rs](tools/taint/marks.rs) |
