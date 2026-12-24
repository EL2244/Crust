# ML-DSA in Commonware's consensus

The crates in this folder run [Commonware](https://github.com/commonwarexyz/monorepo)'s Simplex consensus with ML-DSA-65 signatures. They are built on the published crates of release 2026.10.0, and none of those crates is patched. The [security considerations](../code/README.md#security-considerations) for the Rust code apply here too. [The page on what a chain needs in place of threshold BLS](../ideas/chain/commonware.md) and the pages linked from it describe the designs that these crates implement. A *list* is a certificate made up of the signatures on the votes.

| Crate | Contents | Page | Specification |
|-|-|-|-|
| [core](core) | formats and checks as plain functions, for committees, votes, lists, evidence, headers and the steps of a light client | [lists of votes](../ideas/chain/vote-lists.md) | [simplex-lists](../specs/simplex-lists.md) |
| [scheme](scheme) | the certificate scheme for Simplex and for the aggregation engine | as above | as above |
| [relay](relay) | a wrapper beneath the certificate channel that announces a list and sends it on request | [announced lists](../ideas/chain/announced-lists.md) | [certificate-relay](../specs/certificate-relay.md) |
| [epochs](epochs) | a small chain of many epochs, on Simplex, marshal and broadcast, with lists as certificates | [committees and clients](../ideas/chain/committees-and-clients.md) | [simplex-terms](../specs/simplex-terms.md) |
| [seeded](seeded) | the pair, a product of lists and a second certificate scheme, on which prepared builds | [Varve](../ideas/seeds/varve.md) | [simplex-seeded](../specs/simplex-seeded.md) |
| [prepared](prepared) | lists with a post-quantum seed for each view, from a table prepared one epoch ahead | [Varve](../ideas/seeds/varve.md) | [simplex-prepared](../specs/simplex-prepared.md) |
| [side](side) | a threshold signer beside consensus, which signs final headers under a [short-lived key](../terms.md#short-lived-key) | [side signer](../ideas/chain/side-signer.md) | [side-signer](../specs/side-signer.md) |
| [locked](locked) | finalizations that are each one standard ML-DSA signature (unmodified FIPS 204), from sessions prepared one epoch ahead | [Freshet](../ideas/chain/freshet.md) | [freshet](../specs/freshet.md), [bytes](../specs/freshet-bytes.md) |
| [handshake](handshake) | the hybrid handshake over a composite of ML-KEM-1024 and P-521, as plain functions from bytes to bytes, with its Tamarin model | [links](../ideas/chain/commonware.md#authenticated-links) | [pq-links](../specs/pq-links.md) |
| [links](links) | ML-DSA identities, and the handshake beneath Commonware's record layer, which is left as it is | as above | as above |
| [model-test](model-test) | cases that compare library calls with their models in Lean | | |
| [sim](sim) | many validators on an emulated network, for tests and [benchmarks](../benchmarks/commonware.md) | | |
| [attacks](attacks) | attacks on these crates, each under all rules of the specifications, and with one rule dropped or an event outside the model | [old keys, committees and clients](../security/chain-clients.md) | |

A crate's package name is its folder name prefixed with `chain-`. The workspace takes [the crate fastp](../../000002-fast-p521-p384/code/small/rust/README.md) from the folder of note 000002, which must sit next to this note. Once [the tools for the Rust code](../code/README.md#how-do-i-run-it) are installed, the checks for one crate are run from the parent of this folder. For example, for the scheme crate:

    bash code/check.sh -C commonware chain-scheme

Three scripts are run from this folder. After `cargo fetch` has completed, `python3 cites.py` compares the lines of Commonware's source cited by the specifications and proofs with [stored hashes](cites.txt); `python3 places.py` counts the locations in that source where votes are signed and views move ([output](places.out)). The peak memory of the largest runs is measured by `python3 memory.py relay` and `python3 memory.py sim`.

## Proofs and interface

[lean/Consensus](../lean/Consensus) holds the theorems on finality, evidence, changes of committee (turns) and clients. The proofs folder contains [a prose proof](../proofs/simplex-lists.md) of them. The [table of refinement proofs](../lean/TIES.md) lists those of these crates that are proved to refine a Lean model (core, locked, prepared, handshake, links and relay) and how far each proof extends. Where those proofs cover the sampling of ML-DSA's challenge polynomial, the model and the code each read no more than 256 bytes of hash output; the verifier of the crate mldsa, the default backend, rejects any signature whose challenge requires more ([bounds in Lean](../lean/BOUNDS.md#s4)). The requirements that the crates impose on a certificate scheme are spelled out in [The interface, line by line](../specs/commonware-interface.md).
