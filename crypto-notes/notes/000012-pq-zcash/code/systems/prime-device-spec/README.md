# The prime design's signing device

This code goes with [the device specification](../../../notes/systems/prime-device-spec.md). It has a device that keeps only a seed, the memo standard, a host, and the scanning wallet. They run on the validator of [the ledger rules](../prime-design-rules). `sh run.sh` builds both crates, runs the tests and writes every `.out` file but one, in about ten minutes on twelve cores. It needs GCC and what [the recursive prover](../../shared/recursive-proof) needs. `python3 figures.py` prints `figures.out`.

## The crates

`signer/` implements [the hash signer](../../../notes/signing/recursive-hash-signer.md), parametrized by its sizes, along with the grafting attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) applied to it. At full size a test finds the same bytes as [the C signer](../../signing/recursive-hash-signer/signer.c).

| File in `device/src` | Rules |
| --- | --- |
| `device.rs`, `approve.rs`, `screen.rs` | V1–V9, M0–M5 and the four annexes. A request is a byte stream that is read once. |
| `account.rs`, `memo.rs`, `kem.rs`, `prf.rs` | Derivations, addresses and the memo's format (rules 1–6) |
| `request.rs`, `host.rs` | The layout of requests, and plans |
| `scan.rs`, `wallet.rs` | The scan, the scanning wallet (rules 7–14), and credit and restores for coins (G6, G7) |
| `owner.rs` | Duty O5 and limit R |
| `net.rs`, `world.rs` | A test chain, and a judge that compares a screen with what was mined and found |
| `lies.rs` | Lying hosts, founders, payers and servers |

The page leaves the bytes of a suite open, and `vectors.out` has test vectors for the ones chosen here. A PRF is BLAKE3 over a 64-byte tag block, the key and the arguments, read to the length needed. An address travels with one byte for its kind and four of checksum. ML-KEM, AES, SLH-DSA and BLAKE3 come from crates, apart from the decryption without re-encryption in rule 7.

## The outputs

| Output | What it shows |
| --- | --- |
| `proved.out` | The screens of a shielding and of a payment, which are then proved with recursive proofs, mined and found |
| `lies.out` | Each test is named and can be deleted. For each lie, the test that refuses it, and what is mined once that test is gone |
| `thefts.out` | The founder who takes two seats and the builds that sign differently, each run to a mined theft under the weaker rule and stopped under the rule on the page |
| `faults.out` | The lesser attacks, withheld approvals, and the limits of both memo profiles |
| `sizes.out` | Bytes, caps, dates, and the device's heap for requests of up to 2.7 MB |
| `figures.out` | The page's computed bounds: searches for a decryption failure, clashes of short names, and the load at which the signer's figure for many keys is vacuous |

**Reading `lies.out`.** Many tests stop a false screen or a stranded note. Others refuse transactions that validators would refuse anyway, or requests that are only malformed. In five lies the device approves, and its signature fits no transaction that can be mined. Some rules hold by the layout of a request and have no test: a listed id is an input, the ids are listed in the transaction's order, and the counts in the head are those that are hashed. Of the three tests with no lie, `M5.nonzero` fails only on a hash output of zero, and `thefts` deletes the other two. The tests in `device/tests/requests.rs` change each byte of six kinds of request, and find that one signature goes with one screen.

**Reading `thefts.out`.** Against two fixed builds, the forgeries run on a signer with 21 chains and three layers of height 3, where a one-time key that has signed once costs $2^{40}$ calls. Once a one-time key has opened two digests, a forger can sign any digest that lies under their digitwise maximum. The prediction counts these digests for each key, and the same count on real signatures of the 29 kB set gives the cost there. Against a build that randomizes its searches the forgery runs at full size, since each approval opens a new digest at one of the 32 keys of the top layer. Calls are those of the forger's two searches.

**Reading `sizes.out`.** The heap is measured between the heading and the owner's consent. It leaves out the stack, where ML-KEM works, and the signer.

Apart from `proved`, the programs test a payment's witness directly against the steps in place of a proof, so that any signer and any quorum can be used. The test chain has no proof of work, so the wallet takes its headers as given, and it holds its file in memory. Keys and randomness come from small fixed seeds, and nothing here runs in constant time.
