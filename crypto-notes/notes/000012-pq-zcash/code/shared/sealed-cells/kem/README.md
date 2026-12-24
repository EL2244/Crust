# The KEM slot

How a note reaches its payee in [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md) (A.6, Appendix D) and in [the standard-parts design](../../../../notes/systems/standard-parts-design.md) (Appendix D). The trait `Kem` in `src/lib.rs` is the slot, and these types fill it.

| Type | What it is |
|-|-|
| `Mk`, `Mks` | Wrapped ML-KEM-1024, plain and padded. Dec is form S, and `mk::Standard` has form K and Dec as defined |
| `Ks`, `KsPlain` | The wrapper on whole ML-KEM calls, for any implementation of the trait `MlKem` |
| `L34`, `D87` | Our diversified KEM, from [the cell prototype](../../cell-prototype/) and from [its C code](../../../delivery/lwe-diversified-addresses/) |
| `Toy` | An insecure stand-in for tests that run many histories |

`mlkem.rs` is ML-KEM-1024 with its inner scheme exposed, which decrypts under eight keys at once. `pad.rs` is the padding code. The identifiers hash the texts `mk.txt`, `mks.txt`, `ks.txt` and `pad.txt` in `src/`, and `known.txt` has the self-test's answers. `MlKem` is also implemented on the `ml-kem` crate, on the library of [note 000003](../../../../../000003-fast-mlkem-mldsa/code/) (feature `note3`) and, in [`../scan`](../scan/), on AWS-LC. The build needs gcc and Python for D87's tables.

## Tests

| Command | Output | What it checks |
|-|-|-|
| `sh run.sh` | `tests.out` | Attacks that fail, and win once the named checks are deleted; every flipped bit of a ciphertext; agreement of Dec with its two forms; agreement of `mlkem.rs` with the three other implementations |
| | `cross.out` | NIST's vectors for ML-KEM-1024, read from the package of the crate `fips203`; Unc and Lift against [Python integers](../../uniform-ciphertext/reference.py); the self-test's known answers against [the Python wrappers](../../uniform-ciphertext/wrappers.py) and the Python D87 |
| `python3 ../../cell-prototype/delivery/mutants.py wrappers 200` | `mutants.out` | Which faults, drawn by rule, the self-test notices |

Key generation, Addr, the test of a key, Enc and Fill refuse until the instance's self-test has passed (`selftest.rs`). It runs once per process and id byte, so only on the first implementation of ML-KEM that an instance uses: each arithmetic step against slow arithmetic, the known answers, and ciphertexts that Dec must refuse. For D87 it has only the last two parts. `echo self-test MKs | cargo run --release --bin kem_io` times it, at 0.3 to 0.5 s for the wrappers on one core of a Xeon 8375C. It notices 137 of 151 faults that compile; the remaining 14 change no output on 48,000 ciphertexts, for the reasons in `mutants_kept.txt`.

[`scan.sh`](../../../systems/sealed-cell-design/scan.sh) measures times. [The leak tests](../../../../bench/ct/README.md) cover Dec, Addr and the padding code of the wrappers. Secrets are not erased, and Enc samples ML-KEM's matrix in time that depends on the public key.
