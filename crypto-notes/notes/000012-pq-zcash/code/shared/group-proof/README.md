# The logged design's wallet prover

In [the logged design](../../../notes/systems/logged-design.md), a wallet makes one *group proof* for every two actions, each of which spends one note and creates another. This is its prover and verifier: a masked proof with seven rounds of challenges, built on the binary fields of [`../tower-kernels`](../tower-kernels/). Its circuits consist of calls of TurboSHAKE256's 12-round Keccak permutation, which is the ledger's hash, and of rows of other gates, such as the inversions in $\mathrm{GF}(2^8)$ with which the payment circuit computes seven blocks of AES-256. The prover commits with the same hash. The challenges come from oracles made of BLAKE2b, which no circuit computes. Our experiments in [hiding anchors](../../../notes/sets/anchor-lifting.md) and [hiding more of a payment](../../../notes/zero-knowledge/logged-design-hiding-proofs.md) run it on other circuits.

| File | What it holds |
|-|-|
| `config.h` | The default parameters. [The logged design's build](../../systems/logged-design/chain/payment/config.sh) puts its own `config.h` earlier on the include path |
| `circuit.h`, `widths.h`, `builder.h` | Statements, witnesses and constraint tables, and a builder for circuits |
| `cells.h`, `aes_rows.h` | Parts of the payment circuit, including its AES constraints |
| `blake2b.h`, `oracle.h` | The oracles for challenges and constants |
| `commit.h`, `modulus.h`, `modulus_clmul.h` | The commitment, and its test by [a random modulus](../../../notes/short-proofs/random-modulus-rows.md) |
| `weights.h`, `rounds.h` | The constraints' random weights, the sumcheck rounds and their masks |
| `proof.h`, `wire.h` | The prover, the verifier and the wire format |
| `symmetric.py` | The two functions that the circuits compute, for making test data. Run it for a self-test |

To build, run `build.sh OUT FLAGS...` from a folder that holds `circuit.cpp` and `main.cpp`, as [this script](../../sets/anchor-lifting/head-proof/run.sh) does. The flags set `KS` and `FL_`, which the top of `config.h` explains. It needs g++ and AVX-512 with VBMI, VBMI2 and GFNI. The headers also have switches for other layouts, which static assertions hold fixed.

The code is not constant-time, and a process can make only one call into it at a time. With `-DTEST` the caller can choose the challenges, so such a build must never be given secrets.
