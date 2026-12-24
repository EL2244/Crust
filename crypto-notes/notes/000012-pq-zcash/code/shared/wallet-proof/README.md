# The wallet proof of the tower design

This folder holds the prover and the verifier of the wallet proof in Sections 4 and 9 of [the tower's inner protocols](../../../notes/short-proofs/tower-inner-protocols.md), masked as in Section 3 of [the page on hiding](../../../notes/zero-knowledge/masked-proof-hiding.md). It proves a circuit of BLAKE3 calls with one Ligero commitment over GF(2^16), and its verifier is a program of Keccak calls and field operations that [a batch](batch/) proves in turn. The verifier follows `NL.run` in [Lean](../../../lean/shared/recursive-ledger/TowerProofs/NlVerifier.lean).

| File | What it holds |
|-|-|
| `field.h`, `keccak.h` | The fields, the fixed maps between them, and the tags of the hash calls |
| `shape.h`, `shapes.py` | The parameters, given at run time, the sizes that follow from them, and a search for the shortest proof of a circuit |
| `circuit.h` | The loader. It expands a circuit file into glue rows and the graphs of the four layers, and computes the digest that starts the transcript |
| `verifier.h` | The verifier, as a template over its values. On field elements it checks a record and names the checks that fail |
| `terms.h`, `compile.h`, `program.h`, `emit.cpp` | The verifier run on symbols, and the compiler from the result to a program. It commits values as hints, so that no wire has more than five products below it |
| `check.h`, `check8.h`, `check.cpp` | Interpreters of a program, for one record and for eight at once |
| `verify.cpp` | The verifier on field elements, with no program |
| `prover.h`, `prover_steps.h`, `prove.cpp` | The prover, one function for each step, with the nonce rule, a check of its own claim and retries on a new fresh word |
| `commit.h`, `layers.h`, `glue.h`, `rounds.h`, `transcript.h` | The masked table and its salted columns, the layers on bits, the glue, the radix rounds and the response, and the search for nonces |
| `kernels.h`, `simd.h`, `simd_shuffle.h`, `keccak8.c` | The inner loops, and the vector operations for AVX-512 with GFNI, for AVX2 or SSE, and in plain code |
| `decode.h` | The extractor's decoder: it finds the columns that fit the response, corrects wrong ones and interpolates the rows |
| `test.cpp`, `test_checks.h`, `test_hiding.h`, `sample.py` | The tests, and a sample circuit |

A shape is written `cb,t,dd,cf,rho,n1,gq,id,15,network,branch,chain,extra words,margin`, as `shape.h` explains. The programs check that a shape is in range, not that it is sound: `shapes.py` computes its errors. A witness lists the words of each block from the counter on, and every block holds the true output of its call. A record is the item, the column key, the state after the roots, the messages with their nonces, and the openings.

```
bash build.sh
bin/emit circuit shape program [expanded [advice]]
bin/prove circuit shape witnesses count records
bin/check program records
bash run.sh tests|taint|times [folder]
bin/verify circuit shape records
```

`emit` also writes the expanded circuit and the advice that [the mechanical checks](../../systems/proof-tower-machine-checks/) read, and `HINTS=n` fills the program up to `n` hints. The build needs g++ with C++20 and Python 3, and `taint` needs Valgrind. `prove` uses fixed seeds, so that its records can be reproduced; its builds for threads, AVX2, SSE and plain code give the same bytes.

Lean's verifier covers up to 2 blocks a coefficient, 8,192 blocks, 2,048 coefficients, 32 points and 256 seeds. The prover and `verify` also take wider shapes, up to 32 blocks a coefficient, 2^20 blocks, 84 points and 4,096 seeds. One radix round still folds the blocks of a coefficient, and five rounds still close the proof. They fold the rows and the two sent vectors modulo 1,024, and each part of that length is one more term of the merged test. There are more masks than points, in steps of 16, and beyond 56 points a lane of the answer names six of them. [The value proof with reads as constraints](../../sets/pruned-epoch-nonspend/value/) uses these shapes.

The outputs are for the circuits V and S of [the specification](../../systems/tower-specification/). There, `bash circuits/run.sh folder make fill` writes the circuit files and the tables. The counts of hash calls depend on the tables.

- `tests.out`: sizes, cheating provers (a run counts at every check that refuses it), records forged to fail one check alone, a flipped bit in every byte, masks changed at fixed challenges, ranks of the shifts, the patched prover on the zero table, hash calls, and the decoder. V is also proved in a shape with 32 blocks a coefficient and 84 points.
- `taint.out`: branches and addresses that depend on the witness, the seed or the fresh word, as Valgrind finds them in the AVX2 build. Messages, roots, opened columns and the verdicts on the witness count as public.
- `times.out`: one core of a Xeon Platinum 8375C.
