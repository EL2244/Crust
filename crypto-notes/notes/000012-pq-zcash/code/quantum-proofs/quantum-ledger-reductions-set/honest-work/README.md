# The honest work in the quantum bound

The quantum reductions rerun every honest party, so their times $T$ and $T'$ include that work. These programs count it for the base, middle and W sets, and evaluate Theorem E on the counts. Section S3 of [the supplement on the clock](../../../../notes/quantum-proofs/quantum-ledger-reductions-segments.md) gives the allowances that the other scripts use.

| File | What it does |
|-|-|
| `count.sh` | Compiles the wallet provers and a plain ML-KEM-768 with operation counters, runs them and prints `count.out`. It needs what [the prototype](../README.md) needs, and its build `key` |
| `count_block.sh` | Does the same for [the block prover](../../../shared/keccak-block-proof/), phase by phase, and prints `count_block.out`. `program_sizes.py` reads the sizes of its programs |
| `opcount.py`, `counters.h`, `counting_clock.h` | Add the counters to GCC's assembly, and read them |
| `count_wallet.cpp`, `count_kem.c` | The programs that are counted |
| `honest_work.py` | Steps, oracle queries, lookups and depth for a transaction and for the chain, and the steps of scans and mining. An allowance stands in brackets beside its count |
| `bounds.py` | Theorem E(b) without $\varepsilon_u$, for set W, on these counts, and with scans and mining added |

`bash run.sh` rewrites the last two outputs in about three minutes of core time.

A *step* is one call of the 12-round permutation. We convert other work in three ways: by 64-bit word operations, which suits the machine in Section 2 of [the main page](../../../../notes/quantum-proofs/quantum-ledger-reductions.md); by two-input gates; and by measured time.

- *Counted by running the code:* the wallet provers, Check, a validator's share, the KEM, and the block prover on 16 and 128 slots. Work inside the C library is left out, except for copies and fills. The code is compiled for one fixed processor, and the counts depend on the version of the compiler. The block prover's counts also include its luck in grinding, which moves them by a few percent. Figures at $K=1{,}022$ extend the line through $K=256$ and 512; the count for four inputs at $K=512$, which has as many rows, is within 3% of it.
- *Counted from the algorithm:* the signer, oracle queries, lookups, depth and the block proof's reader. The formats are those of Section S16 for W and of the flat ledger's Section S2 for the base set, scaled with $K$. The middle set takes the base set's rates, with 14 more grinding bits at each fold. A lookup costs one step.
- *Measured:* the times, from [the data files](../../../shared/flat-oracles/).
- *Assumed:* that the capacity $K$ doubles from 128 as the chain ages and stops at 1,022, the largest capacity; the numbers of wallets and addresses; and the rates of mining.
