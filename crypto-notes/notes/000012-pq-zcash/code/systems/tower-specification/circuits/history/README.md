# The history proof inside V

The circuit of V, the wallet's statement on value, holds the verifier of [the history proof](../../../../../notes/sets/pruned-epoch-nonspend.md), as Lean's `HiddenChild.stm` states it. This folder gives that verifier its inputs. It wraps [the child's prover and verifier](../../../../sets/pruned-epoch-nonspend/child/) in the C functions of `history.h`: one proves a payment's reads, and one returns the value of each variable of the statement (messages, openings, tags, bits and hints).

    bash build.sh         # AVX-512 with GFNI
    bash build.sh port    # AVX2

There is one object file and one tool for each format, of 4,096 and 16,384 rows, in `bin/`. `tool.h` lists the tool's modes. Run it under `ulimit -s 65536`. A process serves one chain id, and one prover at a time. The prover stops grinding at 64 times the mean, and tries again with the next nonce.

[The value proof's script](../../../../sets/pruned-epoch-nonspend/value/run.sh) runs the tests: Lean's verifier on these values, V's witness program on them, and planted faults.
