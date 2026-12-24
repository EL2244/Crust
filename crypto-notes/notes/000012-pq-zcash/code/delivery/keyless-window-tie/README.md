# The tie: circuits, provers and the wallet's check

This is the code for [tying lookup tables to block headers](../../../notes/delivery/keyless-window-tie.md). It makes synthetic windows and epochs, builds their tables and hints, proves them, and checks the proofs as a wallet would. The hints come from [the box](../private-batch-lookup), and the recursive steps from [proof-node](../../shared/proof-node), driven by [the one-proof design's prover](../../systems/one-proof-design/steps). Nothing here is constant-time.

## Contents

| Folder | What it holds |
| --- | --- |
| `hash/` | The gadgets (`gadgets.h`, `bundles.h`) and the circuits X, TW and TN (`tables.h`). One text is compiled twice: with `circuit.h` it gives constraints, and with `native.h` it writes their inputs. Also synthetic blocks, the server's layout (`plan.h`), the clear data, and the rules for reading rows |
| `link/` | The link's prover, its verifier as constraints, and the values that the wallet computes for it |
| `epoch/` | Files, and the proof K |
| `tables/` | Lists of circuit tables, and Protocol S |
| `common/` | The field of $2^{127}$ elements, product trees, and the opening. Comments here and in `link/` cite Lemmas 3 to 6 of [the lookup page](../../../notes/delivery/private-batch-lookup.md) |
| `steps/` | The circuits of the upper levels (`levels.h`, `splice.h`), the compiler, the server's and the wallet's programs, and the driver `tie.py` |

The shapes are in `hash/shapes.txt`, where `three` and `ten` are those of the page. The shapes of Files are in `epoch/layout.h`. `bin/epoch-tie` is server and wallet for an epoch, `bin/tables` makes and proves the lists of Protocol S, and `bin/probe` reads the values of the circuit tables from a proof. The code calls E′ `E2`, the circuit that only verifies Y `top`, and BLK's place in a pool `BLOCK`.

## What to run

You need GCC, clang, OpenSSL, Python 3, and a processor with AVX-512, GFNI, VNNI, VPCLMULQDQ and the SHA instructions. `DIR` below is a directory where the programs write their circuit files and proofs.

    bash build.sh
    bash hash/faults.sh > hash/faults.out
    python3 hash/capacity.py > hash/capacity.out
    python3 hash/factors.py > hash/factors.out
    (cd hash; gcc -O2 pending.c && ./a.out > pending.out)
    bash small.sh DIR > small.out
    bash steps/faults.sh DIR > steps/faults.out
    bash run.sh DIR release > release.out
    bash tables/test.sh DIR/r/ten > tables/test.out
    bash epoch/build.sh; bash epoch/faults.sh > epoch/faults.out
    bash link/faults.sh > link/faults.out
    for s in three ten epoch-three epoch-ten join plain; do OMP_NUM_THREADS=8 bash run.sh DIR $s > times/$s.out 2>&1; done
    python3 costs.py > costs.out

| Output | What it shows |
| --- | --- |
| `hash/faults.out` | Every object, word and tag of a small window is read back by the wallet's rules. Planted faults are refused, and pass once the constraint that stops them is deleted |
| `hash/capacity.out` | The load that each shape of a window or an epoch holds, the blocks of junk that overflow it, and the hash calls of each gadget |
| `hash/factors.out`, `hash/pending.out` | The number of factors in the product test, and two facts about the field that Appendix C uses |
| `link/faults.out`, `epoch/faults.out`, `tables/test.out` | The same kind of test for the link, K, Protocol S and the wallet's tests on an epoch's clear data. For K, "the shares" and "the prefixes" are the comparisons that are made outside it |
| `small.out` | Whole ties on small shapes: a window, an epoch, a join, flipped bits in the tie and in the clear data, and faults carried through all the provers. It takes a few minutes on 16 cores and 25 GB |
| `steps/faults.out` | Cheating provers against the upper circuits and the wallet's own tests. Each is refused by one check, and accepted once that check is deleted. It takes about 20 minutes on 16 cores |
| `release.out` | The size of every circuit and proof, and of the circuit files |
| `times/` | The output of `run.sh` at full size, with times. A window takes 8 cores a few minutes, and 41 GB. The files for windows and epochs are the medians of three runs, and most runs lie within 6% of them |
| `costs.out` | The page's table of costs, summed from `times/`, and the estimate for a shape that holds any window |

The numbers in `MUST(n, …)`, `CK(n, …)` and `TEST(n, …)` name checks. In `epoch/bin/epoch` and the programs `bin/*-hooks`, the environment variable `DEL=n` leaves out check `n`. `FAULT` and `LINKFAULT` plant faults in `bin/window`, `bin/seal` and `bin/epoch-tie`, and `SFAULT` in `tie.py`. Four checks of the gadgets have no fault that passes without them. On valid blocks the product test implies checks 3, 7 and 13, and check 5 rules out cycles of nodes, which would need a cycle of hashes. The same holds for check 32 of K, on node 0, whose value is part of its own input. The test that siblings past the end of the last row are 0 follows from the hash of their parent.

## Stand-ins

Blocks have the chain's hashes and trees, with random words in place of notes, ciphertexts and proofs. A header is its parent's hash, $`H_{\mathrm{head}}`$, the anchor and the branch, with no proof of work. The seed of the masks, the branch and the record before an epoch are constants, and the words of blocks and epochs come from fixed seeds. Server and wallet exchange files, and the wallet takes the headers and the first height in them as its own.
