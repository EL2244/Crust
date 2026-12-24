# Private batch lookup: the box, its error terms, its session rules and its costs

This is the code for [private batch lookup from one lying server](../../../notes/delivery/private-batch-lookup.md). It has an implementation of the lattice lookup (the *box*), a model of the wallet's session rules, and the scripts behind the page's error terms and byte counts. The tie goes with [a page of its own](../../../notes/delivery/keyless-window-tie.md). Stored outputs are in the `.out` files.

## The box

In `box/`, `box.h` has the codes, Build, key sets and passes, `files.h` has epoch trees and hash trees, and `arith.h` sets the modulus and error distribution. The arithmetic comes from `shared/box-arithmetic` and `shared/private-read`. The server side needs clang and AVX-512, and `samplers.py` needs mpmath. In the C files, `BR` and `BR16` are the exact and sparse codes, a *block* of columns is a panel, a *mask* is the hint, and a *file* is an epoch tree.

`sh run.sh > run.out` builds and runs the tests, with times on stderr. `BIG=1` adds five runs at full size, with epoch trees of up to 147 million words, which take about an hour of one core and 8 GB. `TH` sets the number of threads that build tables. `sh time.sh` times Build and a pass on tables of the shapes of Section 8, and prints the middle one of three runs.

| Program | What it does |
| --- | --- |
| `vectors`, `samplers` | Prints hash test vectors; checks the samplers' tables against 400-bit values, and their moments |
| `table` | Makes passes on random tables, and reports bytes sent and residuals |
| `fileread` | Reads an epoch tree in two turns, the first of which finds the rows |
| `pads` | Decodes with dummy needs and repeated rows |
| `refusals` | Tries requests that the client must refuse, such as a reused segment or a panel past $K$ |
| `edge` | Shifts replies to near the threshold, and compares how often they are accepted with rows asked and with none. `run.sh` only builds it; `build/edge 400 0; build/edge 400 1` gives `edge.out` |
| `client` | The portable client. It replays a session, or times the client's steps on four tables (`build/client s 10 14`) |

Client and server share a process, seeds are test constants, and tables are synthetic. In `table` and `edge` the row check compares with the true row, in place of a Merkle path. In `pads` and `refusals` it accepts every row, and `pads` compares the output with the table afterwards. The flood is sized by Lemma 2, at the ranges that the tie proves. The margins that `table` and `fileread` print use the worst-case norm of a row of $U$ from Theorem 1(c). It appears as $4.15\cdot 10^5\approx 128n\sqrt{5n}/2^6$, because the code's unit is $q/2^{32}$ and the key is sent at 38 bits.

`trial/trial.c` is the wallet's loop over keys and filter items; `./a.out 38400 4096; ./a.out 38400 4096 1` gives `trial.out`, and the file gives its compile line. `sh time.sh` times it on a whole window.

## Scripts

Run each as `python3 NAME.py` in its folder.

| Script | What it computes |
| --- | --- |
| `terms/box_parameters.py` | The norm bound and refusal probability of Section 2, and the lattice block size |
| `terms/sparse_code.py` | The probability of an unsolvable pass, and its sums over the families of Proposition 2 |
| `terms/refusals.py` | Refusal probabilities for the wallet's tables |
| `terms/chance_passes.py` | False matches in the filter, tags, prints and prefixes, the limits that the nonce sets, and the costs of copying tags and grinding prefixes |
| `terms/summed.py` | The terms of Theorem 5 summed over key sets, salts and wallets, and the room for noise in the example of Theorem 10 |
| `session/model.py` | A test of Proposition 2 on a small model of the wallet, with forks, and with 16 broken variants of the rules. It takes about four minutes |
| `session/adaptive_keys.py` | The attack with keys chosen after the code, which hypothesis (B) rules out |
| `costs/daily.py` | Every byte count of Sections 6 and 8. `python3 daily.py svg` prints the figure of Section 8 |

`costs/fixed.py` has the wallet with tags on the fixed list of shapes, and the sizes of a tie, a header and a payment. `costs/free.py` and `costs/shapes.py` choose shapes freely, for the baseline wallet and for 100 payments per second. The models count bytes only.
