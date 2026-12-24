# Lengths of terminals

These programs model the length and the times of [a terminal](../README.md), and search for short shapes. They give the shapes `../shapes/recursive-design-*`, and the figures under "Toward 10 kB" in Appendix F.2 of [short hash-based proofs](../../../../notes/short-proofs/short-hash-proofs.md).

## What to run

    python3 model.py ../shapes/recursive-design-three-layers-shorter.txt 178
    bash ../build.sh sample-length terminal terminal-twelve terminal-twelve-128
    bash search.sh > search.out
    bash compare.sh DIR 4 three-layers-shorter

- `model.py` prints the mean bytes of each part of a proof, and the prover's and the verifier's time on one core. Its second argument is the bytes sent beside the layers: 1,320 for the accumulator, or 178 for the suffix.
- `search.sh` runs the searches in `searches.txt`, and rewrites the shapes that have a name. It takes over two hours of processor time. A search minimizes bytes plus a price for each second of proving and each millisecond of checking. It tries the fields, lengths and options that the prototype supports, with one level in the program layer. It is a heuristic, so a shorter shape may exist.
- `compare.sh` proves the blocks in DIR, which [`recursive-design/prepare.sh`](../recursive-design) has prepared, and prints the measured means beside the model's. Its output on a Xeon Platinum 8375C is in `compare.out`. Proofs of over 100 core-seconds ran on 4 to 16 cores, and the others on one. They need 13 to 25 GB of memory, and their times vary widely, since a few long searches for a nonce take most of the work. Times start from the block circuit's assignment.

Two of the shapes, `twelve-rounds-128-bits-faster` and `twelve-rounds-128-bits-sponges`, have a sponge in the program layer. The hidden Keccak layer then has no constant tags, and proves calls that lie in no fixed set of inputs. Its step assumes more: Lemma SG of [the page on composing terminals](../../../../notes/recursion/terminal-proof-joins.md) covers it only if those calls count as an unrelated function. The same holds for every search whose `hidden` has an `f` before its last letter.

The search does not certify the shapes that it finds. `../bounds/run.sh` and `check_bounds.py` in [`terminal-layers`](../../../shared/terminal-layers) apply the theorems to compute a shape's errors.

## Files

| File | What it holds |
|-|-|
| `model.py` | The model. Fixed parts are counted as in `terminal/layer.h`. Nonces have a closed form, and paths and caps are simulated |
| `costs.txt` | Seconds for each count of work, fitted by `calibrate.py` to logs of `measure.sh` with `LG=1` on one core |
| `search.py` | One search. Its options are at the head of the file |
| `sample_length.cpp` | `bin/sample-length`, the shortest sample that the projected-quotient test allows |

In `searches.txt`, `hidden` has a letter for each hidden layer: `p` for one-block calls, `f` for the framed sponge and `s` for seeds. With `jb=0` the last tree is sorted at every height. These options are on [the page of the terminal's options](../../../../notes/short-proofs/terminal-proof-dials.md).
