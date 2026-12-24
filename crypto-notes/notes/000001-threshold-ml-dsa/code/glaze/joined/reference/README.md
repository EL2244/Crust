# Reference program for the joined and tossed Glaze vectors

The Python program here computes the lines of `glaze-joined.txt` and `glaze-tossed.txt` in [vectors](../vectors) that are not covered by [the reference programs beside the specifications](../../../../specs/reference).

## Usage

```
python3 runs.py FILE
```

`FILE` is either of the two vector files. Of the lines in that file, the program computes:

- the whole runs;
- the block, step by step;
- the keys at parameter set 211;
- the task and sid of a pool;
- each line of the call.

## Details taken from the code

In the comments, a section of a specification is cited with a letter and a number. The letters are G for [Glaze](../../../../specs/glaze.md), C for [the centred form](../../../../specs/glaze-centred.md), J for [the joined form](../../../../specs/glaze-joined.md), T for [the tossed form](../../../../specs/glaze-tossed.md) and L for [the lasting engine key](../../../../specs/glaze-lasting.md). The program follows the code on three points:

- the order of a party's secret draws (`draws.py`);
- the insecure engine (`insecure.py`);
- the additions made by the tests: seeds, pair keys, deals, the dealer of coins, the meter and the order of steps.

The channel is taken from [the reference program for the lasting key](../../lasting/reference), and Sample from [the reference program for Rime](../../../rime/reference). The parties are all honest and run in one program. `quartets.py` loads the comb of 64 points from [glaze-lean.md](../../../../proofs/glaze-lean.md) and [comb-128.txt](../../../calc/variants/comb-128.txt).

## Vectors

Without exception, the whole runs sign on their first block.
