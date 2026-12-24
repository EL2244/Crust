# Ogive: reference implementation in Python

This program implements [the specification](../../../specs/ogive.md) in plain Python. It is a second implementation beside the crate, as a cross-check on it; the two run the same vectors and the same script of refusals. It reuses the modules of [Rime's reference](../../rime/reference), along with Exp and mul from [Rime under two counts](../../../specs/reference/rime-capped).

## Running it

    python3 check.py          # all files in ../vectors, in about three minutes
    python3 -m unittest       # cheating parties, failed draws and false replies

`check.py` performs full runs for rows 1, 4, 7 and 10, and for rows 13 through 16 in both forms. It also replays [refusals.txt](../vectors/refusals.txt), a script of calls on requests that have been edited, repeated or delivered late. After every call, the program must agree with the crate on the verdict, on the number of free attempts it holds and on the number of open lists.

## Files

| File | Contents |
|-|-|
| group.py | rows, halves as bytes, draws, Round, the count, and the digests shared by the parties and the coordinator |
| keys.py | key generation, Check and Recover |
| pools.py, proof.py | pool generation, including the circuit of kits; the Nunatak check |
| party.py | a keeper, with the checks of sections 8 to 11 and the caps |
| coordinator.py | blocks and lists of section 12 |
| check.py, test_checks.py | the comparison with the vectors; the unit tests |
| pins.py | values of kits from calc/variants/_ogive.py: `python3 pins.py kits` prints ../vectors/kits.txt, and `python3 pins.py making` prints values of src/making/tests.rs |

## Limitations

Because it branches on secret values, the code is not constant-time. In addition, it never erases any state.

The coordinator runs fewer checks than the one in the crate. The checks it leaves out include the lengths of replies after key generation, unused bits in replies to Score, plans, approvers, link strings before a List, the size of a block, the openings of a toss and the names of pools. It also does not track pools that end while a list is in progress.

Since ExpandA and SampleInBall read from their streams without a cap, the rules of section 13 on short draws are not implemented.
