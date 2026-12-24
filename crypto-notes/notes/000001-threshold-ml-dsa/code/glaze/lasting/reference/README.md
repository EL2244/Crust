# Reference program for Glaze on a lasting engine key

In this folder is a Python program for sections 2 to 9 of [the specification](../../../../specs/glaze-lasting.md). It follows the text of the specification, except for dealt stores and for the imported parts that follow the code, both named below. Apart from the values listed under Running, it recomputes the lines of eight of the crate's [test vector](../vectors) files: arithmetic.txt, columns.txt, session.txt, coins.txt, setup.txt, transfers.txt, relation.txt and signing.txt.

## Running

Give each command one vector file:

```
python3 check.py FILE     # arithmetic.txt, columns.txt, session.txt, coins.txt
python3 set_up.py FILE    # setup.txt, transfers.txt
python3 blocks.py FILE    # relation.txt, signing.txt
```

check.py trusts some values as they appear in the vectors and does not recompute them. These values are the set, sid, the bytes of each party, digests, totals of tosses and the slots of coins.txt. Any line that holds one of them is scored as a match.

## Files

- check.py runs the modules for arithmetic, columns, sessions and coins: base.py, columns.py, session.py and coins.py.
- The set-up and its transfers are in set_up.py.
- The relation and signing are in blocks.py.
- The rounds and steps of section 9 that are shared with the reference programs of other crates are in pool.py.
- Modules not named above implement arrays, the channel, transfers, rows, sessions, merged blocks and the driver.

pool.py, set_up.py and blocks.py import keys, draws, the argument, the insecure engine and the meter from [the glaze-joined reference program](../../joined/reference). The README of that program names the parts that follow the code. columned.py also borrows steps of its sessions from [the program for single-sample commitments](../../lasting-samples/reference). Parts of merged.py and blocks.py come from [the programs beside the specifications](../../../../specs/reference).

## Limitations

- The program treats dealt stores as src/deal.rs treats them.
- The program is not constant-time, and it runs no checks beyond those that honest parties perform.
- All parties of a set-up run in a single program. As a result, the checks it skips include the final check and the checks on tasks, lengths, ranges, own entries and echoes.
- No vector exercises the lattice engine or its reference string, because the runs that produced setup.txt use the insecure engine, small forms, and the keys and seeds of the tests. The dealt values in transfers.txt are those of the tests.
