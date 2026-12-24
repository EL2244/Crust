# Rime with earned responses: Python reference

Kept in this folder is an executable version of [the specification](../../../specs/rime-earned.md), covering both formats and all three kinds of keys. It follows the specification's text and is not independent of the Rust crate. This is not a constant-time implementation: its control flow depends on secrets, no care is given to timing or memory, and nothing is erased.

## Running

To run, the code needs mpmath together with [the packages of Rime's reference](../../rime/reference/requirements.txt). [Glaze's stored file](../../../specs/glaze-centred.md#9-test-vectors) is read by all runs.

    python3 demo.py ROW      # a key and a signature on a row for tests, 201 to 206; OpenSSL verifies it
    python3 check.py         # each line of ../vectors, which the Rust crate writes, with controls that must fail (about four minutes on four cores)

## Layout

| File | Contents |
|-|-|
| params.py | the parameter rows, read from the tables of the specification, and the rows used for tests |
| earned.py | encodings, nonces, fit challenges, admission, the test, samples of a check, the file, Places, Pick, tags and masks |
| levers.py | the functions that the specification takes from [two counts with a centred row](../../../specs/rime-capped-levers.md) |
| session.py | the process with its credits, the six steps of a party, and an honest coordinator |
| fixed_set.py, pieces.py, groups.py | each kind of key: descriptions, key generation, the deal, the five rounds and Load |
| check.py | the lines of the vector files, the controls, and altered values, each paired with the test that must reject it |

Wherever the specification takes functions of other specifications unchanged, the code is taken from the references for [a fixed set](../../../specs/reference/rime-capped), [Rime](../../rime/reference) and [keys on groups](../../../specs/reference/glaze_groups.py).

## Limitations

- The caller is responsible for disks, clocks, rations and stored replies. Having no clock, the coordinator in session.py closes a session at its second wait.
- Not implemented: the host, the memory tests, and the tests on received values and the Load before the certification in key generation for a fixed set, which runs all parties at once.
- During key generation on pieces, there is no separate test of a party's own coin and opening.
- The code does not implement checks that need a fault and alter no transmitted byte: the tests on the set of a state and on the gid of the found key, Paired, Shown, check values, and the guards of runs and deals.
