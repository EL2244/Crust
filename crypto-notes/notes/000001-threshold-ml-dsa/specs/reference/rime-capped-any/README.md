# Python reference for Rime under two counts, for any signer set

This folder holds a runnable version of [the specification](../../rime-capped-any.md), written in plain Python, with its vectors. It is meant to be read step by step in parallel with the specification's text.

## Usage

The code imports the reference implementations for [a fixed set](../rime-capped) and for [Rime](../../../code/rime/reference), and its package requirements match theirs.

    python3 demo.py      # a key and two signatures at a short row; OpenSSL verifies them
    python3 check.py     # each line of vectors/, from the stored seeds and choices, with controls that must fail (about 35 minutes of processor time on a Xeon at 2.6 GHz, spread over all cores)

## Files

| File | Contents |
|-|-|
| rows.py | the parameter rows and the test rows, read from the specification |
| keys.py | pieces, estimates, rests, the test, the key check, key generation (in which parties and coordinator test the values they receive), CheckRecord and Load |
| signer.py | counts, the six steps of a party, and an honest coordinator |
| cheats.py | altered values, each with the test that must refuse it |

The code computes rests from their definition through the estimates and runs the key check one sample at a time.

## Caller responsibilities

The caller provides disks, locks and clocks. The caller of Open passes in the signer set, and if the caller has not supplied an approval check, Reveal refuses.

## Limitations

The code branches on secrets, has no countermeasures for timing or memory, and erases nothing. The guard of a run and the second copy of the signer set kept in a state are absent, as are the tests that read them. Both take effect only if a fault occurs, and neither alters any byte of output.
