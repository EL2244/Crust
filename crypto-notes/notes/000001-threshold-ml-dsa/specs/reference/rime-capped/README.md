# Rime under two counts: Python reference

This folder contains a Python implementation of [the specification](../../rime-capped.md), with its vectors. It follows the specification's text. The coordinator of key generation and the checks that a party runs on values it receives there build on [Rime's reference](../../../code/rime/reference). The references for [any signer set](../rime-capped-any), [earned responses](../../../code/rime-earned/reference) and [Ogive](../../../code/ogive/reference) import its functions.

## Running

The code depends on the same packages as [Rime's reference](../../../code/rime/reference), which it imports.

    python3 demo.py      # a key and a signature at a small parameter set; OpenSSL verifies it
    python3 check.py     # each line of vectors/, from the stored seeds and choices, with controls that must fail

## Files

| File | Contents |
|-|-|
| capped.py | encodings, samplers, filters, admission, the accept test and the public values of a session |
| party.py | key generation, Recover, counts, the six steps of a party and honest coordinators |
| rows.py | the parameter sets, read from the tables of the specification |
| heavy.py | matrices of the ledger on which each of the six rows in turn decides a Reset, for the vectors here and in rime-capped-any |
| demo.py | a key and sessions at a short row until one signs |
| check.py | the lines of the vector files: whole runs, and single functions on all parameter sets (parts.txt); altered heads, replies and key-generation values, each with the test that must refuse it |

## Limitations

The code branches on secret values, makes no provision for timing or memory, and never erases anything. Handling disks, locks and clocks is left to the caller. Key generation does not write counts. A party given no counts creates them at zero. On disk this departs from (S1), under which only the run that certifies gid makes counts at zero, and a process that finds no head refuses steps 2 and 6. Reveal refuses unless the caller passes an approval check. Individual responses are tested by the coordinator only if its caller declares the links authentic. As in a test build, (V1) and Check of [the specification](../../rime-capped.md) also accept the test rows, and there is no switch to disable this.
