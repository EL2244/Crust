# Reference implementation of Glaze with single-sample commitments

The Python code in this folder implements sections 2 to 5, Check in section 6, and section 7 of [the specification](../../../../specs/glaze-lasting-samples.md). It follows the specification's text, and it regenerates every file in [vectors](../vectors) line by line. Setup runs on the same insecure engine the tests use.

## Usage

Every script takes a single vector file and regenerates the lines in it:

| Command | Vector files | Notes |
|-|-|-|
| `python3 check.py FILE` | arithmetic.txt, samples.txt | |
| `python3 stores.py FILE` | setup.txt | on the insecure engine of the tests |
| `python3 score.py FILE` | relation.txt | the inputs of both blocks are taken as given |

## Dependencies

- The reference program [for the lasting engine key](../../lasting/reference) supplies hashing, sampling and the setup rounds.
- [sampled.py](sampled.py), in this folder, implements step 6 and the store. [sessions.py](sessions.py) is the base of two other programs. The one for the lasting key gets the engine's steps from it, and the one [for the signer](../../lasting-levers/reference) gets Check and dealt stores. Check is exercised only by the signer's vectors.
- [The glaze-joined program](../../joined/reference) supplies the draws a party makes for itself and the insecure engine, which follows the code. Inside those draws it follows the crates wherever Glaze leaves the byte order to the build.

Dealt stores follow src/deal.rs. For keys, small forms and seeds, the model is the crate's tests.

## Limitations

- The code implements the steps of honest parties only and does not run in constant time.
- Setup leaves out the checks named in the limitations of [the reference program for the lasting engine key](../../lasting/reference/README.md#limitations).
- None of the vectors exercises the lattice engine or its reference string, a second squared ciphertext, or a second setup group.
