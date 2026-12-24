# The validator of the supply reduction, run on real blocks

These programs go with [the supply reduction](../../../notes/systems/lean-supply-reduction.md). `Validate.lean` runs its validator on a chain file. `ColumnTests.lean` counts the field products of the two tests that the validator lends to the finder.

`finder_cost.py` evaluates the counts in the proof of Proposition 3, which turns the collision finder into an algorithm. It reads the 105 shapes of block proof from the validator's source, and chooses the parameters of the list decoder for each. It also gives the counts for [the companion theorem](../../../notes/systems/lean-validator-trust.md), whose finder needs no list decoding. Run `python3 finder_cost.py`.

`finder.sh` carries out part of the finder on an honest wallet proof. A run takes about ten minutes with `J=8` processes. `rewind.py` starts the prover again from its first round query, repeatedly, until the reruns have between them opened each place of the first run. `Decode.lean` tests the columns and decodes the rows, then searches them for the hash calls of the spent notes. It leaves wrong columns uncorrected and consults no block proof. The test of a column is the validator's own, and the decoding is written afresh from the statement's definitions, with the native product.

    bash finder.sh          # writes finder.out

`Validate.lean` and `ColumnTests.lean` are built and run by [the scripts for the companion validator](../lean-validator-trust/). This validator's verdicts are the lines marked `supply` in the outputs there (`chains.out`, `busy.out`, `shapes.out`, `spoiled.out`, `salted.out` and `times.out`), and the counts of field products are the last three lines of `limits.out`.
