# Bounds on keyed and plain hash calls

`bits.py` evaluates classical bounds quoted in [the page on hash modes](../../../notes/systems/hash-modes.md): the parameter sets of the flat design (rows 1 and 2), each with ideal oracles and on the BLAKE2b chain; one proof of the recursive design (rows 5 and 6), on keyed and on plain calls; and the oracle terms of the AES proof signature on suite P (row 8).

Run `python3 bits.py` in this folder; `bits.out` is its output. Each pair is the base-2 logarithm of the work at which a bound reaches 1/2 and 2^-20. Round errors and sizes are inputs, taken from the pages named in the comments. Row 2 imports `../../shared/flat-counts`.
