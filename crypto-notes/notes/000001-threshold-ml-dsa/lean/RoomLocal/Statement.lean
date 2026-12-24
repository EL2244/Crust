import RoomLocal.Statement.Signer
import RoomLocal.Statement.Lift
/-! # Local tests on finer cells: the ramp and the all-live signer

Both signers run under a verifier with hints of three bits on 64 cells, which is not the verifier of FIPS 204. These files hold two lemmas for these signers.
* `Signer`: the lemma on the good matrix, the key check, the accept test, the eight challenge inputs and the responses modulo `2²⁰ - 3`.
* `Lift`: the lift from a hidden sum on the grid to ML-DSA-65's own MLWE, and its loss at the width 6.

The folder `Tables` holds the 23 rows with their tables.

*Left out.* Games of forgery, so no claim here bounds a forger. A step to MLWE for the eleven rows at the width 2.7; the lift serves the nine rows at the
width 6 and is void at 2.7. The strings, the labels, the byte that names the format, the pick among the eight inputs, the pads on cells, the expansion of masks,
Combine, correctness, stock pieces, the rate at
which keys pass their check, bounded integers and constant time. The claims are on exact draws and uniform masks and coins. The masks of one label are taken apart from all else and for a fixed set of
earlier responders, the shift of the cells is fixed apart from the image, and `ô` is any vector. An order of responders that is chosen as the responses show
follows by an induction that is not stated here. -/
