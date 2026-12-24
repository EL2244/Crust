# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`shut_claim`](Main.lean#L6) | [`ShutClaim`](Statement.lean#L82) | Under faults that each pair of lanes bears, a false returned value or a rejection leaves a usable lane whose multiplier is a unit over p, in an order that hybrids can follow (arithmetic alone). | 48 |
| [`release_claim`](Main.lean#L7) | [`ReleaseClaim`](Statement.lean#L93) | On a true pass a lane's term vanishes if its two routes agree mod p, and its multiplier is a unit over p if they do not. | 29 |
| [`empty_rows_claim`](Main.lean#L8) | [`EmptyRowsClaim`](Statement.lean#L102) | With empty rows, a lane whose share term, with any shift that a fault adds, is a unit over p has a multiplier that is a unit over p at every returned value and verdict. | 23 |
| [`digit_claim`](Main.lean#L9) | [`DigitClaim`](Statement.lean#L109) | Where the lower digits of the returned value are true, a lane's multiplier is fixed mod 1 by the true value and the digit that names its matrix. | 22 |
| [`single_lane_fails`](Main.lean#L10) | [`SingleLaneFails`](Statement.lean#L116) | With one lane for a digit, any mismatch of the routes that leaves the rows alive lets a false value clear that lane. | 21 |
