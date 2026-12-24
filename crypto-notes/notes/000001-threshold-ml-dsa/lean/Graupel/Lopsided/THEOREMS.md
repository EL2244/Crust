# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`rejection`](Main.lean#L5) | [`AbstractClaim`](Statement.lean#L42) | The rejection theorem for abstract tests on Graupel's source (20,480 coordinates, at most seven attempts a block, a classical environment of unbounded power) holds for shifts of norm at most 0.04681, a window that ends at 9.15 times the shift or later and rates of at most 0.6252, at narrower tolerances than those for a stock key, with the factors 1 + 30291/2^72 for a block and 1 + 10117/2^74 for an attempt at order 450 and an added 78925/2^213 for a block. | 203 |
| [`full_count`](Main.lean#L6) | [`FullCount`](Statement.lean#L53) | Up to 2^60 attempts the factor of Graupel.Lopsided.rejection is at most 2^0.026 and its added term at most 2^-136.7. | 10 |
| [`fit`](Main.lean#L7) | [`FitClaim`](Statement.lean#L122) | On uniform residues and values in the clear, the rejection test with the key test at 4,042, the window 4 to 26 and the constant 2,844,651,925 meets the tolerances of Graupel.Lopsided.rejection for each integer key that passes and each covered challenge, the bound passes to the game on attempts, the simulator's rates lie in [0.5, 0.625138], and the rounding error of Γ (width 2, cut at 27) may be replaced by a Gaussian vector at the factor 2^0.0001; the adversary is classical and sees no commitment, the simulator takes its tables as advice, and no claim is on forgery or on the evaluator. | 660 |
| [`controls`](Main.lean#L8) | [`Controls`](Statement.lean#L133) | Witness and control: a key with one coefficient other than zero passes the test at 4,042 and has a covered challenge with a shift other than zero at each Γ of the dealer, and the tolerances fail at the zero nonce if the shift is left out. | 509 |
