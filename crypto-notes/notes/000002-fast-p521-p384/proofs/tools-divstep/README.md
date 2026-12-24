# Searches for divsteps

These programs find the data that [`NistP/Inversion`](../NistP/Inversion) checks as part of the proofs about the constant-time inversion on P-384 and P-521 described in [this note](../../README.md) ([chapter 7](../../writeup/07-inversion.md)). The data consist of polygons bounding the step count (invariant polygons, modelled on the stable hulls of Bernstein and coauthors), slow inputs that show that a given number of steps is needed, and the sizes of the numbers after each batch of divsteps (a run on words that yields a matrix, which an update then applies to the full numbers). None of the programs is trusted: Lean checks what they find. The first lines of each file give its arguments.

| file | what it finds |
|---|---|
| [polygons.py](polygons.py) | invariant polygons for a periodic divstep rule, one whose kind of step repeats with the step number, such as the [half-delta rule](../../writeup/07-inversion.md#divsteps) (the counter starts at δ = 1/2; period one) or the [period-three rule](../../writeup/07-inversion.md#divsteps-with-public-signs), printed as Lean data (`CountData*.lean`) |
| [slow_inputs.py](slow_inputs.py) | inputs that need many steps, witnesses of [CountLower.lean](../NistP/Inversion/CountLower.lean) |
| [slow_pairs.cpp](slow_pairs.cpp), [slow_fixed.cpp](slow_fixed.cpp) | slow pairs (f, g), and slow inputs for a fixed modulus: further witnesses of CountLower.lean, and those of [CountSlow.lean](../NistP/Inversion/CountSlow.lean) |
| [tree_main.lean](tree_main.lean) | the backward search of [Tree.lean](../NistP/Inversion/Tree.lean) as a program, to choose its settings. This search confirms a number of steps: it follows the predecessors of the states that are unfinished after that many steps and finds that none leads back to an input |
| [sizes.py](sizes.py) | the tables of [SizeTables.lean](../NistP/Inversion/SizeTables.lean) and what they save (limbs by batch, products of words in the updates) |

The checkers in `NistP/Inversion` are Lean functions that check this data and are backed by soundness theorems. The three control runs below test them. After a build, they run in `proofs/`.

| command | what it tests |
|---|---|
| `lake lean tools-divstep/search_controls.lean` | the backward searches (Tree.lean, for compiled evaluation, and [Sweep.lean](../NistP/Inversion/Sweep.lean), for Lean's kernel) against all inputs at small sizes (Tree.lean alone), and against known counts and forged certificates (bounds on the reachable states made too tight, polygons with a false rate of shrinking per step) at full size |
| `lake env python3 tools-divstep/search_faults.py` | faults injected into the two backward searches, in Tree.lean and Sweep.lean, each of which has to break a proof |
| `lake env lean tools-divstep/size_controls.lean` | tables of sizes in which one entry, or one width in bits allotted to a number, is lowered; it prints how many of these tables the checker refuses |
