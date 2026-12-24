# Figures for the proofs in the privacy game

These scripts go with [the proofs in the privacy game](../../../notes/zero-knowledge/privacy-game-proofs.md) and [the game's own page](../../../notes/zero-knowledge/privacy-game.md). Run each with Python 3 from this folder, as `python3 NAME.py`. Its stored output is `NAME.out`.

| Script | What it computes |
|-|-|
| `bounds.py` | The counters $Q$ and $Z$ of the Lean theorems `counted`, from their definitions in Lean and from the formulas in Part IV. It then evaluates Lean's bounds and those of Theorems R, W, R1 and R3 at one set of sizes and at more moves and queries, their last terms for a later reader, and the collision terms of Theorems R2 and J |
| `prime_bounds.py` | The same bound for the four models of [the prime design](../../../notes/systems/prime-lean-checks.md), at several numbers of queries and instructions |
| `sizes.py` | The bytes that memos and padding take, the limits that they set on a payment, and the size of a decade of chain. It reads the logged design's bundle sizes from [that design's table](../../systems/logged-design/bytes/tables.out) |
