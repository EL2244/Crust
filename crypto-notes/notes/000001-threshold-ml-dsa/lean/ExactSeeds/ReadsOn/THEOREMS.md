# Theorems of this folder

Design or topic: Yedoma.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Main.lean#L4) | [`Step`](Statement.lean#L34) | The game on the whole protocol with a second hash for the last verifier is the design's game where the two hashes are one, and with a last verifier that reads on it is won, in the ordinary and in the strong form, with at most the design's chance plus the chance that the run ends with a commitment hash whose answer is short. | 4232 |
| [`lead`](Main.lean#L5) | [`Lead`](Statement.lean#L39) | Both bounds of ExactSeeds.Joined.whole_unforgeable hold for a last verifier that reads on, with this chance added. | 7554 |
| [`pins`](Main.lean#L6) | [`Pins`](Statement.lean#L55) | For each hash of the last verifier, the game is won only by an output that the games' verifier accepts at this hash, and the added chance is 0 if no string of 48 bytes has a short answer. | 4216 |
