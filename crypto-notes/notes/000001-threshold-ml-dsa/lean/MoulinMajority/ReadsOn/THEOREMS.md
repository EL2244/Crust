# Theorems of this folder

Design or topic: Majority Moulin.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Main.lean#L4) | [`Step`](Statement.lean#L14) | Each game that runs as majority Moulin's up to a short answer of H is won with at most the chance of a forgery plus the gain of a search at the rate 2^-425, with 1,024 calls for each move, for classical and quantum adversaries. | 1806 |
| [`lead`](Main.lean#L5) | [`Lead`](Statement.lean#L17) | The bound from key-only forgery holds for each such game, with (n + 1,024 (M + 2)) / 2^425 added for n calls and M moves. | 2264 |
| [`quantum`](Main.lean#L6) | [`Quantum`](Statement.lean#L20) | The bound of MoulinMajority.unforgeable_quantum holds for each such game, with the gain of a quantum search at the rate 2^-425 added. | 2332 |
| [`marks`](Main.lean#L7) | [`Marks`](Statement.lean#L26) | Restates the place of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 103 |
