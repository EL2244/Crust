# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Main.lean#L4) | [`Step`](Statement.lean#L17) | Each run that agrees with the model's up to a short answer of H is won with at most the model's chance of forgery and (qH + 1,792 M + 4) / 2^425, for qH oracle calls and M messages. | 1421 |
| [`lead`](Main.lean#L5) | [`Lead`](Statement.lean#L20) | The bound of Graupel.from_lwe_and_lattices holds for each such run, with that term added. | 4360 |
| [`quantum`](Main.lean#L6) | [`Quantum`](Statement.lean#L34) | The model's run, written as a game, has the model's chance of forgery, and the bound of Graupel.quantum_from_lwe_and_lattices holds for each game that runs as it up to a short answer of H, with the gain of a quantum search at the rate 2^-425 added. | 4452 |
| [`marks`](Main.lean#L7) | [`Marks`](Statement.lean#L43) | Restates the place of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 306 |
