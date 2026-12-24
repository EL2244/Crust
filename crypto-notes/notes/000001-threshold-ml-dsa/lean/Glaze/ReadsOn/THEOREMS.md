# Theorems of this folder

Design or topic: Glaze.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Main.lean#L4) | [`Step`](Statement.lean#L20) | Each game that runs as Glaze's over ideal coins up to a short answer of H is won with at most the chance of a forgery plus (q + (128 K + 3) m + 4) / 2^425, for q classical calls, m moves and K attempts a block. | 1681 |
| [`lead`](Main.lean#L5) | [`Lead`](Statement.lean#L22) | The bound in print for the named dealer and the written sampler holds for each such game, with this term added. | 2854 |
| [`same`](Main.lean#L6) | [`Same`](Statement.lean#L25) | Restates the run: it has the chance that the design's bounds are about. | 1600 |

## Quantum

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Quantum/Main.lean#L5) | [`Step`](Quantum/Statement.lean#L16) | Glaze's game over ideal coins, written in three parts, has the model's chance, and each game that runs as it up to a short answer of H is won with at most this chance and the gain of a search at the rate 2^-425, with (128 K + 4) (M + 2) calls of the game for M moves. | 1902 |
| [`quantum`](Quantum/Main.lean#L6) | [`Unforgeable`](Quantum/Statement.lean#L20) | The two bounds of Glaze.Game.Quantum.unforgeable hold for each such game, with the gain of a quantum search at the rate 2^-425 added. | 3343 |
| [`step228`](Quantum/Main.lean#L7) | [`Step`](Quantum/Statement.lean#L36) | The same step with the argument at 228 bits. | 1902 |
| [`quantum228`](Quantum/Main.lean#L8) | [`Unforgeable`](Quantum/Statement.lean#L40) | The two bounds of Glaze.Game.At228.unforgeable hold for each such game, with the gain of a quantum search at the rate 2^-425 added. | 3343 |

## Summed

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](Summed/Main.lean#L6) | [`Step`](Summed/Statement.lean#L26) | Glaze's game on real messages, with G as an oracle, has the model's chance, and each game that runs as it up to a short answer of H is won with at most this chance and the gain of a search at the rate 2^-425, with k 2^(N + 2) + 2^17 Qa + (2^22 + 2^11) (l + 1) calls of the game for k deals, at most 2^72 attempts Qa and l moves. | 3576 |
| [`summed`](Summed/Main.lean#L7) | [`Summed`](Summed/Statement.lean#L30) | The bound of Glaze.Game.Quantum.closedSummed holds for each such game, with the gain of a quantum search at the rate 2^-425 added. | 6131 |
| [`marks`](Summed/Main.lean#L8) | [`Marks`](Summed/Statement.lean#L40) | Restates the place of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 1594 |
| [`step228`](Summed/Main.lean#L9) | [`Step`](Summed/Statement.lean#L54) | The same step with the argument at 228 bits. | 3576 |
| [`summed228`](Summed/Main.lean#L10) | [`Summed`](Summed/Statement.lean#L58) | The bound of Glaze.Game.Quantum.closedSummed_at228 holds for each such game, with the gain of a quantum search at the rate 2^-425 added. | 6131 |
| [`marks228`](Summed/Main.lean#L11) | [`Marks`](Summed/Statement.lean#L68) | Restates the place of H with the argument at 228 bits. | 1594 |
