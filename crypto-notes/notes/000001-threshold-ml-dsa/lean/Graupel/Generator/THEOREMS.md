# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`from_lwe`](Main.lean#L3) | [`Claim`](Statement.lean#L101) | On uniform secrets and vectors modulo a prime, step maps with arcs of width at least w look alike at inner products and at uniform residues, up to one decision-LWE advantage a row (one dimension less, ramp noise on w values, one sample a query) and a term for a zero secret. | 114 |
| [`split_ramp`](Proof/Ramp.lean#L70) |  | For L at least w, a ramp on w values that falls from or rises to a place, with direction and place drawn by a written rule, ends at a uniform place among L consecutive integers. | 15 |
| [`tableA_step0`](Witness/Maps.lean#L52) |  | Witness: the first step map of the design's block is a step map modulo 769 with arcs of at least 16 residues. | 31 |
| [`tableB_step1`](Witness/Maps.lean#L53) |  | Witness: the second step map of the design's block is a step map modulo 769 with arcs of at least 16 residues. | 31 |
| [`quarters_quarter`](Witness/Maps.lean#L54) |  | Witness: the map to quarters of the design's block is a step map modulo 769 with arcs of at least 16 residues. | 18 |
| [`at_sizes`](Witness/Maps.lean#L59) |  | At modulus 769, dimension 768, arcs of at least 16 residues, 60 rows and two orbits, the advantage in the generator's game is within 120/769^768 of the sum of 60 advantages against LWE in dimension 767 with ramp noise, and each solver asks for at most 2^75 samples if the distinguisher does. | 108 |

## Blocks

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`from_lwe`](Blocks/Main.lean#L4) | [`Claim`](Blocks/Statement.lean#L75) | With a uniform seed and fresh uniform public values, telling the generator's blocks from blocks at uniform residues reduces to decision LWE mod 769 in dimension 767 with ramp noise on 16 values, at 2,048 samples a block, a loss of 60 and an added 120/769^768. | 282 |
| [`search_wins`](Blocks/Witness/Control.lean#L132) |  | A search over all seeds on 16 blocks wins the game on blocks with an advantage of one half or more. | 141 |
