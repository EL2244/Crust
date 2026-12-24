# Theorems of this folder

Design or topic: Ties from Rust to the models.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`refines`](Main.lean#L4) | [`Claim`](Statement.lean#L105) | With num-bigint read as the integers, the crate gauss builds its tables for all variances that fit (the model's alias table is a default table if the loop that builds it fails, and a lemma of the proof, not the claim, shows that it does not fail at these variances), draws on all inputs of the right lengths with no panic, and at 5 and 6 polynomials gives the model's values and flag. | 2806 |
| [`witness`](Witness.lean#L39) |  | One run of the code gives a good draw and one gives a failed draw. | 2413 |
| [`tableEnds`](Ends.lean#L12) | [`Ends`](Ends.lean#L9) | At each variance that the crate takes, the loop that forms the model's alias table gives this table, so the default table plays no part. | 90 |
| [`integers`](Witness.lean#L58) |  | The models of num-bigint's calls give the values that a test of the crate finds in Rust, on signs and edges. | 12 |
