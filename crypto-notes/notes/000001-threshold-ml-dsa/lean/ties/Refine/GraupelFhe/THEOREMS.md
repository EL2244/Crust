# Theorems of this folder

Design or topic: Ties from Rust to the models.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`refines`](Main.lean#L6) | [`Claim`](Statement.lean#L91) | In the build with no features, the calls of opening::Ring but for plain and from_plain (not the circuit's steps under the opening key, among them the inner products that form the statistic and the reject bit, and none of the arithmetic under the evaluation key), the lock products on a lock that holds its table and the nonce read-out return the model's values with no panic on words that hold values of the model and within the caps of the statement (at most 15,360 coefficients of an element, 1 to 128 terms in a combination, at most 64 rows and 8 keys in a matrix, integers below 2^62 in size, denominators below 2^63 that are prime to Q), and values read as fractions lie at most seven units of 2^-128 below the exact ones modulo 1. | 7093 |
| [`engine_is_evaluator`](Main.lean#L8) | [`Assembles`](Statement/Engine.lean#L73) | For each circuit whose calls return words in range on every table, with bounds, digest and nonce ciphertexts read from the block alone, the engine assembled with a lock that holds the table computes the evaluator that the circuit defines; the circuit and the loading of the lock are not translated, and that this evaluator is correct and its digest resists collisions stays assumed. | 5954 |
| [`held`](Witness.lean#L11) | [`Held`](Witness.lean#L8) | Each value of the model has words that hold it, and each table has a lock. | 2107 |
| [`returns`](Witness.lean#L26) |  | Some circuit returns. | 268 |
