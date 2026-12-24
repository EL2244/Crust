# Theorems of this folder

Design or topic: Ties from Rust to the models.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`digests_refine`](Main.lean#L5) | [`Digests`](Statement.lean#L69) | On strings under 2^61 bytes, and for mask on a value whose words lie below 3,329, the hashes context, release, announce, seed, table, batch and mask are cSHAKE256 under their labels. | 1235 |
| [`values_refine`](Main.lean#L6) | [`Values`](Statement.lean#L80) | For labels under 2^61 bytes, streams that hold enough candidates and at most 128 values in expand from a value whose words lie below 3,329, the hashes secret, wrap and expand read their values from cSHAKE256 by rejection. | 1321 |
| [`hashes_separate`](Main.lean#L7) | [`Separates`](Statement.lean#L92) | Distinct inputs of the ten hashes, with strings under 2^61 bytes and values read as residues, reach cSHAKE256 as distinct strings, but for the count of expand, which is not hashed; epochs are encoded injectively, and so are batches whose party and number of views lie under 2^64, and tables of one number of parties with thresholds under 256. | 132 |
