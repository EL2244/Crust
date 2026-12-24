# Theorems of this folder

Design or topic: Nilas, Glaze and Pingo at ML-DSA-87.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## ReadsOn

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](ReadsOn/Main.lean#L6) | [`Step`](ReadsOn/Statement.lean#L16) | At ML-DSA-87: Each run that agrees with the game of Nilas up to a short answer of H is won with at most the game's chance plus N / 2^331, where N is the count of all calls in Nilas.Bound. | 679 |
| [`lead`](ReadsOn/Main.lean#L7) | [`Lead`](ReadsOn/Statement.lean#L20) | At ML-DSA-87: The bound of Ml87.atRows plus N / 2^331, with N at most 2^128 calls in all, holds for each run that agrees with the game up to a short answer of H. | 1262 |
| [`verified`](ReadsOn/Main.lean#L8) | [`Verified`](ReadsOn/Statement.lean#L25) | At ML-DSA-87: The bound of Ml87.atRows plus N / 2^331, with N at most 2^128 calls in all, holds for each run that agrees up to a short answer of H with the game that has the whole verifier. | 1262 |
| [`quantum`](ReadsOn/Main.lean#L9) | [`Quantum`](ReadsOn/Statement.lean#L36) | At ML-DSA-87: The game of Nilas, written in three parts, has the model's chance, each game that runs as it up to a short answer of H is won with at most this chance and the gain of a search at the rate 2^-331 with the game's own calls as Nilas.BoundRules counts them, and the bound of Ml87.atRowsQuantum plus this gain holds for each such game. | 1541 |
| [`marks`](ReadsOn/Main.lean#L10) | [`Marks`](ReadsOn/Statement.lean#L47) | At ML-DSA-87: Restates the place of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 108 |
