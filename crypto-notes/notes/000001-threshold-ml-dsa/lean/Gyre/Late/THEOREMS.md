# Theorems of this folder

Design or topic: Majority Gyre, Gyre on a log.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`settles`](Main.lean#L12) | [`Settles`](Statement/Claims.lean#L51) | In the late game (random-oracle digests in a format that meets the game's laws; ideal tags, signatures, honest points and pads; static corruption below T/2; distinct nonces; at most 128 parties), a forger gives online-game forgers, one per key generation, up to its gain in the game of hash chains, with no count of oracle calls. | 1035 |
| [`signs`](Witness/Signs.lean#L82) |  | Witness: for each key, with T to T + f honest parties, long enough dealings and a table with challenges 1 and unequal digests for the two tasks' lists, in some run of the late game each honest party stores that key and releases its own points of the three openings of an attempt whose signature the stock verifier accepts; the run built hands in the true sums and asks for no parts, the claim does not tie the stored shares to the key's secret, and on the one table shown most digests collide, so that false openings pass there before the message. | 826 |
| [`plain_typed`](Witness/Signs.lean#L204) |  | Witness: the hash format of the party with typed inputs draws nothing and has a table whose challenges are all 1 and on which lists of key generation and of signing get unequal digests (most digests of the table built are 0). | 162 |
| [`format_ok`](Witness/Signs.lean#L214) |  | Witness: the format of the typed party meets the laws of the late game, with 3 calls for a datum and (N + 1)^2 + 2 names in an input. | 168 |
