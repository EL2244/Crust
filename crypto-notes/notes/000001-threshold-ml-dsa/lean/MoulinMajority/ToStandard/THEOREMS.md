# Theorems of this folder

Design or topic: Majority Moulin.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`forger_calls`](Main.lean#L5) | [`ForgerCalls`](Statement.lean#L22) | Around a classical adversary with n oracle calls and M other moves, the key-only forger, plain or over the light simulator, calls H at most n + 4,522 (M + 2) times. | 2087 |
| [`unforgeable`](Main.lean#L6) | [`Unforgeable`](Statement.lean#L24) | Under the premises of MoulinMajority.unforgeable (ideal channels among them), a classical forgery on any unsigned string is bounded for each key, at power 511/512 with the same further terms, by EUF-CMA of FIPS 204's key generation and Algorithms 2 and 3 on bytes (bounded loops, hedged signer, random H and G) under the standard's public key, by a forger that asks for 2^38 signatures and solves linear inequalities, plus the loss of that step at n + 4,522 (M + 2) calls; work is not counted. | 3029 |
| [`in_numbers`](Main.lean#L7) | [`InNumbers`](Statement.lean#L30) | In the same setting at 2^128 calls, 2^90 moves and 2^64 attempts, a forgery has chance at most 2^-329 for each run, plus 2^-256 once, plus for each started key generation 2^-126 plus 1.07 times the power 511/512 of forgery against the standard's Algorithms 2 and 3 by a forger with at most 2^128 + 2^103 calls and 2^38 requests; work is not counted. | 3010 |
