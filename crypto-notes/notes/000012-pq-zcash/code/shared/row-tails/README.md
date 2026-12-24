# Errors and sizes of proof tails

The proofs of [the recursive design](../../../notes/systems/recursive-design.md) reduce a circuit to one linear claim on the committed witness, and their *tail* proves that claim. These Python programs evaluate the tails of [the page on one word per symbol](../../../notes/short-proofs/folded-row-per-level.md), where a word has 64 bits. The first two read parameter sets on standard input, one `NAME SHAPE` per line, as in [that page's `shapes.txt`](../../short-proofs/folded-row-per-level/shapes.txt). The top of `tail_rounds.py` gives the order of the fields.

- `tail_rounds.py` computes each round's error bound in exact arithmetic, for one proof with ideal challenges and hashes, against a classical attacker. Its header names the theorems behind the bounds.
- `wire.py` gives a proof's decoded length, the distribution of its encoded length, and the probability that this exceeds the padded length. It needs NumPy.
- `identities.py` checks the identities of the page's step H for an honest prover, over the proof's own fields of $2^{64}$ and $2^{192}$ elements (`identities.out`).
- `tails.py` searches for the shortest shape within a time budget, estimating time by a linear model.
- `unit-costs/` measures that model's unit costs on [the recursive design's prover](../recursive-proof): a coded word, a nonce, a block and a masked column. Run `RUSTFLAGS="-C target-cpu=native" cargo run --release` there. On one core of a Xeon Platinum 8375C the first three are 3.1 ns, 7.3 ns and 34 µs, and masking a column costs as much as 60 more words in it ([`unit-costs.out`](unit-costs/unit-costs.out)). `tails.py` takes these values.

## A search

`tails.out` is the output of

    python3 tails.py p:3968:KN6:KK6 ms=320 grp=1 codec=1 tag=1 acc=1 two=350

| Argument | Meaning |
|-|-|
| `p:3968` | An uploaded payment proof, for a circuit of at least 3,968 hash calls |
| `KN6`, `KK6` | The page's tails HL and HH (`KA` is HA), folding 6 row bits at the first level |
| `ms=320` | The model's proving time in milliseconds. The search also tries 0.8 and 1.25 times that |
| `codec`, `grp`, `tag`, `acc` | The compact encoding, by Lemmas L1 to L4 of [the page on encodings](../../../notes/short-proofs/proof-codecs-split-merge.md) in that order |
| `two=350` | The calls that a merge needs beside those for checking two such proofs, which must fit the same circuit |

Each line gives the time, the bytes, the verifier's hash calls, the circuit's calls and the shape, or `None` if no shape meets the time. Folds are sized at the Johnson radius, or with `src=3` by the cube-root bound, which has a proof of a few lines but costs more bytes. The header of `tails.py` lists the other options.
