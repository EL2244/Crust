# Additive randomized encodings with no decoding error: code

These scripts compute the sizes in [the page on additive randomized encodings](../../../notes/zero-knowledge/additive-randomized-encodings.md) and run its encodings. Run one with `python3 NAME.py`. Its output is stored as `NAME.out`. Timings go to stderr, and `sh times.sh` collects the ones the page quotes into `times.out`.

## Running the encodings

Each script plays all the parties and forms the sum itself. Randomness comes from a seeded generator, so that runs repeat.

- `balance_two.py` runs the packed two-party balance test at both of its sizes.
- `balance_sum.py` runs the $k$-party sum test over tiny fields and at full size, where it also runs the three attacks of Proposition 11 on our test. For small cases it computes the exact distance of one step in the proof of the theorem on packing for many parties.
- `balance_many.py` runs the $k$-party product test over tiny fields and at full size. At full size it also runs two attacks of Proposition 11 on our test, forced acceptance and replay. It checks small cases of Theorem 10, Lemma 5 and Lemma 1(3) exhaustively.
- `packed_ole.py` runs packed oblivious linear evaluation (OLE) over $`\mathbb{F}_{2^{128}}`$, also with collisions forced. It computes the divergence of Lemma 2 exactly in small groups, and distances between full views at $q=5$. Its field arithmetic is in `gf256.py`.

## Sizes

In the outputs, $\sigma$ stands for a target distance of $2^{-\sigma}$, and computed distances are printed as their $\log_2$. The searches cover bounded ranges, so smaller parameters may exist.

`search.py` searches for parameters. It checks the distances of the two-party encodings and of Theorem 10 in exact rational arithmetic, and computes the rest in floating point. In its output `B` is bytes per party and `lq` is $\log_2q$.

| Lines | Meaning |
| --- | --- |
| `bitOT`, `OT`, `OLE`, `eq52` | Bit transfer, string transfer, OLE, and the two-party balance test, which compares two 52-bit values. The input length and $\sigma$ follow, then the basic (`plain`) and packed parameters. |
| `kparty` | Theorem 10, for the given $\sigma$ and $k$. `log1` is its bound 1 at $h=k-1$, and `log2` is its bound 3. |
| `ksum` | The sum test, with the same two bounds of the theorem on packing for many parties. |
| `shuffle` | The shares of Proposition 12. |
| `AG` | The constants of Corollary 9, which uses algebraic-geometry codes. |

`bounds.py` recomputes the bytes and distances of the page's tables from their parameters, in exact rational arithmetic. It also prints the other figures that the page computes: the budget of Theorem 7, the constants of Corollary 9, the randomness that the two-party test draws, the bias of bits reduced modulo a prime, the bounds on replay, the cost of a shuffle, and the elementary transfer of [Bitansky, Erabelli, Garg and Ishai](https://eprint.iacr.org/2025/1442).
