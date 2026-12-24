# earned-check-share

This program estimates what fraction of draws pass the key check of a fixed set in [rime-earned](../../rime-earned), working from part of the sample that check uses. Because the full check runs for [between half an hour and four hours](../../../proofs/rime-earned.md#7-what-dropped-rules-give-away-and-measured-costs) per draw, the program restricts its reading to 2^17 pairs and the *bulk levels*, defined as the levels whose count, scaled to this sample, is at least 300. At the bulk levels the counts are held to their shares without slack; no constraint applies at the other levels, and the last count stays at 0. Details are in [section 7 of the proof](../../../proofs/rime-earned.md#7-what-dropped-rules-give-away-and-measured-costs) and [section 4 of the specification](../../../specs/rime-earned.md#4-nonces-challenges-and-the-test).

## Running

Run it from the `code` directory:

```
cargo run --release -p earned-check-share -- ROW DRAWS [BITS]
```

ROW is 1, 2, 9 or 10. The sample contains 2^BITS pairs. At 17 bits a single draw runs in two to four seconds on one core. With 0 bits, the program applies only the norm test and reports the fraction of draws that pass it. Reports from our runs are in [runs.txt](runs.txt).

`cargo test -p earned-check-share` compares the norms and hits with the test vectors of rime-earned, and it also repeats two short runs.

## Implementation

Because the crate does not expose its hits, `src/main.rs` builds the files of rime-earned for pieces, pairs, hits and the verdict a second time, by path. Draw number d is the first draw on a seed containing d. The control holds each bulk level to the count of the level five higher.

## Limitations

The estimate says nothing about the levels above the bulk levels. Within the bulk levels, any count n of the short sample is 300 or more and spreads by about the root of n, which is at most 6% of the count. The full sample is at least 760 times the size of the short one, and there the corresponding spread is under 0.3%.
