# The masked seal in detail

These files go with [the page of the same name](../../../notes/recursion/masked-wallet-aggregation-layouts.md). [formats.md](formats.md) lists the parameters of all 19 formats, and [`lemma-check/`](lemma-check/) holds the mechanical check of Section S5.

`figures.py` computes three figures:

- the worked example of Section S3;
- the bits of the sampled levels under the exact form of Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056);
- the largest number of transcript steps in a seal, which Section S6 uses.

Run it with `python3 figures.py`. It uses floating point, and its output is in `figures.out`. It reads the parameters from `levels.out` in [the main page's folder](../masked-wallet-aggregation/README.md), which also holds this page's other scripts.
