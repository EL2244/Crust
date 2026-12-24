# Figures

Python scripts draw the figures of [this note](../README.md) on fast constant-time P-384 and P-521; running `src/NAME.py` produces `NAME.svg` and `NAME.png`. The script computes the geometry, or else reads the data for the drawing from `../bench/`, `../map/`, `../code/small/`, `../proofs/`, `../writeup/arguments/`, `src/experiments/` or `src/data/`.

```
cd src && python3 02-line.py          # writes ../02-line.svg and .png, prints a layout check
cd src && LOOK=1 python3 02-line.py   # also prints a coarse picture in characters
```

Regenerated SVG files match the stored ones byte for byte. The bytes of a PNG file depend on the browser and the fonts. [REQUIREMENTS.md](../REQUIREMENTS.md#figures) gives the browser and the fonts with their versions, and [requirements.txt](../requirements.txt) the Python packages.

Three of the figures are built from measurements taken by programs in `src/experiments/`. They show [loop timings versus code size](src/experiments/decode/README.md) (`11-decode`), [interleaved timing of a build and a copy of itself](src/experiments/null-race/README.md) (`12-null`) and [the steps from AWS-LC](src/experiments/waterfall/README.md) to the [C implementation](../code/small/C.md) (`E-waterfall`). The summaries written by the first two of these programs are the files in `src/data/`.
