# Sources of the figures

A file ending in `.fig.mjs` draws one figure in two versions, for light pages and for dark pages. Text and mathematics are converted to outlines, from the font [Inter](https://github.com/rsms/inter) 4.0 and from [MathJax](https://github.com/mathjax/MathJax-src) 3.2.2 with its TeX fonts.

    npm ci             # needs Node 22.12 or newer and the font Inter (Debian: fonts-inter, or set INTER_DIR)
    node build.mjs     # writes ../NAME.svg and ../NAME-dark.svg

After a change of measurements or tables, [pages.sh](../../code/tools/pages.sh) with the word `figures` makes all generated pages, the map and the figures again, in order.

The data folder contains the values plotted in the figures. Its scripts (atlas.mjs, calc.py, front.py, planes-small.py, rime-frontier.py and work.py) regenerate these values from the map, the benchmarks and the outputs of code/calc. preparers.mjs writes the table of circuits and engines in the tour from them. Running `python3 index.py` produces the lists on [the page above](../README.md).

## Colours

The colours mean the same in all figures:

- orange, a secret that one party holds;
- blue, something shared;
- magenta, something encrypted;
- green, something public.

Families of designs are coloured by how they handle the rejection test (locally, in secret or in public). Amber is for designs that skip the test and put a limit on key lifetime, and slate for standard signers.

A published design is outlined and a classical one dashed. Obstacles are labelled with a numbered dark disc.
