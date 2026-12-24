# Figures

For each figure of the note's README, `draw.py` writes two files, `NAME.png` and `NAME-dark.png`. It also prints every label that is too small,
clipped or overlapping. The security levels are taken from the scripts in `../faest-v3-security/python/bounds`, and the measured values from
`../potluck/tex/numbers.tex`.

    python3 draw.py          # all figures
    python3 draw.py order    # one figure

The script requires Python 3.11 to 3.13, the packages `playwright`, `pillow`, `numpy` and `mpmath` at the versions in
[requirements.txt](../requirements.txt), Chromium (`python3 -m playwright install chromium`), and the fonts
[Inter 4.1](https://github.com/rsms/inter/releases/tag/v4.1) and [Source Serif 4.005](https://github.com/adobe-fonts/source-serif/releases/tag/4.005R).
Other versions of the fonts or of Chromium give the same figures with different bytes.
