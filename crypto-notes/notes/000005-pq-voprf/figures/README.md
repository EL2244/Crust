# Figures

`draw.py` renders the figures on [the front page](../README.md) in light and dark versions. It calculates the small examples directly and reads the sizes of keys and messages from `params/suites.json`. Sizes for other schemes come from `params/recorded.json`.

```sh
python3 draw.py            # all figures
python3 draw.py digits     # one figure
```

It needs playwright and Pillow as listed in [requirements.txt](../requirements.txt), Chromium (`playwright install chromium`), and the fonts Inter and Source Serif 4.
