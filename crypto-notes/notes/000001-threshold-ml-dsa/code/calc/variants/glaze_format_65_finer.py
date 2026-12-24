#!/usr/bin/env python3
"""The format share and the hint share of Glaze on the seven rows for ML-DSA-65 in Tables 3b and 3e of proofs/glaze.md, by the simulation of glaze_format.py.
Run: python3 glaze_format_65_finer.py [KEYS ATTEMPTS]   (from code/calc/variants; needs numpy and numba; about six minutes on four cores)

The controls run on the two rows of 17 of 25. With cells of 11 bits and 7 signers, cells centred for no signer move the sum by less than one deviation of the
noise, so that control lowers the share at 5 of 7 to 0.74 only.
"""
import os

os.environ["GLAZE_SET"] = "65 finer"
from glaze_format import main

if __name__ == "__main__":
    main(40, 100)
