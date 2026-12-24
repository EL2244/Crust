#!/usr/bin/env python3
"""The format share and the hint share of Glaze on the twelve rows for ML-DSA-87 in Tables 3b and 3e of proofs/glaze.md, by the simulation of glaze_format.py.
Run: python3 glaze_format_87.py [KEYS ATTEMPTS]   (from code/calc/variants; needs numpy and numba; about twelve minutes on four cores)
"""
import os

os.environ["GLAZE_SET"] = "87"
from glaze_format import main

if __name__ == "__main__":
    main(40, 100)
