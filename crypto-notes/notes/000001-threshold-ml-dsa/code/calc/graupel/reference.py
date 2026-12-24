"""The second program of graupel/core/reference against the vectors: each line, then the planted changes.

Run: python3 reference.py   (about six minutes on four cores)
"""
import runpy
import sys
from pathlib import Path

import mpmath  # noqa: F401 (the program needs both)
import numpy  # noqa: F401

PROGRAM = Path(__file__).resolve().parents[2] / "graupel/core/reference"
sys.path.insert(0, str(PROGRAM))
sys.argv = ["all.py"]
runpy.run_path(str(PROGRAM / "all.py"), run_name="__main__")
