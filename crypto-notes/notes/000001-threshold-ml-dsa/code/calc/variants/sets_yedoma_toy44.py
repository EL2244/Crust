"""The toy of sets_yedoma_toy.py on ML-DSA-44.

Run: python3 sets_yedoma_toy44.py        (about ten minutes)
"""
from pathlib import Path

import _sets_yedoma_group  # noqa: F401

exec((Path(__file__).resolve().parent / "sets_yedoma_toy.py").read_text(), {"SET": 44, "__name__": "__main__"})
