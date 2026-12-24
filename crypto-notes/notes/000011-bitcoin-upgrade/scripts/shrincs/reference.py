"""Loads SHRINCS 0.2.0: the reference code from the checkout named by SHRINCS_BIP, or else shrincs.py."""

import os
import re
import sys
from pathlib import Path
from types import ModuleType

DISABLED = b"SHRINCS disabled"  # our example of a fixed, nonzero root that closes one mode


def source():
    if "SHRINCS_BIP" in os.environ:
        return Path(os.environ["SHRINCS_BIP"], "impl", "shrincs.py").read_text()
    return Path(__file__).with_name("shrincs.py").read_text()


def load(text=None, **constants):
    """A fresh copy, so that changes to a signer never reach the verifier. Constants may be overridden."""
    text = text or source()
    for name, value in constants.items():
        text, n = re.subn(rf"(?m)^{name} +=.*$", f"{name} = {value}", text)
        assert n == 1
    module = sys.modules["shrincs"] = ModuleType("shrincs")
    exec(text, module.__dict__)
    return module


def words(data, size=16):
    """Split a byte string into hash values, or into pieces of another size."""
    return [data[i : i + size] for i in range(0, len(data), size)]
