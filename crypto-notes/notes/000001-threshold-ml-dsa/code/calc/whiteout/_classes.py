"""Whiteout's parameter sets and classes, and the divergence of the sampler at a variance."""
import importlib.util
import os

spec = importlib.util.spec_from_file_location("sampler", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "rime", "sampler.py"))
sampler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sampler)

SETS = {"Wide": (124000, 24500, 8, 5900000, 157), "Narrow": (117000, 22000, 8, 4900000, 132),
        "Frugal": (117000, 22000, 64, 270000, 132)}


def hide(s1, s2, k):
    dropped = max(b for b in range(13) if 100 * k * (4**b // 12) <= 2 * s2 * s2)
    return (s1 * s1 - 49 * 64**2) // k, (s2 * s2 - 49 * 8**2) // k - 4**dropped // 12


def divergence(v):
    return sampler.line(str(v))[0]
