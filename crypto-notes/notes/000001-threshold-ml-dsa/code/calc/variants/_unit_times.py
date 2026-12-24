"""Measured times of units of work, in seconds, by the names of code/experiments/unit-times/runs.txt: the medians of nine runs on one core."""
from pathlib import Path

REPORT = Path(__file__).resolve().parent / "../../experiments/unit-times/runs.txt"
TIME = {line.split()[0]: float(line.split()[1]) * 1e-9 for line in REPORT.read_text().splitlines() if not line.startswith("#")}
BLOCK = 136  # bytes of SHAKE256, cSHAKE256 or KMAC256 for one permutation


def rate(name):
    """Bytes a second of a stream."""
    return (1 if "aes" in name else BLOCK) / TIME[name]
