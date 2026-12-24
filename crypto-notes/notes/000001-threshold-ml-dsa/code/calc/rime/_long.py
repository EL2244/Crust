"""The stored run of long_keys.py, and the value of p_c that the proofs on names take from it."""
from functools import cache
from math import floor, sqrt
from pathlib import Path
from statistics import fmean, variance

DATA = Path(__file__).resolve().parent / "_long_keys.txt"
TOP = 7.3  # deviations of |t0|^2 above its mean
LEVELS = (0, TOP / 2, TOP)
FIELDS = "attempts norm model deviation gap gap_deviation wider blind spread".split()


def parse(line):
    form, t, n, level, number, *values = line.split()
    return (form, int(t), int(n), float(level), int(number)), dict(zip(FIELDS, map(float, values)))


@cache
def stored():
    return dict(parse(line) for line in DATA.read_text().splitlines() if not line.startswith("#"))


def keys(row, x=TOP): return [v for k, v in stored().items() if k[:4] == (*row, round(x, 2))]
def mean(row, name, x=TOP): return fmean(v[name] for v in keys(row, x))
def error(row, name, x=TOP): return sqrt(variance(v[name] for v in keys(row, x)) / len(keys(row, x)))
def slope(row): return (mean(row, "model", TOP / 2) - mean(row, "model")) / (TOP / 2)


@cache
def between(only=None):
    """An upper 95% bound on the deviation of p_c between keys of one norm, in units of its fall for one deviation of the norm.
    The ratio is taken as common to all rows, unless one row is named, and the noise of each key's mean is known from its attempts."""
    rows = [(len(keys(r)) - 1, variance(v["model"] for v in keys(r)), fmean(v["deviation"] ** 2 / v["attempts"] for v in keys(r)), slope(r))
            for r in ([only] if only else {k[:3] for k in stored()})]
    free, low, high = sum(r[0] for r in rows), 0.0, 1.0
    point = free * (1 - 2 / (9 * free) - 1.645 * sqrt(2 / (9 * free))) ** 3  # the 5% point of a chi-square variable (Wilson and Hilferty)
    for _ in range(40):
        mid = (low + high) / 2
        low, high = (mid, high) if sum(n * s / (noise + (mid * b) ** 2) for n, s, noise, b in rows) > point else (low, mid)
    return high


def allowance(row, own=False):
    """The worst split of 7.3 deviations between the norm and all else, to first order."""
    return TOP * slope(row) * (sqrt(1 + between(row if own else None) ** 2) - 1)


def taken(row, own=False): return floor(1000 * (mean(row, "model") - 3 * error(row, "model") - allowance(row, own))) / 1000
