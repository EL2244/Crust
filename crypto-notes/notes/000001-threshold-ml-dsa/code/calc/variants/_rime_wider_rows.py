"""Rows for rime_wider_inputs.py, and the values that a party forms from its row (proofs/rime-wider.md, Table A).

Variances of pieces and noises are in squared grid steps. A holder set or group is a tuple of party numbers. "sets" is None for all sets of N - T + 1 parties.
"beta" holds the weights of a rest for triples, or None if a rest subtracts the mean of the pieces given the own estimates.
"""
import importlib
import re
import sys
from itertools import combinations
from math import ceil, comb, lcm, sqrt
from types import SimpleNamespace
import numpy as np
from scipy.special import ndtr
from _masked_parties import HERE, BITS, H, Q, V0, WEIGHT, cache, le
sys.path.append(str(HERE.parents[1] / "rime/reference"))
core, SIZES = importlib.import_module("core"), SimpleNamespace(n1=1280, n2=1536)      # Rime's reference program, for Sample and Rime's key check
def ratio(v): return float(v).as_integer_ratio()

RHO = dict(ramp=(7.04, 1.403), groups=(7.2, 1.475))
FOUR = tuple(int(x, 16) for x in re.findall(r"0x[0-9a-f]+", (HERE.parents[1] / "rime-wider/src/tables.rs").read_text().split("FOUR_7_10")[1].split("];")[0]))
MATCHED = ("matched", 207, 5000, 20, 4, 10)      # B as a fraction, cells in a unit, and the counts of honest signers for which the table is certified
PV = sum(2**(31 + 28 * u) for u in range(4))
def every(N, s): return tuple(combinations(range(1, N + 1), s))
def units(kind, v): return tuple(ceil(v * x * x * 4**(10 * (kind == "ramp"))) for x in RHO[kind])


def drawn(N, s, count, word):
    g = np.random.default_rng(list(H("list", word, n=32)))
    return tuple(tuple(sorted((g.choice(N, s, replace=False) + 1).tolist())) for _ in range(count))


def row(kind, T, N, f, piece, classes, V, K, test, sets=None, beta=None):
    return dict(kind=kind, T=T, N=N, f=f, piece=piece, classes=tuple(classes), V=V, K=K, test=test, sets=sets, beta=beta, bare=False, prf=False, named=False)


def own(B, ln_m): return ("own", B, 1000, ln_m)      # B and ln M in thousandths
def freeze(r): return tuple(r.items())
def grid(r): return 10 * (r["kind"] == "ramp")
def holders(r): return r["sets"] or every(r["N"], r["N"] - r["T"] + 1)
def scale(r): return lcm(*range(1, min(r["N"] - r["T"] + 1, r["T"]) + 1))
def hid(r): return ceil(sqrt(r["T"] * r["V"] + r["T"] * 4**(23 - BITS) / 12))
def draws(r): return [(G, var, n) for groups, var in r["classes"] for n, G in enumerate(groups)]      # in the order of the one list, each with its index in its class


def sums(r, G, u): return set(G) - {r["N"] + 1} <= set(u)      # the estimate of G sums each piece whose index set misses G
def precision(r, part, repeats): return counted(freeze(r), part, repeats)


@cache
def counted(fr, part, repeats):
    """The left side of Lemma 1(c)."""
    r = dict(fr)
    total = RHO["groups"][part]**2 / r["piece"][part]
    for groups, var in r["classes"]:
        groups = groups if repeats else set(groups)
        miss = np.array([[i not in G for i in range(1, r["N"] + 1)] for G in groups])
        total += max(miss[:, np.array(C, int) - 1].all(1).sum() for C in every(r["N"], r["T"] - 1)) * RHO["groups"][part]**2 / var[part]
    return total


@cache
def listing(fr, short=False):
    """Over all sets of f parties, or at one set if each holder set stands once or short is set: the least variance of the hidden sum in each part, in units of rho^2, the least number of hidden pieces of a pair, and the largest Lambda_emb."""
    r = dict(fr)
    N, U, D = r["N"], holders(r), draws(r)
    has = np.array([[i in u for i in range(1, N + 1)] for u in U])
    held = np.array([[set(G) <= set(u) for u in U] for G, _, _ in D], float).reshape(len(D), len(U))
    least, pairs, emb = [9e9, 9e9], 9e9, 0
    for C in every(N, r["f"])[:None if r["sets"] and not short else 1]:
        hidden = ~has[:, np.array(C, int) - 1].any(1)
        both = has[hidden].T.astype(int) @ has[hidden]
        pairs = min([pairs] + [both[i - 1, j - 1] for i, j in every(N, 2) if i not in C and j not in C])
        for part in (0, 1):
            P = held[:, hidden]
            theta = np.eye(hidden.sum()) / r["piece"][part] + P.T @ (P / np.array([v[part] for _, v, _ in D]).reshape(-1, 1))
            least[part] = min(least[part], np.linalg.solve(theta, np.ones(len(theta))).sum() / (RHO["ramp"][part] * 1024)**2)
            emb = max([emb] + [2816 * (6 * len(theta) * np.exp(-np.pi**2 / x) + 2**-112.8) for x in theta.diagonal()])
    return least, pairs, emb


@cache
def layout(fr):
    """Who holds each piece, its dealer, and the places of the seeds that each dealer sends to each party."""
    r = dict(fr)
    U, N = holders(r), r["N"]
    has, dealer, box = np.array([[i in u for i in range(N + 1)] + [False] for u in map(set, U)]), [min(u) for u in U], {d: {l: [] for l in range(1, N + 1)} for d in range(1, N + 1)}
    for m, u in enumerate(U):
        for l in set(u) - {dealer[m]}:
            l <= N and box[dealer[m]][l].append(m)
    return has, dealer, box


@cache
def posterior(fr, i):
    """The places of the pieces and draws of party i, which pieces each draw sums, and for each part the public map from estimates to the mean of the pieces."""
    r = dict(fr)
    U, D = holders(r), draws(r)
    mine, groups = [m for m, u in enumerate(U) if i in u], [j for j, (G, _, _) in enumerate(D) if i in G]
    F = np.array([[sums(r, D[j][0], U[m]) for m in mine] for j in groups], float).reshape(len(groups), len(mine))
    maps = []
    for part in (0, 1):
        W = F.T * (r["piece"][part] / np.array([D[j][1][part] for j in groups]))
        maps.append(np.linalg.solve(np.eye(len(mine)) + W @ F, W) if groups else W)
    return mine, groups, F, maps


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)


def passes(r, rests):
    """KeyCheck of the specification in floats, on each line of rests. With Rime's own test it stands in for Rime's check, with no reserve."""
    E = (abs(np.fft.fft(rests.reshape(-1, 11, 256) * TWIST))**2 * WEIGHT[::256, None]).sum(1)
    a0, D = E.mean(1), scale(r) << grid(r)
    room = 32 * (r["test"][1] / r["test"][2])**2 * (r["V"] - V0 * (r["test"][0] == "matched")) * D * D - 49 * a0
    return bool(((room >= 0) & (room**2 >= 2500 * ((E * E).mean(1) - a0 * a0))).all())


def rime_check(rest, D, more):
    """Lines 2 to 6 of Rime's key check at the numbers of the row for 3 of 10, on a scaled rest, with rest and nom taken from L = 6 to D. Line 3 reads 88 + more and 48 + more."""
    up, nom, tilt, off = (D // 6)**2, 568_700_000, 32, -37_083_821_376
    gram = sum((1 + (n >= 5)) * core.times(core.conj(p), p) for n, p in enumerate(rest.reshape(11, 256)))
    u = core.big(gram[:128]) * up * (2**(88 + more) // (nom * up)) >> 48 + more
    mean, bound = (49 * u[0] >> 10) + 1, core.log_mgf(49, tilt * u[1:] >> 10)
    return bound is not None and off + tilt * mean + bound <= 0 and 2 * 112896 * core.dot(u[1:], u[1:]) >> 20 < (4 * 2**30 - mean)**2


def wt(a, b): return int((WEIGHT * a).astype(object) @ b.astype(object))


def matched(r, y, v, pad, coin):
    _, b, d, m, _, _ = r["test"]
    P, E, Z, D = wt(y, v), wt(v, v), 32 * r["V"], scale(r) << grid(r)
    left, lo, hi = pad * abs(pad) * m * m * Z * (b * b * D * D * Z - d * d * E), 0, 20 * m + 1
    while lo < hi:      # the edges rise, so a search finds the cell
        gap = ((lo + hi) // 2 - 10 * m) * b * D * Z - m * d * P
        lo, hi = ((lo + hi) // 2 + 1, hi) if left >= PV * gap * abs(gap) else (lo, (lo + hi) // 2)
    return int(coin < FOUR[lo])


def denominator(r): return 64 * (scale(r) << grid(r))**2 * r["V"]
def count_of_coins(r): return max(64, (denominator(r) - 1).bit_length() + 6)
def spare(r): return 2 * ((scale(r) << grid(r)) - 1).bit_length() * (denominator(r) >= 2**46)
def exponent(r, y, W, D): return 2 * D * wt(y, W) + wt(W, W) + denominator(r) * r["test"][3] // 1000


@cache
def thresholds(Z, n, more):
    p = u = 2**(256 + more)
    for i in range(1, 9):
        u = -u // (Z * i)
        p += u
    p, out = p - 32, []
    for _ in range(n):
        out.append(p >> 192 + more)
        p = p * p >> 256 + more
    return out


def mean_score(m):
    e = np.r_[-40, np.arange(-10 * m, 10 * m + 1) / m, 40]
    W = np.array(FOUR) / 2**64
    return W @ -np.diff(np.exp(-e * e / 2)) / sqrt(2 * np.pi) / (W @ np.diff(ndtr(e)))


def lack(r, h):
    """The chi-square distance from a normal of the sum of h released nonces along parallel shifts of the largest length, from the table."""
    _, b, d, m, _, _ = r["test"]
    x, keep = np.arange(-1200, 1201) / 100, V0 / r["V"]
    edge = ndtr((np.arange(-10 * m, 10 * m + 1)[:, None] / m - sqrt(1 - keep) * x) / sqrt(keep))
    W = np.array(FOUR) / 2**64 @ np.diff(np.vstack([0 * x, edge, 0 * x + 1]), axis=0)
    one = np.exp(-x * x / 2) * W
    p = one = one / one.sum()
    for _ in range(h - 1):
        p = np.convolve(p, one)
    z = (np.arange(len(p)) - len(p) // 2) / 100 + h * sqrt(1 - keep) * b / d
    q = np.exp(-z * z / (2 * h)) / sqrt(2 * np.pi * h) / 100
    near = abs(z) < 6 * sqrt(h)
    return float(((p - q)**2 / q)[near].sum())


G10 = row("groups", 3, 10, 2, (153945 / 256, 6461 / 256), [(every(10, 5), (813290 / 256, 34133 / 256))], 159_400_000, 11, own(75, 532))      # the widths of the specification
R10 = row("ramp", 7, 10, 3, (8738330, 347056), [(every(10, 3), (28620558, 1136706))], 66_500_000, 6, MATCHED, beta=(231694, 112516, 77813))      # the row of the specification


def fitted(T, N, f, v, classes, V, K, test, sets=None, short=False):
    """A ramp row whose variances, given in units of rho^2, are scaled until the hidden sum keeps variance 1."""
    at = lambda x: row("ramp", T, N, f, units("ramp", v * x), [(G, units("ramp", w * x)) for G, w in classes], V, K, test, sets)
    return at(1.0001 / min(listing(freeze(at(1)), short)[0]))


def spread(T, N, gamma, groups, V, K, test):
    """A row of group estimates whose noise fills Lemma 1(c)."""
    r = row("groups", T, N, T - 1, tuple(gamma * x * x for x in RHO["groups"]), [(groups, tuple(x * x for x in RHO["groups"]))], V, K, test)
    w = 1.0001 * (precision(r, 0, True) - 1 / gamma) / (1 - 1 / gamma)
    return r | dict(classes=((groups, tuple(w * x * x for x in RHO["groups"])),))


def noisy(r, a, b=None): return r | dict(classes=tuple((G, (v[0] * a, v[1] * (b or a))) for G, v in r["classes"]))


R5 = fitted(3, 5, 1, 0.6, [(every(5, 3), 0.45)], 155_000_000, 6, own(50, 330))      # Rime's own test, estimates on groups of three parties
OWN10 = R10 | dict(test=own(42, 250), K=10)
BOTH = fitted(7, 10, 3, 0.168, [(every(10, 2), 12), (every(10, 3), 0.66)], 66_500_000, 6, MATCHED)
WIDE = fitted(7, 13, 2, 1, [(every(13, 2), 60)], 66_500_000, 12, own(52, 300), drawn(13, 7, 200, b"family"))      # L = 420
G100 = spread(2, 100, 3, drawn(100, 50, 360, b"groups"), 228_000_000, 6, own(85, 600))
G67 = row("groups", 3, 67, 2, units("groups", 1), [], 160_000_000, 12, own(900, 1500))      # no estimates, so that the run is short
TWICE = G10 | dict(test=own(110, 600), classes=((every(10, 5), (4410, 185)), (every(10, 5), (11440, 480))))      # two classes on the same groups
R9 = row("ramp", 5, 9, 2, units("ramp", 0.24), [(every(9, 5), units("ramp", 0.06))], 93_000_000, 12, own(56, 330))      # each group holds one piece
TURNED = TWICE | dict(classes=(TWICE["classes"][0], (every(10, 5)[:196] + every(10, 5)[197:] + every(10, 5)[196:197], TWICE["classes"][1][1])))      # the last 56 groups, which miss parties 1 and 2, move by one place
