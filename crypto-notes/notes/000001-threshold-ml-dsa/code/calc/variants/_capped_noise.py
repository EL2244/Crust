"""Local tests beside a dealt term under a cap: tables, the bound of Lemma 5 of proofs/dealt-noise.md, and the bytes of a session."""
import importlib, re, sys
from math import ceil, comb, exp, expm1, log, log1p, log2, pi, sqrt
from pathlib import Path
import numpy as np
from scipy.special import ndtr
from scipy.stats import norm
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "rime"))
hint_curve = importlib.import_module("_fit").hint_curve
from _committees import filter_loss

Q, V0, EPS = 8380417, 2 * 1183**2, 2.0**-110
edges = np.array([-np.inf] + [-10 + k / 10 for k in range(201)] + [np.inf])
mass = lambda a, b: np.where(a > 0, ndtr(-a) - ndtr(-b), ndtr(b) - ndtr(a))
hints = hint_curve(65)[0]
# Rime's curve is measured with its filter at 2,048; these rows run the filter at 1,250, which takes filter_loss from it.
fits = lambda hid, z, tight=True: (hints(hid) - 0.005 - tight * filter_loss(hid)) * (1 - 2 * ndtr(-(2**19 - 196) / z)) ** 1280
slack = lambda n: (lambda x: 1 + .027 * x + .31 * sqrt(1 + .115 * x + .005 * x * x))(max(2.6, norm.isf(0.01 / n)))   # the key check over its mean, for n rests


def session(p, fit, bits, K, n):
    """Sessions, releases, rounds after the message and kB of a signer, per signature: K attempts on n terms, p the chance that all accept.
    Rounds hold with spare commitments ready for the repeats."""
    u = 1 - (1 - p) ** (K / n); s = 1 / (1 - (1 - u * fit) ** n)
    return s, s * n * u, s * (3 - (1 - u) ** n), s * (176 + 192 * bits * K + ceil(K / 8) + 3680 * n * u) / 1e3


class Table:
    def __init__(t, W, B):
        t.W, t.B, t.memo = W, B, {}
        t.p = float(W @ mass(edges[:-1], edges[1:])); t.slope = (-log(t.p) - B * B / 2) / B
        t.grid = np.arange(-30, 30, 0.01) + 0.005; t.weight = np.exp(-t.grid**2 / 2) * 0.01 / sqrt(2 * pi)
        t.jumps = np.abs(np.diff(W))
    def delta(t, v):
        """T R - 1 on the grid, for the noise operator at sqrt(v)."""
        if v not in t.memo:
            B, sd, c = t.B, sqrt(1 - v), t.W * exp(-t.B**2 / 2) / t.p
            t.memo[v] = np.concatenate([np.exp(B * u[:, 0] + B * B * sd * sd / 2) * (mass((edges[:-1] + B - u) / sd - B * sd, (edges[1:] + B - u) / sd - B * sd) @ c) - 1
                                        for u in np.array_split(sqrt(v) * t.grid[:, None], 6)])
        return t.memo[v]
    def chi2(t, v): return float(t.weight @ t.delta(v) ** 2)
    def psi(t, v, a):
        d = np.maximum(t.delta(v), -1 + 1e-15)
        return float(t.weight @ np.where(np.abs(a * d) < 1e-4, a * (a - 1) / 2 * d * d, np.expm1(np.minimum(a * np.log1p(d), 700)) - a * d))
    def xi(t, h, v, a, dealers, err):
        e = edges[1:-1]; d0 = 2 * err * float(t.jumps @ np.exp(-e * e / 2)) / sqrt(2 * pi) / t.p
        eta = 2 * err * float(t.jumps @ np.exp(t.B * (e + t.B))) / t.p / sqrt(2 * pi * (1 - v))
        return expm1((1 + a * (h + dealers)) * 2 * EPS - a * h * log1p(-d0) + a * h * eta + h * log1p(t.psi(v, a)))


class Row(Table):
    def __init__(r, head, words):
        r.name, *x = head.split("; ")
        r.cap, r.T, r.nd, r.rho, B, r.hid, r.z, r.bits, r.K, r.n, r.order, r.loss, r.a1, r.a2, r.m, r.cx = [float(y) if "." in y else int(y) for y in x]
        w = words.split(); super().__init__(np.array([1.0 if set(y) == {"f"} else int(y, 16) / 16 ** len(y) for y in w]), B)
        r.N = int(r.name.split()[-1]); r.err = 2.0**-85 if r.cap > 50 else 2.0**-57
        r.V2 = (r.hid**2 - (r.T + 1) * (Q / 2**r.bits) ** 2 / 12 - r.nd * (Q / 2**13) ** 2 / 12) / (r.T + r.rho); r.V1 = r.z**2 / (r.T + r.rho)
        r.need = sqrt(49 * slack(r.T * comb(r.N, r.T)) * r.m * (1280 * r.a1**2 / (r.V1 - 32 * V0) + 1536 * r.a2**2 / (r.V2 - V0)))
        top = max(1 - V0 / r.V2, 1 - 32 * V0 / r.V1)
        r.lam = [top * (1 + r.cx * h) for h in range(r.T)]
        r.hat = [h + 1 + r.rho * (r.nd - min(h, r.nd)) / r.nd for h in range(r.T)]
        r.fit = fits(r.hid, r.z); r.sessions, r.releases, r.rounds, r.kB = session(r.p**r.T, r.fit, r.bits, r.K, r.n)
        r.dealer = r.releases * (192 * 13 + 3680) / 1e3
    def cost(r, a, hat=None):
        key = (a, tuple(r.lam), tuple(hat or r.hat))
        if key not in r.memo: r.memo[key] = r.worst(a, hat)
        return r.memo[key]
    def worst(r, a, hat): return max(r.xi(h + 1, l / H, a, r.nd, r.err) for h, (l, H) in enumerate(zip(r.lam, hat or r.hat)))
    def smooth(r, a): return r.rho / r.nd * min(r.V2 / V0, r.V1 / 32 / V0) >= 1 and all(H * (1 - l / H) * min(r.V2 / V0, r.V1 / 32 / V0) * 2 >= 1 + (a - 1) * l / H for l, H in zip(r.lam, r.hat))
    def lost(r, a, times=1, hat=None): return 204 / a + times * 2.0**r.cap * r.releases * r.cost(a, hat) / (a * log(2))


def rows():
    text = (here / "_capped_noise_tables.txt").read_text()
    out = [Row(*x.split("\n", 1)) for x in re.split(r"\n(?=\d+ of )", "\n" + text.strip())[1:]]
    return {(r.name, r.cap): r for r in out}
