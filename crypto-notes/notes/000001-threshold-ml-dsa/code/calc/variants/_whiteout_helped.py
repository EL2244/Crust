"""Helped Whiteout: the rows of parameters, the budget and life of a key, and the bytes of a session."""
import importlib
import sys
from math import log2, sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
lwe = importlib.import_module("_coresvp").lwe
q = 8380417
bits = lambda a1, a2: min(x["bits"] for x in lwe(1280, log2(q), [(a1, 1280), (a2, 1536)], "classical").values())

# name: total widths, key widths, posterior of s2, bits of a response, pass rate (whiteout_helped_levers.py), peak, rung
ROWS = {"one challenge, rung 2":  (28000, 18000, 64, 64, 6.0, 18, .975, 640, 2),
        "256 challenges, rung 2": (33000, 22000, 64, 64, 6.0, 19, .99, 392, 2),
        "one challenge, rung 3":  (117000, 18000, 64, 8, None, 20, .97, 640, 3),
        "256 challenges, rung 3": (117000, 22000, 64, 8, 1.40, 20, .98, 392, 3)}
LARGE = {"one challenge, rung 2, over 50 makers": (56000, 18000, 64, 64, 6.0, 19, .975, 640, 2)}
ALL = {**ROWS, **LARGE}
PRIME = {18: 2**18 - 5, 19: 2**19 - 1, 20: 2**20 - 3}
def cells(n, s2): return 23 - max(b for b in range(13) if 100 * n * (4**b // 12) <= 2 * s2 * s2)   # Whiteout's rule: rounding takes 2% at most
def widths(row, n):
    s1, s2, k1, k2 = row[:4]
    return sqrt((s1**2 - 49 * k1**2) / n), sqrt((s2**2 - 49 * k2**2) / n - 4**(23 - cells(n, s2)) / 12)
def budget(row):
    """Sessions at full noise, and the widths that are left."""
    s1, s2, k1, k2, a2 = row[:5]
    left = lambda B: ((1 / k1**2 + 49 * B / s1**2)**-.5, (1 / k2**2 + 49 * B / s2**2)**-.5)
    if a2: B = s2**2 * (1 / a2**2 - 1 / k2**2) / 49
    else:
        lo, hi, level = 1e5, 2e7, bits(7.5, 1.40)
        for _ in range(14): mid = sqrt(lo * hi); lo, hi = (mid, hi) if bits(*left(mid)) >= level else (lo, mid)
        B = lo
    return B, left(B)
BUD = {k: budget(r) for k, r in ALL.items()}
def unit(name, n):
    """The budget B of the theorem for n makers: 1/left^2 = 1/key^2 + B/(piece^2 - 4) in each part, or less."""
    row = ALL[name]; w = widths(row, n)
    return min(49 * BUD[name][0] * (w[i]**2 - 4) / row[i]**2 for i in (0, 1))
def limit(name, n, f, N=None, merge=False):
    """The sum of |c|^2 at one root that a key may serve when n parties make pieces, f are corrupt and N hold the key.
    Ledgers merge if n = N, or on request if 2 n > N + f. With 256 challenges, Whiteout's reserve comes off."""
    row, N = ALL[name], N or n
    assert not merge or 2 * n > N + f
    reserve = 9 * 392 if row[7] == 392 else 0
    if merge or n == N: return unit(name, n) * (n - f) - reserve
    return unit(name, n) * (n - f)**2 / (N - f) * (1 - reserve * 1.5 * N / (49 * BUD[name][0]))
def life(name, n, f, N=None, K=64, merge=False):
    """Signatures of one key, with room to reserve two open batches of K."""
    Q = (limit(name, n, f, N, merge) - 2 * K * ALL[name][7]) / 49; Q /= 1 + 2.6 / sqrt(Q)
    return Q * ALL[name][6]
def sent(name, n, T, K=64, N=None, f=None):
    """Bytes per signature: sent by a signer, sent by a helper, received by a signer, received by a helper."""
    row, N, f = ALL[name], N or n, T - 1 if f is None else f
    z, w, ledger = 160 * row[5], 192 * cells(n, row[1]), 1024 + 2 * (64 + 16 + 4)
    signer = 64 + w + 48 + z + (64 + ledger + 512 + 32 * (N - 1)) / K
    helper = w + z + (64 + ledger + 32 * T) / K
    batch = (64 * n + ledger + 100 + (f + 1) * 544) / K
    return signer / row[6], helper / row[6], (112 * T + w + 100 + batch + 32 * (n - T) / K) / row[6], batch / row[6]
