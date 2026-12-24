"""Tables, shared deep coins, counts of gates and the box under cut terms, for proofs/frazil-levers.md. The names k, g and d stand for t_s, n_g and n_d there."""
import contextlib
import io
from functools import lru_cache
from math import comb, exp, log, log2
from pathlib import Path

import numpy as np
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
C = {"__file__": str(HERE / "moulin_tables_constants.py"), "__name__": "constants"}
_text = (HERE / "moulin_tables_constants.py").read_text()
with contextlib.redirect_stdout(io.StringIO()):
    exec(_text.split('print("1. The prime')[0], C)
    exec("def rows_table" + _text.split("def rows_table")[1].split('print("\\n2. Tables')[0], C)
mp, mpf, mexp, deal, cut, back, LD, q = (C[x] for x in ("mp", "mpf", "mexp", "deal", "cut", "back", "LD", "q"))
ld = lambda x: LD(float(x)) + LD(float(x - mpf(float(x))))


def table(t, var, idx, half=False):
    """Masses of the magnitudes in units of 2^-(t + idx), and their rows. With half, magnitude m stands for m + 1/2."""
    if not half:
        m, bits, lead = C["rows_table"](t, mpf(var), 2 ** (idx + 1), idx)
    else:
        w = lambda x: mexp(-(mpf(2 * x + 1) / 2) ** 2 / (2 * mpf(var)))
        norm = sum(w(x) for x in range(200))
        m = [int(w(x) / norm * 2 ** (t + idx)) for x in range(2 ** (idx + 1))]
        m[0] += 2 ** (t + idx) - sum(m)
        lead = next(s for s in range(t + idx, 20, -1) if deal(cut(m, s), t, 2 ** idx))
        m, bits = cut(m, lead), t + idx
    return dict(m=m, bits=bits, lead=lead, t=t, idx=idx, var=var, half=half, rows=deal(m, t, 2 ** idx), last=max(j for j, x in enumerate(m) if x))


def psi(tab, s, shifts, order, reach=80):
    """As in moulin_tables_constants.py, on whole or half integers: E l - 1 and psi for each shift."""
    m, half, var = tab["m"], tab["half"], mpf(tab["var"])
    pts = [(sg * (mpf(j) + mpf(half) / 2), mpf(x) / (2 if half or j else 1)) for j, x in enumerate(m) if x for sg in ((1, -1) if half or j else (1,))]
    xs, pm = [a for a, _ in pts], [b / 2 ** tab["bits"] for _, b in pts]
    p, z, S = np.array([ld(v) for v in pm]), np.arange(-reach * 8, reach * 8 + 1).astype(LD) / 8, ld(mpf(s))
    d = z[:, None] - np.array([ld(x) for x in xs])
    base = np.exp(-d * d / (2 * S))
    den = base @ p
    mass, out = den / (8 * np.sqrt(2 * ld(mp.pi) * S)), []
    for nu in shifts:
        th, N = [-(2 * x * nu + nu * nu) / (2 * var) for x in xs], ld(nu)
        y = (base * np.expm1(np.array([ld(v) for v in th]) + d * N / S - N * N / (2 * S))) @ p / den
        o = order
        term = mass * np.where(abs(o * y) < 1e-3, o * (o - 1) / 2 * y * y * (1 + (o - 2) * y / 3 + (o * y) ** 2 / 10), np.expm1(o * np.log1p(y)) - o * y)
        out.append((float(sum(v * mexp(w) for v, w in zip(pm, th)) - 1), float(term.sum())))
    return out


def ratios(tab, s, step, order=256, sizes=range(1, 197)):
    res = psi(tab, s, [mpf(x) / mpf(step) for x in sizes], order)
    return max(abs(r[0]) / x ** 2 for r, x in zip(res, sizes)), max(r[1] / x ** 2 for r, x in zip(res, sizes))


def shallow(tab, k):
    """Rows 1 to k on one index bit less, filled from the largest magnitudes down. Cell 0 of a row may hold two halves, of which one more fair bit picks one.
    Gives the rows as pairs, whether a cell is split, the masses that are left and the rows below k that hold them."""
    if k not in tab.setdefault("shallow", {}):
        left, cells, rows = tab["m"][:], 2 ** (tab["idx"] - 1), {}

        def take(unit, count):
            out = []
            for x in range(len(left) - 1, -1, -1):
                while left[x] >= unit and len(out) < count:
                    left[x] -= unit
                    out.append(x)
            return out
        for G in range(1, k + 1):
            unit = 2 ** (tab["bits"] - G) // cells
            whole = [(x, x) for x in take(unit, cells)]
            rows[G] = whole if len(whole) == cells else [tuple(take(unit // 2, 2))] + whole
            assert len(rows[G]) == cells and len(rows[G][0]) == 2
        deep = deal(left, tab["t"] - k, 2 * cells)
        assert sum(left) == 2 ** (tab["bits"] - k) and back(deep, tab["t"] - k, len(left)) == left
        tab["shallow"][k] = dict(rows=rows, split=any(r[0][0] != r[0][1] for r in rows.values()), left=left, deep={G + k: deep[G] for G in sorted(deep)})
    return tab["shallow"][k]


def overflow(tab, k, g, d, order, worst=False):
    """ln of the Renyi moment of this order, over order - 1, for one group of g places with d deep coins. worst: a bound for each way to fill the rows."""
    unit, zeta = mpf(2) ** -tab["bits"], mpf(2) ** -k
    r = [mpf(a - b) * unit for a, b in zip(tab["m"], shallow(tab, k)["left"])]
    r[0] += zeta
    rho = sum(a ** order * (mpf(b) * unit) ** (1 - order) for a, b in zip(r, tab["m"]) if a)
    if worst:
        m0 = tab["m"][0] * unit
        rho = 1 - zeta + m0 * ((1 + zeta / m0) ** order - 1)
    more = sum(comb(a - 1, d - 1) * zeta ** d * (1 - zeta) ** (a - d) * (rho ** (g - a) - 1) for a in range(d, g))
    return float(mp.log1p(more) / (order - 1))


def gates(tab, k=None, g=None, d=None, short=True):
    """Kept gates for one place, in the mean over a group, and rounds up to its bits."""
    t, idx = tab["t"], tab["idx"]
    index, w = 2 ** idx - idx - 1, idx + 1
    if not k:
        return t - 1 + index + w, t
    own = 2 ** (idx - 1) - idx + shallow(tab, k)["split"] if short else index
    return k - 1 + own + w + (g * d - d * (d - 1) // 2 - 1 + d * (t - k - 1 + index + w)) / g, max(k + g - 1, t - k + 1)


def lifts(n, w, half=False, sets=0, free=True):
    """Bits sent to bring a place of w magnitude bits and a sign into the ring of n bits: squares, or adders on the pieces of 'sets' sets."""
    if not sets:
        return sum(n - i for i in range(w)) + (n - w if half else n)
    carry, total = int(not half), 0
    for _ in range(w + 1):
        bits = sets + 1 + carry
        carry = bits // 2
        total += carry - (free and bits % 2 == 0)      # the carry of a last half adder reads the opened bit
    top = carry // 2      # full or half adders on the top carries; each carry and the one sum is kept under a lifted mask
    return total + w + 1 + top + 1 + (n - w - 1) + top * (n - w - 2)


@lru_cache(None)
def errors(terms, r, fine=32):
    """The sum of the errors of this many terms that are cut to r bits, each uniform on a cell: points and masses, on a grid of 1/fine of a cell."""
    mass = np.ones(1)
    for _ in range(terms):
        mass = np.convolve(mass, np.full(fine, 1 / fine))
    return (np.arange(len(mass)) - (len(mass) - 1) / 2) * q / 2 ** r / fine, mass


def beyond(deviation, terms=0, r=8):
    """The chance that a normal place of y, with these errors, leaves the box of the verifier."""
    x, mass = errors(terms, r)
    return 2 * float(mass @ ndtr((x - (2 ** 19 - 196)) / deviation))
