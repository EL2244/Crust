"""Constants of a session on the lasting key for other caps on slots and signers, at the same Q and rank (proofs/glaze-lasting-levers.md)."""
from math import lcm

import mpmath as mp
from scipy import stats

import lasting_pool_rows as rows
from _lasting_pool import LATE, P, bt

chain = lambda w: next((m, short(mp.sqrt((w / mp.mpf("13.2")) ** 2 - sum(mp.mpf(x) ** 2 for x in rows.weights(m))))) for m in range(2, 70)
                       if (w / mp.mpf("13.2")) ** 2 <= sum(mp.mpf(x) ** 2 for x in rows.weights(m + 1)))
short = lambda x, keep=8: (lambda e: int(mp.ceil(x / 2**e)) * 2**e)(int(mp.floor(mp.log(x, 2))) - keep + 1)
early = lambda r: rows.L2((1 - mp.mpf("6.3") * r["s"] * rows.two(-32)) ** -(r["m"] * r["slots"]) * max(rows.row_error(r)) ** r["m"])
mixed = lambda r, s: 512 * s * (s - 1) * ((rows.width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12) / r["Q"]) ** 2  # products of phases of two parties, on a square
step = lambda r, s: rows.two(43 - bt(s)) if r.get("carries") else P * rows.two(-bt(s))
slip = lambda r, s: mp.erfc(1 / (2 * mp.sqrt(2) * mp.sqrt(s * (rows.width(r["pm"]) / r["Q"]) ** 2 + s * step(r, s) ** 2 / 12 + mixed(r, s))))


def fit(slots, parties, dmax, m, target, miss, carries=True, sizes=None, extra=0):
    """The largest cut at which all conditions hold. target: log2 of the error of the early test; miss: the chance that one coefficient of a product decodes falsely;
    extra: a bound on a known term in a phase beside the residue."""
    L, s, s0 = lcm(*range(1, dmax + 1)), 128, mp.mpf("3.88")
    gram = (int(mp.ceil(20 * (1 + mp.sqrt(mp.mpf(m) / slots) + 2.2 / mp.sqrt(slots)) ** 2 + 0.3)), 20)
    c, q = mp.mpf(P * L), stats.chi2.isf(1e-4, m)
    base = dict(LATE, deg=256, rank=32, slots=slots, parties=parties, dmax=dmax, L=L, m=m, gram=gram, carries=carries)
    probe = dict(base, b1=2**146)
    lo, hi = mp.mpf(2) ** 66, mp.mpf(2) ** 76
    for _ in range(11):
        mid = mp.sqrt(lo * hi)
        lo, hi = (lo, mid) if early(dict(probe, X0=mid)) <= target else (mid, hi)
    ratio = hi / 2**73
    sizes = sizes or range(5, parties + 1)
    for t in range(66, 44, -1):
        best = None
        for sig in (5, 6, 8, 11, 16, 24):
            for py in (0.002, 0.004, 0.007, 0.01, 0.015, 0.02):
                pp = 1 / s0**2 - 1 / mp.mpf(sig) ** 2 - py - mp.mpf("0.0004")
                if pp <= 0:
                    continue
                wy = c * s * mp.sqrt(mp.mpf(gram[0]) / gram[1] * slots / py)
                row2 = wy**2 + s * s * slots * ((sig * c) ** 2 + mp.mpf(4) ** t / 12 + extra**2)
                pm = c * mp.sqrt(512 / pp) * ratio * mp.sqrt(q * row2) * mp.mpf("1.02")
                best = min(best or (pm, sig, wy, row2), (pm, sig, wy, row2))
        pm, sig, wy, row2 = best
        r = dict(base, t=t, nz=chain(sig * c), y=chain(wy), pm=chain(pm), b1=short(q * row2 * mp.mpf("1.01")))
        r["X0"] = short(ratio * mp.sqrt(r["b1"]) * mp.mpf("1.005"))
        wY = c * mp.sqrt(5 * 64 * slots / mp.mpf("0.0003")) * P / 2
        r["Y"] = chain(wY)
        r["bW"] = 2 ** int(mp.ceil(mp.log(9 * mp.sqrt(wY**2 + slots * mp.mpf(P) ** 2 / 12 * ((sig * c) ** 2 + mp.mpf(4) ** t / 12)) / mp.sqrt(min(parties, 5) - 1), 2)))
        r["zbits"] = int(mp.ceil(mp.log(6.1 * mp.sqrt(row2), 2))) + 1
        if max(slip(r, x) for x in sizes) <= miss:
            return r


def failed(r, target, miss, iota):
    """The conditions of lasting_pool_rows.py that fail, with three bounds read for the class, and those on columns left to the store."""
    out = []
    for what, v, b, ok in rows.figures("class", r):
        if what.startswith(("phi", "log2 of d + 1", "the same", "log2 error of a row", "log2 of a run", "honest: chance of a false")):
            continue
        ok = v <= target if "fraction test" in what else v < iota if "iota" in what else ok
        out += [] if ok else [what]
    return out + ([] if max(slip(r, x) for x in range(5, r["parties"] + 1)) <= miss else ["a slot decodes falsely"])
