"""Helped Whiteout: the chance that hints fit when w is open, several nonces from one set of dealt pieces, and w opened in two levels.

Run: python3 whiteout_helped_levers.py
"""
import importlib
import itertools
import sys
from pathlib import Path

import numpy as np
from scipy.special import ndtr

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
st, ml = importlib.import_module("_steer"), importlib.import_module("_mldsa")
ps, Q, checks = ml.SETS[65], ml.Q, []
st.FILTER[65] = 10**9          # no filter on c here; the peak test is counted apart
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


def rates():
    """The chance that 55 hints serve, for hidden noise of each width."""
    out = {}
    for name, outer, flips, widths, n in [("no steering", 0, 0, [9000, 11000, 12500, 14000], 64),
                                          ("8,192 shifts, one challenge", 16, 0, [14000, 16000, 17000, 18000, 19000, 20000, 21000], 48),
                                          ("65,536 shifts, one challenge", 128, 0, [17000, 18000, 19000, 20000, 21000, 22000], 32),
                                          ("8,192 shifts, 256 challenges", 16, 8, [20000, 22000, 23000, 24500, 26000], 32)]:
        for w in widths:
            if outer == 0:
                rng = np.random.default_rng(w); r = []
                for _ in range(n):
                    t0 = rng.integers(-4095, 4097, ps.n2); c = ml.sample_in_ball(ps, rng.bytes(48))
                    u = (rng.integers(-ps.gamma2, ps.gamma2, ps.n2) + ml.times(c, t0)).astype(float)
                    r.append(st.at_most(ndtr((u - ps.gamma2) / w) + ndtr((-ps.gamma2 - u) / w), ps.omega))
                r = np.array(r)
            else:
                r = st.hint_rate(ps, w, n, w, outer, flips)
            out[outer, flips, w] = r.mean()
            print(f"{name}, width {w:,}: {r.mean():.3f} +- {r.std() / len(r) ** .5:.3f}", flush=True)
    for s in (28000, 117000, 124000, 130000): print(f"z fits at width {s:,}: {st.z_rate(ps, s):.4f}")
    check("the rows' widths fit: 18,000 with one challenge, 22,000 with 256", out[16, 0, 18000] > .97 and out[16, 8, 22000] > .98)
    check("control: with no steering a quarter fail at 14,000", out[0, 0, 14000] < .8 < .99 < out[16, 0, 14000])
    return out


def wider():
    """On rung 2 the life goes as the square of the second width times the pass rate."""
    r = {w: st.hint_rate(ps, w, 200, w + 7, 16, 0).mean() for w in (18000, 20000, 21000)}
    for w in (20000, 21000): print(f"second width {w:,}: hints fit {r[w]:.3f}, life times {w * w * r[w] / (18000**2 * r[18000]):.2f}, bytes times {r[18000] / r[w]:.2f}", flush=True)
    check("a wider noise buys life for bytes", 1.1 < 20000**2 * r[20000] / (18000**2 * r[18000]) < 1.25)


def extract():
    """17 makers, 8 corrupt. The first nonce is the sum of the pieces, and the second weighs piece d by X^e[d]. Pieces travel as packed shares."""
    T, f = 17, 8; h = T - f
    sets = np.array(list(itertools.combinations(range(T), h))); pick = np.zeros((len(sets), T)); pick[np.arange(len(sets))[:, None], sets] = 1
    r = np.random.default_rng(0); ang = np.pi * (2 * np.arange(128) + 1) / 256; piece = 160 * 18 + 192 * 12
    worst = lambda e: np.abs(pick @ np.exp(1j * np.outer(e, ang))).max()
    print(f"packed shares: an opening takes {piece / 9 / 1e3:.1f} kB and a dealing {piece * 8 / 9 / 1e3:.1f}; two nonces take {(piece * 4 / 9 + piece / 9 + 112) / .975 / 1e3:.1f} kB each, against {(piece + 112) / .975 / 1e3:.1f}")
    g, rand = worst([32 * d for d in range(16)] + [0]), min(worst(2 * r.integers(0, 256, T)) for _ in range(6))
    print(f"powers of X^32: the worst honest set keeps {(h - g) / h:.2f} of the noise, or {(h * h - g * g) / h / h:.2f} if the ledger keeps the cross sum; best of 6 random mixings {(h - rand) / h:.2f}")
    g2 = np.abs(np.exp(2j * np.pi * r.random((200000, h))).sum(1))**2
    print(f"fresh mixing keeps {1 / (h * np.mean(h / (h * h - g2))):.2f} in the mean")
    check("a second nonce keeps a third of the life, or a half with the cross sum", .3 < (h - g) / h < .35 and .5 < (h * h - g * g) / h / h < .6)
    check("control: equal weights keep nothing", worst([0] * T) > h - 1e-9)
    def copath():
        s, c = set(r.choice(1536, 219, replace=False).tolist()), 0
        for level in range(11):
            c += sum((x ^ 1) not in s and (x ^ 1) << level < 1536 for x in s); s = {x >> 1 for x in s}
        return c
    c = np.mean([copath() for _ in range(30)]); print(f"a hash tree that opens 219 of 1,536 leaves shows {c:.0f} nodes, {c * 64 / 1e3:.0f} kB at 64 bytes")


def model(runs, fine, wide, L, far=1, swap=False):
    """The fit of the hints, the width that the mean precision on c s2 amounts to, and the share of places that open. far and swap plant faults."""
    g, fit, part = ps.gamma2, [], []
    for u, n, ct0, _ in runs:
        near = g - abs(u) < L * wide
        v = np.where(near, (u - n + g) % (2 * g) - g, u) + ct0; s = np.where(near, fine, far * (fine**2 + wide**2)**.5)
        fit.append(st.at_most(ndtr((v - g) / s) + ndtr((-g - v) / s), 55)); part.append(near.mean())
    r = np.mean(part); x = 1 - r if swap else r
    return np.mean(fit), (x / fine**2 + (1 - x) / (fine**2 + wide**2))**-.5, r


def drawn(runs, fine, wide, L, draws=400):
    """Fit and width from drawn noise: hints counted by HighBits, and the error of the best weighted mean of the noise that stays hidden."""
    g, rng, fit, err = ps.gamma2, np.random.default_rng(6), [], []
    for u, n, ct0, w1 in runs:
        near = g - abs(u) < L * wide
        n = np.rint(np.where(near, n, rng.normal(0, wide, (draws, 1536)))).astype(np.int64); e = np.rint(rng.normal(0, fine, (draws, 1536))).astype(np.int64)
        w = (u.astype(np.int64) + 2 * g * w1 - n) % Q; high = np.where(near, ml.decompose(ps, w)[0], w1)
        fit.append((ml.decompose(ps, (w + e + ct0) % Q)[0] != high).sum(1) <= 55)
        hid = np.where(near, e, e - n); weight = 1 / np.where(near, hid[:, near].var() if near.any() else 1, hid[:, ~near].var())
        err.append((hid @ weight / weight.sum())**2)
    return np.mean(fit), (1536 * np.mean(err))**.5


def two_levels(one_level):
    """First w + n opens, then n where w + n lies near a cut."""
    g = ps.gamma2; rng = np.random.default_rng(5); best, kept, rows = [], {}, []
    for fine in (12000, 14000, 16000, 18000, 19000, 20000, 21000):
        for wide in (0, 20000, 30000, 45000, 65000):
            runs = kept[fine, wide] = []
            for n in range(24):
                if n % 12 == 0:
                    A = rng.integers(0, Q, (6, 5, 256)); key = st.Key(ps, A, rng.integers(-4095, 4097, 1536), int((fine**2 + wide**2 / 4)**.5), 16, 0)
                seen = rng.integers(0, Q, 1536); shift, w1, _, _ = st.steer(key, rng.bytes(64), seen)
                runs.append((ml.centred(seen + ml.mat_vec(A, shift, ml.ZETAS) - 2 * g * w1).astype(float), rng.normal(0, max(wide, 1), 1536), ml.times(ml.sample_in_ball(ps, rng.bytes(48)), key.t0), w1))
            for L in ((0,) if not wide else (1, 1.5, 2, 2.5, 3)):
                fit, eff, r = model(runs, fine, wide, L); best.append((fit, eff, fine, wide, L, r))
    for lo in (.97, .9):
        one, two = max((b for b in best if b[0] >= lo and not b[3]), key=lambda b: b[1]), max((b for b in best if b[0] >= lo), key=lambda b: b[1])
        for name, b in (("one level", one), ("two levels", two)):
            rows.append((b, drawn(kept[b[2:4]], *b[2:5])))
            print(f"fit of {lo} or more, {name}: fit {b[0]:.3f}, width {b[1]:,.0f}, from {b[2]:,} and {b[3]:,}, opened within {b[4]} widths, {b[5]:.3f} of the places; drawn: fit {rows[-1][1][0]:.3f}, width {rows[-1][1][1]:,.0f}")
        print(f"life times {(two[1] / one[1])**2 * two[0] / one[0]:.2f}"); check("two levels hide more than one", two[1] > 1.15 * one[1])
    agree = lambda **fault: all(abs(x[0] - d[0]) < .01 and abs(x[1] / d[1] - 1) < .03 for b, d in rows for x in [model(kept[b[2:4]], *b[2:5], **fault)])
    check("fit and width of these rows agree with drawn noise, within 0.01 and 3%", agree())
    check("control: they do not with a width 3% short where nothing opens, or with the two shares swapped", not agree(far=.97) and not agree(swap=True))
    gap = max(abs(b[0] - one_level[16, 0, b[2]]) for b in best if not b[3] and (16, 0, b[2]) in one_level)
    print(f"one level here and in the first table: the fits differ by {gap:.3f} at most"); check("one level fits as in the first table, within 0.03", gap < .03)


one_level = rates(); wider(); extract(); two_levels(one_level)
print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
