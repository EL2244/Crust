"""A cost model for ML-DSA-65 sessions with no rejection test on a key that ends. Deviations are standard deviations.

A share phi of the nonce's variance, and phi_s of the key's, is hidden from the adversary. The hidden key part keeps the
posterior widths post after a budget B of the ledger. Priors are chosen so that the total variance is least.
"""
from functools import cache
from math import erfc, exp, log, log2, sqrt

import numpy as np

Q, TAU, VOUCH, SIG = 8380417, 49, 3309, 3309
GAP = {0: .008, 4000: .013, 7000: .037, 9000: .127, 10000: .254, 11000: .525, 12000: .99, 13000: 1.98, 14000: 3.49,
       15000: 5.82, 16000: 9.89, 18000: 21.8}  # majority_gap.py: failed sessions in percent, 16 offsets
tail = lambda x: erfc(x / sqrt(2)) / 2
outage = lambda t: 1 - exp(-0.01 * t)  # chance per message that one of t parties goes down (1% of the time, a minute at a stretch)
served = lambda n, p: (1 - (1 - p) ** n) / p if p else n  # mean sessions of a key with life n that ends with chance p after each


def gap_fail(g):
    """Chance that the hint fails when all noise beside c t0 has deviation g."""
    return 1.0 if g > 18000 else exp(np.interp(g, list(GAP), [log(x / 100) for x in GAP.values()]))


def widths(p, budget, phi, phi_s):
    """Hidden prior s and nonce y with 1/p^2 = 1/s^2 + budget/(y^2 - 4), and the deviation of the whole response."""
    s2 = p * p * (1 + sqrt(budget * phi_s / (TAU * phi)))
    y2 = budget / (1 / p**2 - 1 / s2) + 4
    return sqrt(s2), sqrt(y2), sqrt(y2 / phi + TAU * s2 / phi_s)


@cache
def _tops(keys, n):
    rng, out, tw = np.random.default_rng(n), [], np.exp(1j * np.pi * np.arange(256) / 256)
    for _ in range(keys):
        c = np.zeros((n, 256))
        np.put_along_axis(c, np.argpartition(rng.random((n, 256)), TAU, axis=1)[:, :TAU], rng.choice([-1.0, 1.0], (n, TAU)), axis=1)
        out.append(np.cumsum(np.abs(np.fft.ifft(c * tw)[:, :128] * 256) ** 2 + 0.01, 0).max(1))
    return np.sort(np.array(out), axis=None), keys


def life(budget, reserve=450):
    """Mean sessions of a key under the ledger, retired at budget - reserve as in Nilas."""
    x = budget - reserve
    if x <= 0:
        return 0.0
    if x > 240000:  # the largest sum lies about 2.6 deviations above the mean
        return ((sqrt(2.6**2 + 4 * x / TAU) - 2.6) / 2) ** 2
    top, keys = _tops(400, 300) if x < 14000 else _tops(24, 5000)
    return np.searchsorted(top, x) / keys + (reserve > 0)


def price(phi, budget, round_dev, k, w, z, fixed, key, phi_s=None, post=(7.5, 7.5), most=None, lives=life, coded=None, loss=0):
    """Bytes per signature at one choice. w lists (number of rounding errors, share of the six polynomials sent) for each
    rounded value, and round_dev is the deviation of all rounding errors together. z is the share of the five polynomials
    sent, modulo P = 2 k Z for the deviation Z of the whole response. With coded = x they go in the clear instead, as
    values that hold a share x of the variance, at 0.1 bit over their entropy. fixed counts the other bytes of a session,
    key those of a new key, most caps the messages that a key serves, and loss is the chance that a key ends after a session."""
    phi_s = phi_s or phi
    (s1, y1, dz), (s2, y2, d2) = (widths(p, budget, phi, phi_s) for p in post)
    g, n = sqrt(d2 * d2 + round_dev**2), lives(budget)
    if g > 18000 or n < 1:
        return None
    total = sum(a for _, a in w)
    bw = [min(log2(Q), log2(Q / sqrt(12 * round_dev**2 * a / total / m))) for m, a in w]
    bz = log2(dz * sqrt(coded)) + 2.15 if coded else log2(2 * k * dz)
    fail = 1 - (1 - gap_fail(g)) * (1 - 2 * tail(524092 / dz if coded else min(k, 524092 / dz))) ** 1280
    session = sum(192 * b * a for b, (_, a) in zip(bw, w)) + 160 * bz * z + fixed
    return dict(bytes=session / (1 - fail) + key / min(served(n, loss) * (1 - fail), most or 1e18), session=session, B=budget, life=n, fail=fail, bw=bw, bz=bz,
                P=None if coded else int(2 * k * dz) | 1, Z=dz, gap=g, round_dev=round_dev, s=(s1, s2), y=(y1, y2), k=k)


def best(phi, w, z, fixed, key, least=0, **opt):
    """The cheapest choice of budget, rounding and modulus whose key serves at least the number least of sessions."""
    out = None
    for budget in np.geomspace(700, 3e6, 74):
        for dev in range(2000, 16001, 500):
            for k in (4.6,) if opt.get("coded") else (4.0, 4.2, 4.4, 4.6, 4.8, 5.0):
                r = price(phi, budget, dev, k, w, z, fixed, key, **opt)
                if r and (opt.get("lives") or life)(budget) >= least and (out is None or r["bytes"] < out["bytes"]):
                    out = r
    return out


def show(r):
    return "none" if r is None else (f"{r['bytes']:.0f} B (session {r['session']:.0f}, life {r['life']:.0f}, B {r['B']:.0f}, fail {100 * r['fail']:.1f}%, "
        f"b_w {'/'.join(f'{b:.1f}' for b in r['bw'])}, b_z {r['bz']:.1f}, Z {r['Z']:.0f}, gap {r['gap']:.0f}, s {r['s'][0]:.0f}/{r['s'][1]:.0f}, y {r['y'][0]:.0f}/{r['y'][1]:.0f})")


def controls():
    print("control: Nilas's lives 4460, 2220, 486, 228:", *(round(life(b)) for b in (227400, 115500, 27100, 13600)))
    r = price(1 / 17, 115500, sqrt(17 / 12) * Q / 2**11, 4.6, [(17, 1)], 1, 112, 7837, post=(26, 7.5), coded=1 / 17)
    print(f"control: Nilas's row at T = 17 has b_w 11, gap 11,800 at most, y' 2,580, about 1% failed: {r['bw'][0]:.2f}, {r['gap']:.0f}, {r['y'][1]:.0f}, {100 * r['fail']:.1f}%")
    print(f"control: with its 18 bits for z it sends 5,147 B (measured): {(112 + 192 * 11 + 160 * 18) / (1 - r['fail']) + 7837 / r['life']:.0f}")
    print(f"control: under outages a long-lived key of 17 serves 6.4 messages (the note on roots), and one with a life of 6.4 fewer: {served(1e9, outage(17)):.1f}, {served(6.4, outage(17)):.1f}")
    print("control: a hidden share of 1/100,000 must give no row:", show(best(1e-5, [(17, 1)], 1, 0, 0)))


if __name__ == "__main__":
    controls()
