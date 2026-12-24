"""Moulin's signing layer: how many attempts give the key once a constant or a uniform value is added to v under true MACs.

Run: python3 attacks-moulin-bent-test.py   (about two minutes)

Other scripts play the steps that bend the test: randomness-moulin-unaided-loading.py (a false load under a stolen MAC key) and variants/moulin_tracked_inputs_toy.py (false recovery data, or false masks).
This one takes the bent test as given and works in the clear, with a stock key, three signers and the small set of specs/moulin-signing.md. The nonce and the dithers are ideal Gaussians.
p is the chance to accept, and a is the share of c s that stays in the mean of an accepted response. Places of the window are in units of 6 sigma_x^2 above the least noise E.
The rule: least squares on n accepted attempts errs with deviation w / (7 a n^(1/2)), for responses of deviation w. The coordinator sees y' + c s2, and s2 gives s1 by t. The count from z alone is not played, and hints with t lower it.
The plays use 4,096 challenges. They draw the part of each nonce along nu = 2 g c s one by one, since the test reads nothing else, and the rest of the sum over the accepted attempts on one challenge as one Gaussian.
"""
from _moulin_test import *

edge = lambda e: ps.W_hi - round(e * UNIT)
SHIFTS = {"the true test": 0, "a uniform value": None, "the window over most of E": ps.W_lo + UNIT // 4} | {"the top of the window at %.2f" % e: edge(e) for e in (0.4, 0.2, 0.1, 0.05, 0.0)}
W1, W2 = (math.sqrt(VAR / (2 * g)**2 + 3 * d * d) for g, d in ((5, 11432), (20, 1810)))


def typical():
    """The mean of |nu| / sigma_x."""
    rng = np.random.default_rng(1)
    return float(np.mean([np.linalg.norm(2 * G * K.stock.zmul(challenge(rng), rng.integers(-4, 5, (11, 256)))) for _ in range(300)])) / math.sqrt(VAR)


def slope(B, shift, rounds=8):
    rng, hit, lean = np.random.default_rng(2), 0, 0.0
    for _ in range(rounds):
        x = rng.normal(0, B, 2**20)
        ok = accepts(rng, x - B * B / 2, shift)
        hit, lean = hit + ok.sum(), lean + x[ok].sum()
    return hit / (rounds * 2**20), 1 - lean / (hit * B * B), 1 / (B * math.sqrt(hit))


def play(seed, shift, a, attempts, challenges=4096):
    """Gives whether a forgery follows, the measured share of c s2, and the error of the fit over that of the rule. The adversary divides by the a of the table, and scales the fit to lie nearest to integers."""
    rng = np.random.default_rng(seed)
    key, top, bottom, hits = K.stock.Key(rng), 0, 0, 0
    for _ in range(challenges):
        c = challenge(rng)
        nu = 2 * G * K.stock.zmul(c, np.concatenate([key.s1, key.s2]))
        r = np.linalg.norm(nu)
        along = rng.normal(0, math.sqrt(VAR), attempts // challenges)
        ok = accepts(rng, -(2 * along * r + r * r) / (2 * VAR), shift)
        n = ok.sum()
        rest = rng.normal(0, math.sqrt(VAR * n), (11, 256))
        seen = (rest + (along[ok].sum() - (rest * nu).sum() / r) * nu / r + n * nu)[5:] / 40 + rng.normal(0, 1810 * math.sqrt(3 * n), (6, 256))
        top, bottom, hits = top + wave(c).conj() * wave(seen), bottom + n * np.abs(wave(c))**2, hits + n
    raw = back(top / bottom)
    fit = raw / a * min(np.linspace(0.85, 1.15, 121), key=lambda g: ((g * raw / a - np.rint(g * raw / a))**2).sum())
    return forges(key, fit), (raw * key.s2).sum() / (key.s2**2).sum(), (fit - key.s2).std() / (W2 / (7 * a * math.sqrt(hits)))


B = typical()
rates = dict(zip(SHIFTS, K.each([lambda x=x: slope(B, x) for x in SHIFTS.values()])))
print("B = %.4f; z has deviation %d and y' + c s2 has %d; the counts are those at which all values round well in half of the cases" % (B, round(W1, -2), round(W2, -2)))
for name, (p, a, error) in rates.items():
    count = lambda w, m: (w / (7 * a * even(m)))**2
    print("%s: p = %.3f, a = %.2f with error %.2f" % (name, p, a, error) + ("" if a < 3 * error else "; s2 from 2^%.1f accepted of 2^%.1f attempts; s1 from z alone, 2^%.1f of 2^%.1f" % tuple(
        math.log2(x) for x in (count(W2, 1536), count(W2, 1536) / p, count(W1, 1280), count(W1, 1280) / p))))
runs = [("event", "the window over most of E", 27.6, 2), ("event", "the top of the window at 0.10", 25.4, 4), ("event", "the top of the window at 0.10", 24.4, 8), ("control", "the true test", 25.4, 2)]
jobs = [(r, k) for r in runs for k in range(r[3])]
got = K.each([lambda r=r, k=k: play(k, SHIFTS[r[1]], max(rates[r[1]][1], 1), int(2**r[2])) for r, k in jobs])
rows = []
for r in runs:
    x = [g for g, (s, _) in zip(got, jobs) if s is r]
    wins, share, ratio = sum(g[0] for g in x), np.mean([g[1] for g in x]), np.mean([g[2] for g in x])
    gain = wins > 0 if r[0] == "event" else wins > 0 or abs(share) > 0.05
    rows.append((r[0], "%s, 2^%.1f attempts" % r[1:3], lambda x=(gain, "%d of %d keys, measured a = %.2f" % (wins, r[3], abs(share)) + (", error %.2f times the rule" % ratio) * (r[0] == "event")): x, ("a forgery", "no forgery, and no share of c s")))
K.table(rows)
