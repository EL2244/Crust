"""Bytes, rounds and work of ideas/test-hidden/handed-nonces.md, on the counts of moulin_tables_costs.py for kits and coins."""
import contextlib
import io
import json
from pathlib import Path

from _few import at_rounds
from _handed import *

HERE = Path(__file__).resolve().parent
FZ = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "frazil"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0].replace('"--controls" in sys.argv', "False"), FZ)
KIT, ring_check, AES = FZ["KIT"], FZ["ring_check"], FZ["CO"].AES
LONG, FORMS = 64, (3, 4)                       # positions in the longest list; rounds of the two forms
TURN, GRAM, DRAW, RING = 0.040, 0.015, 0.004, 0.00005      # seconds for a rotation, for its product by the transpose, for a nonce beside this product, and for a ring product modulo P (estimates)
batch_of = lambda pool: max(64, min(1024, 2 * pool))      # kits in a batch beside pools of this size

# name: setting, holders N, preparers M, T, f, active n, load of the busiest, variance of a rest, key, rests, slots, rung
ROWS = {"5 of 5, ramp": ("A", 5, 5, 5, 2, 3, 3 / 5, ramp(3, 5, 2), GAUSS, 30, 1, 3), "5 of 5, four sets": ("A", 5, 5, 5, 2, 3, 2 / 3, 0.0822, STOCK, 18, 1, 2),
        "5 of 7, ramp": ("A", 7, 5, 5, 2, 3, 3 / 5, ramp(3, 7, 2), GAUSS, 105, 1, 3), "5 of 7, ramp, all active": ("A", 7, 5, 5, 2, 5, 1, ramp(5, 7, 2), GAUSS, 105, 1, 3),
        "5 of 7, Fano plane": ("A", 7, 5, 5, 2, 3, 3 / 5, 0.0932, STOCK, 84, 1, 2),
        "7 of 10, ramp": ("A", 10, 7, 7, 3, 7, 1, ramp(7, 10, 3), GAUSS, 840, 1, 3), "7 of 10, ramp, five active": ("A", 10, 7, 7, 3, 5, 5 / 7, ramp(5, 10, 3), GAUSS, 1260, 1, 3),
        "7 of 10, covering": ("A", 10, 7, 7, 3, 7, 1, 0.085, STOCK, 840, 1, 2),
        "9 of 13, ramp": ("A", 13, 9, 9, 4, 9, 1, ramp(9, 13, 4), GAUSS, 6435, 1, 3), "9 of 13, ramp, seven active": ("A", 13, 9, 9, 4, 7, 7 / 9, ramp(7, 13, 4), GAUSS, 12012, 1, 3),
        "9 of 13, covering": ("A", 13, 9, 9, 4, 9, 1, 0.1015, STOCK, 6435, 1, 2)}
for s, cells in (("C", ((3, 4, 1, 2, 2), (5, 7, 2, 3, 3), (7, 10, 3, 5, 4), (9, 13, 4, 6, 5), (11, 16, 5, 8, 0), (13, 19, 6, 9, 0), (17, 25, 8, 12, 0))), ("B", ((4, 4, 1, 2, 2), (7, 7, 2, 3, 3), (10, 10, 3, 5, 4), (13, 13, 4, 6, 5)))):
    for t, n, f, a, b in cells:
        ROWS[f"{t} of {n}, {a} teams"] = (s, n, n, t, f, a, 1 / 2, 1.01 / (a - f), GAUSS, a, f + 1, 3)
        if b:
            ROWS[f"{t} of {n}, {b} stock teams"] = (s, n, n, t, f, b, 1 / 2, 1.0, STOCK, b, f + 1, 2)
# On small families and coverings the entry for the variance holds Pingo's B, at the widths of its row; the variance is fitted to it.
PINGO = {0.0822: (100000, 21250), 0.0932: (110000, 21500), 0.085: (107500, 22250), 0.1015: (112500, 23250)}


def variance(row):
    n, m, key, rests = row[5], row[7], row[8], row[9]
    if m not in PINGO:
        return m
    x, y = PINGO[m]
    v1, v2 = x * x // n, y * y // n - 5592406
    one, two = key[0]**2 / v1, key[1]**2 / v2
    return m * m * (1 - max(1200**2 / v2, 32 * 1183**2 / v1)) / (49 * cap(5 * one / (5 * one + 6 * two), 0.02 / rests) * 256 * (5 * one + 6 * two) * 1.002)


def parts(row, cell, L, p1, p2, pool, other=None, batch=1024, E=None, entries=EACH):
    """Bytes (sent by the busiest, received): 'fixed' for a pool beside its attempts, of which 'frame' is what a frame of pools sends once, an attempt and a kit.
    other: the bytes of the entries in a form with no products. entries: the list of entries in a form that keeps them."""
    _, N, M, T, f, n, load, *_, slots, _ = row            # one set-up of seeds serves all N holders
    keep, show, F = (M - T + f + 1) * (other is None), 1 / slots if slots > 1 else (2 * f + 1) / M, 36      # a form with other entries has a test of degree f, and no products
    once, each, fold = size(ONCE, N, f), other or size(entries, N, f), lambda x: 32 * (2 * levels(pool, x) + 1)
    share, high, macs = 1280 * ceil(log2(p1 * p2) * 8) / 64, 1280 * ceil(log2(p2) * 8) / 64, keep * (128 * n + 1) * F + keep * (f + 1) * F
    later = (32 + 32 + (M - 1) * 32 + 32 + load * (fold(0) + 64 + 48 + 32 * (M - 1)), 32 * M + (n - load) * (fold(0) + 64 + 48 + 32) + 2 * 32 * (f + 1) + 32)
    frame = (macs + (M - 1) * F + load * (once + share), macs + F + (n - load) * (once + share))
    fixed = tuple(x + y + k * (fold(1) - fold(0)) for x, y, k in zip(later, frame, (load, n - load)))
    gates = sum(KIT[128][:2]) + 22 + top_bits(L) - 44 + 3 * more_bits(L)
    check = ring_check(M, f, slots, batch * KIT[128][2], 22, batch * 40)
    held, both = comb(N - 1, f), comb(N - 2, f)
    work = n * (TURN + 65536 * 4e-9 + RING) + n * both * (280 * 126 + 1280 * 24) / AES + n * both * (280 * 2 + 1280) * 2e-9 + load * (GRAM + DRAW)
    return dict(fixed=fixed, later=later, frame=frame, macs=macs, each=each, high=high, attempt=(load * (each + high + 192 * cell + 1 / 8), (n - load) * each + 192 * cell + n / 8),
                kit=(gates * show / 8 + check["sent"] / batch, gates / 8 + check["down"] / batch), gates=gates, show=show, point=share / (T - f), E=E or (32 if N + slots > 32 else 33),
                work=work, make=held * ((gates + 700) / AES + 40 * (1.75e-9 if N + slots > 32 else 1.04e-9)) + (check["stream"] * held / comb(M - 1, f) / AES + check["secs"]) / batch, held=held, test=0.003 + (f + 1) * n * 4 * RING)


@lru_cache(64)
def walks(p, span, longest=LONG):
    """Lists on 'span' attempts that one list may mix. Gives how often a list has m positions and, for each m and step K, its chance to pass and its mean steps, bodies and masks ahead."""
    q, top = 1 - p, min(longest, span)
    seen, first = np.zeros(span + 1), p * q**np.arange(top)
    seen[span] = 1
    for r in range(span, 0, -1):      # the chance that a list starts with r free attempts; it spends them up to the first pass
        m = min(top, r)
        seen[r - m:r] += seen[r] * first[m - 1::-1]
        seen[r - m] += seen[r] * q**m
    K = np.arange(1, top + 1)
    steps, bodies = np.zeros((top + 1, top)), np.zeros((top + 1, top))
    for m in K:
        left = np.maximum(m - K, 0)
        steps[m], bodies[m] = 1 + q**K * steps[left, K - 1], np.minimum(K, m) + q**K * bodies[left, K - 1]
    return np.append(seen[1:top], seen[top:].sum()), (1 - q**K)[:, None] + 0 * K, steps[1:], bodies[1:], np.minimum(K, K[:, None]) + bodies[np.maximum(K[:, None] - K, 0), K - 1]


def summed(w, passes, c, lists, early, names):
    """One line for each schedule: rounds, kB sent, kB received, kB after the message, seconds, attempts, bodies, seconds after the message, three numbers that name it, and the least list t.
    lists[m, choice]: these figures for one list of m positions. early: these figures for a pool. A schedule makes one choice for all lists, or the best one for each m at a price of a round, and drops the last t - 1 attempts."""
    total = lambda x: np.cumsum((w[:, None, None] * x)[::-1], 0)[::-1]
    each = np.stack([(lists[:, :, 1] + price * lists[:, :, 0]).argmin(1) for price in np.geomspace(0.05, 500, 60)], 1)
    out = (total(np.concatenate([lists, np.take_along_axis(lists, each[:, :, None], 1)], 1)) + early) / (c * total(passes[:, :1, None]))
    named = np.broadcast_to(np.concatenate([names, names[each[-1]]]), out.shape[:2] + (3,))
    return np.concatenate([out, named, np.broadcast_to(np.arange(1, len(w) + 1)[:, None, None], out.shape[:2] + (1,))], 2).reshape(-1, 12)


def schedules(row, cell, p, c, L, p1, p2, pool=1000, other=None, frame=None, mix=False, longest=LONG, forms=FORMS, batch=None, entries=EACH):
    """All schedules. frame: the attempts of all pools on one frame. mix: a list may name attempts of several pools on this frame."""
    _, N, M, T, f, n, *_ = row
    x, span, lists, names = parts(row, cell, L, p1, p2, pool, other, batch or batch_of(frame or pool), entries=entries), frame if mix else pool, [], []
    w, passes, steps, bodies, masked = walks(p, span, longest)
    share = [x["later"][i] / pool + x["frame"][i] / frame if frame else x["fixed"][i] / pool for i in (0, 1)]
    for ahead in (0, 1):
        kits, rounds = (masked, 2 + steps) if ahead else (bodies, 1 + 2 * steps)
        seeds = x["held"] * 7e-9 * (bodies * 2 * T + 3 * T + steps * (f + 1))      # seeds, keys and blinds that a signer expands for bodies and lists
        for form in forms:
            late = 64 + T * x["E"] + 9 * kits + steps * (f + 1) * 36 + bodies * T * x["E"] + (bodies * x["point"] if form == 3 else 8 * bodies + passes * x["point"])
            lists.append(np.stack([rounds + (form - 3) * passes, (late + kits * x["kit"][0]) / 1e3, (kits * (x["kit"][1] + 9) + 100 * bodies + 200 + (form - 3) * 33 * passes) / 1e3, late / 1e3,
                                   kits * (x["make"] + x["test"]) + seeds, 0 * kits, bodies, kits * x["test"] + seeds], 2))
            names += [(form, K, ahead) for K in range(1, len(w) + 1)]
    early = span * np.array([0, (x["attempt"][0] + share[0]) / 1e3, (x["attempt"][1] + share[1]) / 1e3, 0, x["work"], 1, 0, 0])
    return summed(w, passes, c, np.concatenate(lists, 1), early, np.array(names))


def two_rounds(row, cell, level, c, L0, p1, p2, k0, pool=1000):
    """Schedules in two rounds (estimate), one table for each pair (G, p'): U and H open under masks, and Frazil's tables, rows and labels follow, with k0 = 1."""
    _, N, M, T, f, n, *_ = row
    primes, out = FZ["primes"](comb(N, f)), []
    for G2 in (16, 32):
        for last in (61, 101, 151, 211):
            L = (L0 * (126 - k0) / 128) / ((G2 - 3) / G2 - 5 / last)
            eta = L * 10.9 * sqrt(comb(N, f) * (2.0**-44 + 7450 / float(np.prod(primes, dtype=float))**2))
            p = exp(-level - eta - 2.5 * L / last) * -expm1(-L / G2) * G2 / L
            x = parts(row, cell, L, p1, p2, pool)
            gates, E, show = sum(KIT[G2][:2]) + 22 + top_bits(L) - 44 + 4 * more_bits(L), x["E"], x["show"]
            rows_ = (sum(y - 1 for y in primes) + last - G2) * 33 + 2 * (M - 1) * 32
            up = x["attempt"][0] + (x["fixed"][0] - x["macs"]) / pool + gates * show / 8 + 15 + 384 * 9 * show + ((f + 1) * rows_ + (2 * f + 1) * G2 * (f + 1) * E) / M
            down = x["attempt"][1] + (x["fixed"][1] - x["macs"]) / pool + gates / 8 + 384 * 9
            w, passes, steps, bodies, _ = walks(p, pool)
            late = (64 + T * E + bodies * (len(primes) * (33 * (f + 1) + 1) + x["point"])) / 1e3
            lists = np.stack([1 + steps, late, (100 * bodies + 200) / 1e3, late, 0 * late, 0 * late, bodies, 0 * late], 2)
            out.append(summed(w, passes, c, lists, pool * np.array([0, up / 1e3, down / 1e3, 0, 0, 1, 0, 0]), np.array([(2, K, G2) for K in range(1, LONG + 1)])))
    return out


def at(points, rounds):
    """The mix of two schedules that sends least at this mean number of rounds: all its columns, or None."""
    x = points[np.lexsort((points[:, 1], points[:, 0]))]
    x = x[np.append(True, x[1:, 1] < np.minimum.accumulate(x[:-1, 1]))]
    lo, hi = x[x[:, 0] <= rounds], x[x[:, 0] > rounds]
    if not len(lo) or not len(hi):
        return tuple(lo[-1]) if len(lo) else None
    w = (rounds - lo[:, :1]) / (hi[:, 0] - lo[:, :1])
    i, j = np.unravel_index(np.argmin((1 - w) * lo[:, 1:2] + w * hi[:, 1]), w.shape)
    return tuple((1 - w[i, j]) * lo[i, :8] + w[i, j] * hi[j, :8]) + tuple((lo[i], hi[j])[int(w[i, j] >= 0.5)][8:])


def setting(row, cell, w):
    """rho_1, p1 and p2 for a row of widths."""
    rho = first_share(w[4], w[5], row[9])
    return (rho, *moduli(w[2], rho, row[1] + row[3] - row[4]))


def search(row, centred, rounds=3.2):
    """(bits of a cell, row of widths) with the fewest bytes sent at this number of rounds, at the level 8.84 and the circle 25.2 deviations."""
    best = None
    for cell in (9, 10):
        for w in widths(row[5], variance(row), row[8], row[9], centred, cell):
            unit = w[0] * sqrt(row[5])
            L = 25.2 * unit
            pts = schedules(row, cell, exp(-8.84 * unit) * -expm1(-L / G) * G / L, w[1], L, *setting(row, cell, w)[1:])
            x = at(pts, rounds)
            if x and (best is None or x[1] < best[0]):
                best = (x[1], cell, w)
    return best[1:] if best else search(row, centred, rounds + 0.1)


def variant(row, spread_, other=None, rounds=3.2, entries=EACH):
    """The 12 columns of at() that send least, or None, for a form whose total has the deviation spread_(B, typical B), at widths of its own and the level 8.84 deviations."""
    best = None
    for w in widths(row[5], variance(row), row[8], row[9], False, 10):
        unit = spread_(w[0], sqrt(49 * 256 * variance(row) * (5 * w[4] + 6 * w[5])))
        L = 25.2 * unit
        pts = schedules(row, 10, exp(-8.84 * unit) * -expm1(-L / G) * G / L, w[1], L, *setting(row, 10, w)[1:], other=other, forms=(3,), entries=entries)
        x = at(pts, rounds)
        best = x if x and (best is None or x[1] < best[1]) else best
    return best


def fitted(name, centred, again=False, rounds=3.2):
    """The row whose widths send least at this number of rounds. Widths, level, circle and k0 are kept in _handed_rows.json, and handed_constants.py tests them."""
    path, key, row = HERE / "_handed_rows.json", f"{name}{', centred' * centred}, {rounds}", ROWS[name]
    kept, n0 = json.loads(path.read_text()) if path.exists() else {}, comb(row[1], row[4])
    if again or key not in kept:
        cell, w = search(row, centred, rounds)
        kept[key] = cell, w, geometry(row[5], row[4], w[0], latent(w[3]), n0)
        path.write_text("{" + ",\n".join(f"{json.dumps(k)}: {json.dumps(v)}" for k, v in kept.items()) + "}\n")
    cell, w, (level, L, k0) = kept[key]
    rho, p1, p2 = setting(row, cell, w)
    return dict(rounds=rounds, level=level, L=L, k0=k0, eta=margin(L, n0), p=passes(level, L, n0), cell=cell, b=w[0], c=w[1], v1=w[2], omega=w[3], dev=w[6], aim=latent(w[3]), rho=rho, p1=p1, p2=p2, one=w[4], two=w[5])


def misses(row, g):
    """The conditions on sizes, moduli, scales and widths that these constants miss."""
    _, N, M, T, f, n, *_ = row
    g2, sigma, P, L = scales(g["L"], g["aim"])
    v2 = g["dev"][2]**2 // n
    holds = {"sizes": 2 * f + 1 <= T <= M <= N <= 17 and 2 * T - M > f and f < n <= M, "P": 2**70 < P < 2**72 and P % 4 == 1, "B": (0.035 if N <= 13 else 0.04) <= g["b"] <= 0.12, "sigma_a": 14 <= sigma <= 20,
             "omega": g["omega"] * sigma >= 1.4, "primes": min(g["p1"], g["p2"]) > N + T - f and g["p1"] * g["p2"] > 2**20, "p1": (1.75 * g["p1"])**2 <= (1 - g["rho"]) * g["v1"] - 1, "variances": max(g["v1"], v2) < 2**34,
             "widths": g["dev"][1] <= g["dev"][2] and v2 <= g["v1"]}
    return [x for x, ok in holds.items() if not ok]


def sets(name, centred, again=False):
    """The three sets of widths of a row, chosen for 3.2, 3.1 and 5 rounds. Up to 17 holders a set that misses the conditions of misses() is left out."""
    out = [fitted(name, centred, again, r) for r in (3.2, 3.1, 5)]
    return [g for g in out if ROWS[name][1] > 17 or not misses(ROWS[name], g)]
