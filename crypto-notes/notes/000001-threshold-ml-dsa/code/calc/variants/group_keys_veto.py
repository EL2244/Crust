"""The tied form of key generation on small groups: numbers, bytes, the format's pass and a toy.

Run: python3 group_keys_veto.py   (about three minutes)
1. A bound on the weighted norm of the projection, by a net, against sampled matrices. 2. For each class the variance of a screen, the bar of the size test,
and the norms that a passing key keeps. 3. Bytes. 4. The pass of the format for keys at the bound, with a longer key as control. The sums go
through the verifier's own steps, under Rime's steering on exact views, on one new key for each shape, so they show only that no shape stops signing. 5. A toy of the tests at
17 of 25 with three cheats, with and without the projection.
"""
from math import erfc, exp, log, log2, pi

from scipy.optimize import brentq, minimize_scalar
from scipy.stats import binom

from _few import rime
from _group_keys import *
from _group_keys_rows import ROWS, format_pass
from group_keys_key import divergence, generation

Q, K, rng = 8380417, 256, np.random.default_rng(3)
SHAPES = {87: ((1792, 1.0), (2048, 0.663))}
project = lambda size: rng.integers(0, 2, (K, size)) - rng.integers(0, 2, (K, size))


def norm_bound(shape, bits=128, net=True):
    """x with Pr[largest eigenvalue of R D R^T > x] <= 2^-bits, for D = diag(rho^2): each <r, u> has E exp(a <r, u>^2) <= (1 - a)^(-1/2)."""
    top = max(r * r for _, r in shape)

    def at(eps):
        need = bits * log(2) + net * K * log(1 + 2 / eps)
        f = lambda a: (need - sum(n * log(1 - a * r * r) for n, r in shape) / 2) / a
        return minimize_scalar(f, bounds=(1e-6 / top, 0.999 / top), method="bounded").fun / (1 - 2 * eps * net)

    return min(at(e) for e in np.arange(0.02, 0.3, 0.01))


def bar(variance, bits=20):
    """The mean square that K independent values of this variance proxy pass with chance at most 2^-bits."""
    return variance * brentq(lambda x: K * (x - 1 - log(x)) / 2 - bits * log(2), 1.001, 5)


def keeps(square, noise, bits=40):
    """The largest entry and the norm that a key keeps if it passes the bar, but for 2^-bits, beside honest screens of this total variance."""
    many = max(c for c in range(K) if binom.cdf(c - 1, K, 0.5) <= 2.0 ** -bits)
    top = 21800
    assert many == 73 and many * (top / 2) ** 2 > K * square

    def chance(b):
        def f(w):
            s = w + noise
            p = sqrt(w / (s + b * b / 2)) + sqrt(2 * pi * w) / Q + sqrt(w / s) * erfc(pi * sqrt(2 * s) * (1 / (2 * top) - 1 / Q))
            return K * (square / (2 * w) + log(p)) / log(2)
        return minimize_scalar(f, bounds=(0.05 * square, 50 * square), method="bounded").fun

    return top, brentq(lambda b: chance(b) + bits, 1, 1e6)


ok, bound = True, {f: norm_bound(s) for f, s in SHAPES.items()}
print("1. format | bound on the largest eigenvalue at 2^-128 | largest of 20 samples | control, the bound for one direction at 2^-20")
for f, shape in SHAPES.items():
    d = np.concatenate([np.full(n, r) for n, r in shape])
    seen = max(np.linalg.norm(project(len(d)) * d, 2) ** 2 for _ in range(20))
    ok = ok and norm_bound(shape, 20, False) < seen < bound[f]
    print("  %d | %.0f | %.0f | %.0f" % (f, bound[f], seen, norm_bound(shape, 20, False)))

print("2. format, T of N, h | room in the budget | deviation of a screen; budget with the look | root of the bar | largest entry; norm of a passing key | an honest key's norm")
found = {}
for f, t, n, h, screen in ((87, 13, 19, 2, 1050), (87, 13, 19, 3, 1050), (87, 13, 19, 4, 1050), (87, 17, 25, 2, 900), (87, 17, 25, 3, 900), (87, 17, 25, 4, 900),
                           (87, 17, 25, 5, 900)):
    k = KEYS[t, n, h]
    used = float(max(k.budget(r) for _, r in SHAPES[f]))
    honest = 1.1 * sum(c * n * (float(k.alpha[1]) * r * r / k.m ** 2 + W + 1 / 12) for c, r in SHAPES[f])
    square = ceil(sqrt(bar(n * screen ** 2 + honest / 2)) / 100) ** 2 * 100 ** 2
    variances = [n * (float(k.alpha[1]) * r * r / k.m ** 2 + W + 1 / 4) for _, r in SHAPES[f]]
    tail = min(-a * 1.5 * honest / 1.1 - sum(c * log(1 - 2 * a * v) for (c, _), v in zip(SHAPES[f], variances)) / 2 for a in np.linspace(0.01, 0.45, 45) / max(variances))
    ok = ok and tail < -100 * log(2) and bar(n * screen ** 2 + 1.5 * honest / 2.2) <= square
    found[f, t, h] = square, *keeps(square, t * screen ** 2)
    ok = ok and found[f, t, h][2] < 15000 and used + bound[f] / (k.m * screen ** 2 - 4) <= 1 < used + bound[f] / (k.m * (0.8 * screen) ** 2)
    print("  %d, %d of %d, %d | %.5f | %d; %.5f | %d | %.0f; %.0f | %.0f" % (f, t, n, h, 1 - used, screen, used + bound[f] / (k.m * screen ** 2 - 4), sqrt(square),
                                                                      *found[f, t, h][1:], sqrt(honest / 1.1)))
price = max(m * (K * 2.0 ** divergence(x * x) + 2.0 ** -118.1) for m, x in ((7, 1050), (9, 900)))
ok = ok and price < 2.0 ** -80
print("  control: with screens narrower by a fifth each budget passes 1. The screens add 2^%.1f to the price of exact draws" % log2(price))

wide_first = norm_bound(((1280, 7.2), (1536, 1.475)))
print("  on ML-DSA-65 at 13 of 19, h = 4: the bound on the eigenvalue is %.0f, and a screen needs %.0f" % (wide_first, sqrt(wide_first / 7 / (1 - float(KEYS[13, 19, 4].budget(1.475))))))
print("3. T of N, h | kB sent; received, at most: plain; tied")
for t, n, h in ((13, 19, 2), (13, 19, 4), (17, 25, 2), (17, 25, 3), (17, 25, 4), (17, 25, 5)):
    plain, tied = generation(n, h, 736 * 8 + 32, 736 * 7 * (n - t)), generation(n, h, 736 * 9 + 32 + 128, 736 * 16 * (n - t))
    ok = ok and ((t, h) != (17, 3) or [round(x / 1e3) for x in plain] == [98, 356])
    print("  %d of %d, %d | %.0f; %.0f | %.0f; %.0f" % (t, n, h, *(x / 1e3 for x in plain + tied)))

_steer, _mldsa = rime("_steer"), rime("_mldsa")
ps, row = _mldsa.SETS[87], ROWS[13].line.row
_steer.FILTER.update({87: 1507})
ahat = _mldsa.expand_a(ps, bytes(32))
image = lambda s: (_mldsa.mat_vec(ahat, s[:1792] % Q, _mldsa.ZETAS) + s[1792:]) % Q


def passes(extra, trials=400):
    s = np.rint(rng.standard_normal(3840) * 15 + extra).astype(np.int64)
    t1, t0 = _mldsa.power2round(image(s))
    pk, steer, count = _mldsa.pk_encode(bytes(32), t1), _steer.Key(ps, ahat, t0, row.dev2, flips=6), 0
    for _ in range(trials):
        y = np.rint(rng.standard_normal(3840) * np.repeat([row.dev1, row.dev2], [1792, 2048])).astype(np.int64)
        offset, w1, ctilde, c = _steer.steer(steer, _mldsa.message_hash(pk, b"", rng.bytes(16)), image(y))
        count += bool(_steer.combine(ps, ahat, t1, w1, ctilde, c, (offset + y[:1792] + _mldsa.times(c, s[:1792] % Q)) % Q))
    return count / trials


def shaped(kind, b):
    e = np.zeros(3840)
    if kind == "spread":
        e[1792:] = rng.standard_normal(2048)
    if kind == "one polynomial":
        e[2048:2304] = rng.standard_normal(256)
    if kind == "one root":
        e[2048:2304] = np.cos(pi * 37 * np.arange(256) / 256)
    if kind == "one entry":
        e[2100] = 1
    if kind == "first part":
        e[:256] = rng.standard_normal(256)
    return e * b / np.linalg.norm(e)


b = 15000
seen = {"honest": passes(0), **{x: passes(shaped(x, b)) for x in ("spread", "one polynomial", "one root", "one entry", "first part")}}
long = passes(shaped("spread", 12 * b), 100)
wide = lambda r, d0, by: format_pass(r.fmt, r.dev1, sqrt(r.dev2 ** 2 + 60 * (by * b) ** 2 / (1792 if d0 else 2048)), d0)
falls = [100 * (wide(x.line.row, x.line.dev0, 0) - wide(x.line.row, x.line.dev0, 1)) for x in ROWS[:3] + ROWS[4:14]]
ok = ok and max(falls[:10]) < 1 and max(falls) < 1.6
ok = ok and min(seen.values()) > seen["honest"] - 0.15 and long < 0.2
print("4. The format's pass at the deviations of row 14, 400 sums each, with errors for one key, at the bound %.0f: %s; control, twelve times the bound: %d of 100"
      % (b, ", ".join("%s %.3f +- %.3f" % (x, p, sqrt(p * (1 - p) / 400)) for x, p in seen.items()), round(100 * long)))
print("   points by which the model's pass falls on rows 1 to 3 and 5 to 14, with the excess off the centred polynomial: " + ", ".join("%.2f" % x for x in falls))


def weights(points, at):
    return [np.prod([Fr(at - y, x - y) for y in points if y != x]) for x in points]


def run(cheat, screened, n=25, t=17):
    """One key generation on points. Party 0 may cheat. Returns whether the tests pass, and whether parties 1 to T rebuild a short key."""
    lag = lambda points, at: np.array([w.numerator * pow(w.denominator, -1, Q) % Q for w in weights(points, at)], np.int64)
    parts = np.rint(rng.standard_normal((n, 3840 + K)) * np.repeat([3, 900], [3840, K])).astype(np.int64)
    if cheat == "kernel":
        x = np.rint(rng.standard_normal(1792) * 3).astype(np.int64)
        parts[0, :3840] += np.r_[x, -image(np.r_[x, np.zeros(2048, np.int64)])]
    if cheat == "long":
        parts[0, 1792:3840] += np.rint(shaped("spread", 3 * b)[1792:]).astype(np.int64)
    share = np.zeros((n, 3840 + K), np.int64)
    for i in range(n):
        values = np.vstack([parts[i] % Q, rng.integers(0, Q, (t - 1, 3840 + K))])
        share += np.array([lag(range(t), j + 1) @ values % Q for j in range(n)])
    if cheat == "apart":
        x = rng.integers(0, Q, 1792)
        share[5, :3840] += np.r_[x, -image(np.r_[x, np.zeros(2048, np.int64)])]
    share %= Q
    r = project(3840)
    opened = np.array([np.r_[image(f[:3840]), (r @ f[:3840] + f[3840:]) % Q if screened else []] for f in share]).astype(np.int64)
    degree = all((lag(range(1, t + 1), j + 1) @ opened[:t] % Q == opened[j]).all() for j in range(t, n))
    centred = lambda v: (v + Q // 2) % Q - Q // 2
    size = not screened or (centred(lag(range(1, t + 1), 0) @ opened[:t, 2048:] % Q) ** 2).sum() <= K * found[87, 17, 4][0]
    key = centred(lag(range(2, t + 2), 0) @ share[1:t + 1, :3840] % Q)
    return bool(degree and size), bool(np.linalg.norm(key) < b)


out = {(c, s): run(c, s) for c in ("none", "kernel", "long", "apart") for s in (True, False)}
ok = ok and out["none", True] == (True, True) and all(not out[c, True][0] and out[c, False] == (True, False) for c in ("kernel", "long", "apart"))
print("5. cheat | tests pass, with the projection; with images alone | T honest parties hold a key under the bound")
for c in ("none", "kernel", "long", "apart"):
    print("  %s | %s; %s | %s" % (c, out[c, True][0], out[c, False][0], out[c, False][1]))
print("all checks and controls hold" if ok else "FAILED")
