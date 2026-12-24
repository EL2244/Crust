"""Terms of proofs/seed-engine-quantum-specified.md.

Run: python3 code/calc/variants/engine_quantum_specified.py
All terms are base-2 logarithms. Advantages are put to zero.
"""
import os
import random
from fractions import Fraction
from itertools import product
from math import comb, e, log2

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "engine_quantum_terms.py")).read().split("\ncontrols()")[0]
OLD, NEW = {}, {}
exec(SRC, OLD)
# the way back of Theorem 1 (c): the term ETA joins the root that holds the advantage against the stock signer
# Lemma 4: with deals N_k rises by the factor 2^MORE, since each deal may reach one honest holder only
exec(SRC.replace("add(e1, ek, rest, e0)", "add(e1, ek, rest, e0, ETA)").replace("add(ek, e0))))", "add(ek, e0, ETA))))")
     .replace("seeds, th = R + sets,", "seeds, th = R + sets + MORE,"), NEW)
assert SRC.count("add(e1, ek, rest, e0)") == 2 and SRC.count("add(ek, e0))))") == 1 and SRC.count("seeds, th = R + sets,") == 1
add, root, col, theta, up = (OLD[k] for k in ("add", "root", "col", "theta", "up"))
n, NS, NB, LQ, LP = OLD["N_"], OLD["NS"], OLD["NB"], OLD["LQ"], OLD["LP"]
NONE, done = -1e9, []


def say(good, text):
    done.append(bool(good))
    print("ok  " if good else "FAIL", text)


def spec(Q, D, deal, d=-512, k=-256):
    th = theta(Q, D, n)
    c = 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + add(Q, n) + d
    return add(c, 2 * n + d, n + th + d, th + k if deal else NONE)


def pair(Q, D, d=-512):
    s = add(Q, n)
    return add(1 + (D + Q + NS + d) / 2, (s + NS + d) / 2), add(n, s, NS - 1) + NS + d


print("1. the added terms, Q = 2^128, n = 2^%d, N_s = 2^%d" % (n, NS))
for D in (40, 64):
    x, ee = pair(128, D)
    print("  D 2^%d: Col %s, n Theta delta %s, eps_salt %s, with a deal %s; x_s %s, e_s %s" % (
        D, up(col(128, D, n)), up(n + theta(128, D, n) - 512), up(spec(128, D, False)), up(spec(128, D, True)), up(x), up(ee)))
say(abs(spec(128, 64, False) - col(128, 64, n)) < 0.01, "with no deal Col leads")

print("2. Table 4 of the lift: as printed; as specified; with a deal")
NAMES = ("static, oracle", "guess", "pads set late", "carrier, oracle", "carrier, PRF")
worst = {False: 0, True: 0}
for N, f in ((3, 1), (5, 2), (10, 3), (17, 8), (25, 8), (25, 12)):
    for D in (40, 64):
        x, ee = pair(128, D)
        NEW["ETA"] = root(x, ee)
        a, b = OLD["yedoma"](N, f, 128, D, False), {}
        for deal in (False, True):
            NEW["MORE"] = log2(N - f) if deal else 0
            b[deal] = NEW["yedoma"](N, f, 128, D, False)
        row = []
        for name, i in zip(NAMES, (1, 2, 3, 4, 6)):
            got = {}
            for deal in (False, True):
                y = b[deal][i] if i == 1 else root(x, add(ee, b[deal][i]))
                got[deal] = add(y, spec(128, D, deal))
                worst[deal] = max(worst[deal], got[deal] - a[i])
            row.append("%s %.2f %.2f" % (up(a[i]), got[False], got[True]))
        if (N, f) == (25, 8) or D == 64:
            print("  %d of %d, D 2^%d: %s" % (f, N, D, " | ".join(row)))
a = OLD["yedoma"](25, 8, 128, 64, False)
say([up(a[i]) for i in (1, 2, 3, 4, 6)] == ["-54.8", "-37.4", "-49.3", "-46.5", "-46.6"], "the row for 8 of 25 is the printed one")
print("  largest rise in bits with a deal: %.3f" % worst[True])
say(worst[False] < 2.0**-40 and worst[True] < 0.011, "under 2^-40 bit with own runs, and under 0.011 bit with a deal")
print("  cross term 2 x_s sqrt(Y) over Y, at the least entries: 2^%s at D 2^40, 2^%s at 2^64" % (up(1 + pair(128, 40)[0] + 78.9 / 2), up(1 + pair(128, 64)[0] + 56.4 / 2)))
for y, name in ((-56.4, "static on slots with no fold"), (-45.9, "erased keys, 8 of 25")):
    print("  %s, %.1f: a deal adds %.3f bit" % (name, y, add(y, spec(128, 64, True)) - y))


def dealt(N, f, Q, D, deals=None):
    """Pads set late, if all set-ups are dealt: no term for ML-KEM. Keys count at the first honest store, at R = 1,
    or, for the control, at the dealer, for 2^deals deals."""
    s, u = add(Q, n), (D + Q) / 2 - 128
    v, nct, seeds = s / 2 - 128, log2(N * (N - 1)), log2(N * comb(N - 1, f))
    if deals is not None:
        nct, seeds = deals + log2(comb(N, 2)), deals + log2(comb(N, f))
    lk = OLD["luck"]([OLD["CALL"]["Yedoma"], OLD["TREE"]], OLD["W"], OLD["NU"], Q, D, n, NS)
    rest = add(col(Q, D, n), OLD["QT"] + add(-256, -256, -11 * LQ), log2(1.02) + NB + OLD["LINK"], -256)
    x0, e0 = add(1 + (D + Q + n - 512) / 2, (s + n - 512) / 2), add(1 + 2 * n - 512, s + n - 512)
    x1 = add(1.5 + u, v + nct / 2, 1 + u, v + seeds / 2, x0)
    e1 = add(2 + n - 256, s + add(nct, seeds) - 256, 2 * add(nct, seeds) - 256, e0)
    x, ee = pair(Q, D)
    return add(spec(Q, D, True), root(x, add(ee, lk, root(x0, add(e0, root(x1, add(e1, rest)))))))


print("  all set-ups dealt, pads set late, 8 of 25: %.3f at D 2^40, %.3f at 2^64, rounded up %s and %s" % (
    dealt(25, 8, 128, 40), dealt(25, 8, 128, 64), up(dealt(25, 8, 128, 40)), up(dealt(25, 8, 128, 64))))
print("  control, keys counted at the dealer, D 2^40 and 2^64: %s" % "; ".join(
    "2^%d deals %s %s" % (k, up(dealt(25, 8, 128, 40, k)), up(dealt(25, 8, 128, 64, k))) for k in (40, 64, 80)))
say(dealt(25, 8, 128, 64, 80) > 64 + 128 - 225, "control: counted at the dealer, 2^80 dropped deals pass the search among challenges")
say(all(2 * m * m >= m * m + Fraction(m * m, 2) + comb(m, 2) for m in (2, 3, 10, 2**100)), "e_0 has room for equal salts among n")
print("  control, 2^20 deals whose labels name no set-up: %s at D 2^64" % up(20 + theta(128, 64, n) - 256))
print("  control, strings of 32 bytes behind the salts: N_s Theta 2^-256 is %s at D 2^64" % up(min(0, NS + theta(128, 64, n) - 256)))

print("3. two keys for the first coin, 256 bits")
rep, meet = 2 * 257 - 513, 257 + 125 - 512
print("  expected repeats 2^%d (the lift allows 2^%d); keys in a list of 2^125: 2^%d (the lift allows 2^%d)" % (rep, 2 * 260 - 513, meet, 260 + 125 - 512))
say(rep <= 7 and meet <= -127, "both lie under the counts at 260 bits")

print("4. the standard's seeds, with SHAKE256 as an oracle")
for D in (40, 64):
    th = theta(128, D, n)
    print("  D 2^%d: four terms %s; search among challenges %d" % (D, up(add(th - 255, th + 70 - 512)), D + 128 - 225))
print("  repeated rnd at 2^64 calls: %d" % (128 - 257))

print("5. opened coins for the folds")
L, rows = 32, 28
beta = log2(2**10 + 2**rows * (56 + 260))
mean = 260 + 1 - 252
tail = L + log2(L - mean - log2(e))
print("  tests 2^(2^%.3f); a test has 2^%d lucky replies with chance 2^-(2^%.3f)" % (beta, L, tail))
say(beta < 36.31 and tail > 36.42 and 2**tail - 2**beta > 256, "the union is under 2^-256")
say(not 2 ** (31 + log2(31 - mean - log2(e))) - 2**beta > 256, "control: 2^31 replies do not serve")
print("  2^%d batches, three rings, eight levels: %s" % (NB, up(NB + add(log2(3) + L - 256, log2(14 * 8) + add(-256, -11 * LQ, -26 * LP)))))

print("6. toy: a salt from two bits, a corruption after the salt, one query before and one after")


def real(a, b):
    out = {}
    for h in product(range(2), repeat=4):
        for s in range(4):
            view = (h[a], h[s], s, h[b if b < 4 else s])
            out[view] = out.get(view, 0) + Fraction(1, 64)
    return out


def wrapped(a, b, route):
    out = {}
    for h in product(range(2), repeat=4):
        for salt, s in product(range(2), range(4)):
            x = b if b < 4 else s
            view = (h[a], salt, s, salt if route and x == s else h[x])
            out[view] = out.get(view, 0) + Fraction(1, 128)
    return out


def dist(p, q):
    return sum(abs(p.get(k, 0) - q.get(k, 0)) for k in set(p) | set(q)) / 2


gap = max(dist(real(a, b), wrapped(a, b, True)) for a in range(4) for b in range(5))
bare = dist(real(0, 4), wrapped(0, 4, False))
print("  distance with the list %s, at most the share 1/4 of the early query; with no list %s" % (gap, bare))
say(gap <= Fraction(1, 4) and bare > Fraction(1, 4), "the list is needed once the bytes show")

print("7. toy: a sampler that reads on is the capped sampler on another function")
rnd = random.Random(3)


def ball(stream, cap):
    """Two places among four, by rejection; fewer if the cap is met."""
    c, at = [0, 0, 0, 0], 0
    for i in (2, 3):
        while True:
            if at == cap:
                return tuple(c)
            j, at = stream[at], at + 1
            if j <= i:
                break
        c[i], c[j] = c[j], 1
    return tuple(c)


streams = [[rnd.randrange(8) for _ in range(200)] for _ in range(500)]
short = {}
for t in product(range(8), repeat=4):
    short.setdefault(ball(t, 4), t)
over = [s for s in streams if sum(ball(s, 4)) < 2]
same = all(ball(short[ball(s, 200)] if s in over else s, 4) == ball(s, 200) for s in streams)
print("  %d of 500 streams pass the cap" % len(over))
say(same and over, "the changed function gives the same challenges under the cap")
print("%d of %d checks hold" % (sum(done), len(done)))
