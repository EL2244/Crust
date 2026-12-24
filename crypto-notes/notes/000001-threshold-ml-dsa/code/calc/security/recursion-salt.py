#!/usr/bin/env python3
"""How long a salt and how wide a capacity the inner game needs, under each ideal bound, with controls.

Use: python3 recursion-salt.py

All sizes and chances are base-2 logarithms. Prices in gates are estimates, and security/recursion-inner-game.md defines them.
The sizes of the player, the honest counts and the floor are values that we take. For two layers on registered keys and up to
2^50 honest aggregates they lie above the counts of aggregate/reduction-costs.py and recursion-calls.py.
"Main" is proofs/aggregate.md and "advice" is proofs/aggregate-precomputation.md.
"""
from fractions import Fraction
from math import ceil, e, log, log2, pi, sqrt

NONE = -1e9          # the logarithm of zero
LE = log2(e)


def add(*xs):
    top = max(xs)
    return top if top < NONE / 2 else top + log2(sum(2.0 ** (x - top) for x in xs))


def roots(*xs):      # (sum of square roots) squared
    return 2 * add(*[x / 2 for x in xs])


BUILT = dict(kappa=218, digest=448, chain=507, salt=443, starts=6, key=256)
BLOCKS, LIST = 13, log2(16320)               # longest chain in calls (recursion-chains.py); longest list in keys
HONEST, DRAWN = 85, 54                       # honest calls, drawn salts
SIZE = dict(run=5, deep=12, filing=20.3)     # the player's gates and depth over the attacker's; gates to file a call (recursion-sizes.py)
FLOOR = [50, 67]                             # max(2^-50, U 2^-67)
CLASSICAL = [(None, 143)]
QUANTUM = [(40, 157 - 40), (64, 157 - 64), (96, 157 - 73)]   # cap on depth, and the gates at which key search reaches 1
# Gates, quantum gates and depth of a call of the inner hash, then of the salt hash
PRICE = {"whole": (16.2, 17.02, log2(63), 17.2, 18.02, log2(126)), "gate": (0,) * 6, "mixed": (0, 0, 0, 17.2, 18.02, log2(126))}
BOTH = ("whole", "gate")


def sizes(g, cap, reading, text="attacker"):
    """What an attacker of 2^g gates gives the inner player."""
    call, qcall, layer, scall, sqcall, slayer = PRICE[reading]
    fixed = add(109.3, HONEST + SIZE["filing"], 102)   # honest work, filing of honest calls, extractor
    gates = add(g + log2(SIZE["run"] + 2 ** (SIZE["filing"] - 17.2)), fixed)
    s = dict(m=add(g + 10, 30) if text == "attacker" else gates + 10 if text == "player" else text,
             Qc=add(gates - call, HONEST), Rc=add(g - scall, DRAWN), gates=gates, cap=cap)
    if cap is not None:
        s["Qq"] = g + log2(SIZE["run"]) - qcall
        s["d"] = min(cap + log2(SIZE["deep"]) - layer, s["Qq"])
        s["Rq"] = g - sqcall
        s["dR"] = min(cap - slayer, s["Rq"])
    return s


def share(g, top, keys):
    """The yardstick: a quarter of the floor plus a sixteenth of the chance of key search."""
    return add(max(-FLOOR[0], keys - FLOOR[1]), g - top - 2) - 2


# ---- bounds with no advice ----
def function0(Q, p):                          # main, Lemma 6
    return add(Q - p["kappa"], log2(161) + 2 * Q - p["digest"] - 1)


def permutation0(Q, R, p):                    # Theorem G1
    return add(Q - p["kappa"], 2 * Q + 1 - p["digest"], 2 * Q - p["chain"], R + 1 + p["starts"] + Q - p["chain"])


def layered(Q, d, Qc, p, old=NONE, two=1):    # main, Appendix B, for the inner proof; "old" entries raise two counts
    dg, nb, rounds = -p["digest"], 41243424, 911
    l2, r0 = log2(160 * nb + 3) + dg, (dg + log2(nb)) / 2

    def amp(k):
        xi = add(roots(k, log2(rounds) + add(Q, Qc, old) - p["chain"]), l2 + add(Q - 1, Qc))
        return add((two + d + Q + xi) / 2, Q + add(l2 / 2, log2(pi) + r0))
    t = [amp(-p["kappa"]), amp(NONE), r0 + (Qc + Q) / 2, (Qc + add(-p["kappa"], 1 + old - p["chain"])) / 2,
         (log2(161 * (2 * (nb + rounds + 1) + 4)) + Qc + add(Q, Qc - 1) + dg) / 2]
    top = max(t)
    a1, a0, a3, lam, y = [2.0 ** (x - top) for x in t]

    def psi(u, v):
        a, b = 2.0 ** u, 2.0 ** v
        f = 1 + a + b
        return (f + b) * a1 + a * a0 + f * a3 + sqrt(f * (1 + b) * lam * lam / a + f * f * y * y / b)
    u, v, step = 0.0, -4.0, 4.0               # each pair (a, b) gives a valid bound, so a rough search errs on the safe side
    best = psi(u, v)
    while step > 0.05:
        near = min((psi(u + i * step, v + j * step), i, j) for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1)))
        if near[0] < best * (1 - 1e-9) and abs(u) < 60 and abs(v) < 60:
            best, u, v = near[0], u + near[1] * step, v + near[2] * step
        else:
            step /= 2
    return 2 * (top + log2(best))


def steer(c, d, q):                           # main, Lemma 7
    return roots(c, 2 + d + q)


def salts(s, hashed):
    if not hashed:
        return DRAWN
    return s["Rc"] if s["cap"] is None else steer(s["Rc"], s["dR"], s["Rq"])


# ---- bounds against m bits of advice ----
def known(s, p, hashed):
    """Advice as the known generic attacks use it: one salt for each bit, or one chain of BLOCKS calls."""
    quantum = s["cap"] is not None
    plain = layered(s["Qq"], s["d"], s["Qc"], p) if quantum else function0(s["Qc"], p)
    calls = steer(s["Qc"], s["d"], s["Qq"]) if quantum else s["Qc"]
    return roots(plain, s["m"] + salts(s, hashed) - p["salt"], BLOCKS + s["m"] + calls - p["chain"])


def presampling(s, p, hashed, permutation):
    Q, R = s["Qc"], salts(s, hashed)
    fixed = add(s["m"], 8) + Q + (log2(6) if permutation else 0)
    plain = permutation0(Q, R, p) if permutation else function0(Q, p)
    return add(1 + add(plain, fixed + R - p["salt"], fixed + Q - p["chain"]), -127)


def bracket(Q, e0, e1, xi):
    # The theorems hold for any larger round error, which helps where collisions of digests lead.
    return min(LE * (1 + 2 ** min(e1 + Q - x, 20)) + add(Q + x, xi) for x in (e0, add(e0, e1 + Q - 1), add(e0, e1 + Q)))


RUNS = (log(2), 1, 1.5, 2)                    # J = t m runs cost a factor 2^(1/t)


def function(s, p, hashed, marks=None):
    """Advice, Theorem 5.2, and Theorem 5.4 if "marks" gives the expected number of marked keys."""
    Q, R, best = s["Qc"], salts(s, hashed), 0
    for t in RUNS:
        J = s["m"] + log2(t)
        lead = 1 / t + log2(2 ** J + 1) / 2 ** J if J < 60 else 1 / t
        e0, e1 = add(-p["kappa"], 1 + J + Q - p["chain"]), log2(161) - p["digest"]
        for j in ([0] if marks is None else range(1, 200)):
            xi, y = J + R - p["salt"], NONE
            if j:
                y = LE + p["salt"] - J + j * (LE + J + R - log2(j) - p["salt"])
                if y >= 0:
                    continue
                xi = add(xi, log2(j) + J + LIST + marks - p["key"])
            best = min(best, lead + add(bracket(Q, e0, e1, xi), y))
            if y < -250:
                break
    return best


def permutation(s, p, hashed):
    """Advice, Theorem 5.5."""
    Q, R, best = s["Qc"], salts(s, hashed), 0
    mean = LE + Q + min(0, p["starts"] + p["salt"] - p["chain"])
    tries = [mean + c for c in (0.05, 0.2, 1)] if mean > 9 else [log2(h) for h in range(1, 2000)]
    for t in RUNS:
        J = s["m"] + log2(t)
        lead = 1 / t + log2(2 ** J + 1) / 2 ** J if J < 60 else 1 / t
        e0 = add(-p["kappa"], 1 + J + Q - p["chain"], add(R, 0) + p["starts"] - p["chain"])
        for h in tries:
            y = (mean - h) * 2.0 ** min(h, 25)
            if y >= 0:
                continue
            best = min(best, lead + add(bracket(Q, e0, 2 - p["digest"], add(0, h) + J + R - p["salt"]), y))
            if y < -260:
                break
    return best


def quantum(s, p, hashed, two=1, chained=True):
    """Advice, Theorems 9.2 and 9.3 at J = m, with the counts of chaining values raised by m Q old entries."""
    old = s["m"] + add(s["Qq"], s["Qc"])
    return 1 + roots(layered(s["Qq"], s["d"], s["Qc"], p, old if chained else NONE, two), old + salts(s, hashed) - p["salt"])


def three_lines(s, p, hashed):
    """The leading terms that the text prints for classical players."""
    m, Q, R = s["m"], s["Qc"], salts(s, hashed)
    return 1 + LE + add(Q - p["kappa"], 1 + m + 2 * Q - p["chain"], m + R - p["salt"], 1 + LE + m + R + Q + p["starts"] - p["chain"])


# ---- searches ----
def room(bound, lines, reading, games, keys=28, text="attacker", step=1.0):
    """The least gap in bits from games * bound up to the share, over all sizes of attacker up to the top of each line."""
    gap = 1e9
    for cap, top in lines:
        g = 0.0
        while True:
            gap = min(gap, share(g, top, keys) - games - bound(sizes(g, cap, reading, text)))
            if g >= top:
                break
            g = min(top, g + (step if g >= top - 60 else 5))
    return gap


def least(name, bound, lines, reading, games, base, low=100, high=700, tie=False, **kw):
    def ok(v):
        p = dict(base, **{name: v})
        if tie:
            p["salt"] = v - 64                # the format keeps one lane for tag, domain and length
        return room(lambda s: bound(s, p), lines, reading, games, **kw) >= 0
    if not ok(high):
        return None
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (low, mid) if ok(mid) else (mid, high)
    return high


def level(bound, cap, reading, games, text="attacker"):
    """The size of attacker at which games * bound reaches 1."""
    low, high = 60.0, 300.0
    while high - low > 0.01:
        mid = (low + high) / 2
        low, high = (mid, high) if games + bound(sizes(mid, cap, reading, text)) < -1e-6 else (low, mid)
    return low


def gamma(W, c):
    rate = 1 / (c * W)
    return -log2(rate) - (W - 1) * log2(1 - rate), log2(rate)


ROWS = [("known attacks", known, CLASSICAL + QUANTUM, False),
        ("presampling, function", lambda s, p, h: presampling(s, p, h, False), CLASSICAL, False),
        ("presampling, permutation", lambda s, p, h: presampling(s, p, h, True), CLASSICAL, True),
        ("direct, function", function, CLASSICAL, False),
        ("direct, permutation", permutation, CLASSICAL, True),
        ("quantum, function", quantum, QUANTUM, False)]


def pair(f):
    return "; ".join(str(f(r)) for r in BOTH)


def table(games, text, base):
    print("  %-26s %10s %10s %10s %14s %14s" % ("", "drawn", "hashed", "capacity", "room, drawn", "room, hashed"))
    for name, fn, lines, perm in ROWS:
        high = base["chain"] - base["starts"] - 8 if perm else 700
        cells = [pair(lambda r: least("salt", lambda s, p: fn(s, p, h), lines, r, games, base, 150, high, text=text)) for h in (False, True)]
        cells.append(pair(lambda r: 5 + least("chain", lambda s, p: fn(s, p, True), lines, r, games, dict(base, salt=900), 250, 700, perm and fn is permutation, text=text)))
        cells += [pair(lambda r: "%+.1f" % room(lambda s: fn(s, base, h), lines, r, games, text=text, step=0.5)) for h in (False, True)]
        print("  %-26s %10s %10s %10s %14s %14s" % (name, *cells), flush=True)


def checks():
    good = True

    def show(text, holds, must):
        nonlocal good
        good &= holds == must
        print("  %-92s %s" % (text, ("holds" if holds else "fails") + (", as it must" if holds == must else ", which is wrong")))
    W, rate = 6, Fraction(1, 6)
    chance = lambda good: sum(rate ** bin(x).count("1") * (1 - rate) ** (W - bin(x).count("1")) for x in range(2 ** W) if good(x))
    meets = lambda good: abs(-log2(chance(good)) - gamma(W, 1)[0]) < 1e-12      # a count over all planted sets against gamma()
    show("planting: one given address of six is planted alone with chance rate (1 - rate)^5", meets(lambda x: x == 1), True)
    show("control: that chance reaches the rate itself", meets(lambda x: x & 1), False)
    show("the factor at rate 1/(c W) is under e^(1/c) c W", all(gamma(W, c)[0] < log2(c * W) + LE / c for W in (2, 192, 4080) for c in (1, 16)), True)
    show("control: it is under c W", gamma(4080, 1)[0] < log2(4080), False)
    hand = ceil(log2(e * log(2) * e) + 153 + (143 - 17.2) + 28 + 4)      # m R 2^-salt at the top of the classical line
    at = lambda v: room(lambda s: function(s, dict(BUILT, salt=v), True), CLASSICAL, "whole", 28) >= 0
    show("a count by hand gives %d bits for a hashed salt, and the direct bound holds there" % hand, at(hand), True)
    show("control: it holds one bit lower", at(hand - 1), False)
    s = sizes(117, 40, "whole")
    lead, full = 1 + s["d"] + s["Qq"] - 218, layered(s["Qq"], s["d"], s["Qc"], BUILT)
    show("the layered bound lies within a bit above its leading term 2 d' Q kappa (depth 2^40, top)", 0 <= full - lead < 1, True)
    show("control: the same with rounds of 2^-330, where collisions lead", 0 <= layered(s["Qq"], s["d"], s["Qc"], dict(BUILT, kappa=330)) - (lead - 112) < 1, False)
    gap = [three_lines(x, BUILT, h) - max(function(x, BUILT, h), permutation(x, BUILT, h))
           for x in (sizes(g, None, r) for g in range(0, 144, 11) for r in BOTH) for h in (False, True)]
    show("the printed leading terms lie above both direct bounds at all sizes", min(gap) >= 0, True)
    gap = [three_lines(x, dict(BUILT, starts=NONE), True) - permutation(x, BUILT, True) for x in (sizes(143, None, r) for r in BOTH)]
    show("control: the same with no term for starting states", min(gap) >= 0, False)
    return good


def main():
    print("Checks")
    assert checks()
    print("\nPlanting at a random set: log2 of the factor on hops and inner game, and of the extra factor on forgers")
    for W in (192, 240, 960, 1008, 4032, 4080):
        print("  W = %4d: " % W + ";  ".join("rate 1/(%d W): %.2f, %.2f" % (c, gamma(W, c)[0], sum(gamma(W, c))) for c in (1, 4, 16)))
    print("Places that one world can open, (L + W)/25,590, and log2 of W over it")
    for name, words, W in (("ring", 2928, 4080), ("module", 10272, 4032)):
        n = (64 * words + W) / 25590
        print("  %s digest: L = %d bits, %.2f places, %.2f; at 180 bits for each place, %.2f" % (name, 64 * words, n, log2(W / n), log2(W * 180 / (64 * words))))
    for name, size, W in (("ring", 936225, 4080), ("module", 1001377, 4032)):
        n = (8 * size + W) / 25590
        print("  a whole inner proof, %s digest: %d bytes, %.0f places, %.2f" % (name, size, n, log2(W / n)))
    rate = 1 / (16 * 4032)
    print("At rate 1/(16 * 4,032) and 1,024 keys: %.2f, %.2f" % (-log2(rate) - 1023 * log2(1 - rate), -1023 * log2(1 - rate)))
    batches = 143 - 17.2 + log2(2 * 960) - 65
    print("Named form, 960 positions, 2^65 samples for a trapdoor: 2^%.1f batches, factor 4.04 n U = 2^%.1f and 2^%.1f" % (batches, log2(4.04) + batches + 10, log2(4.04) + batches + 28))
    G, rate = gamma(4080, 16)
    print("\nLeast salt and capacity in bits, and room at 443 and 512. Cells: price of a whole call; one call for each gate")
    print("2^28 keys and games, advice of 2^10 g + 2^30 bits for an attacker of g gates")
    table(28, "attacker", BUILT)
    print("The same with 2^%.1f games" % G)
    table(G, "attacker", BUILT)
    print("2^28 games, with all gates of the player counted as text")
    table(28, "player", BUILT)
    print("  quantum, hashed, with 2^%.1f games: " % G + pair(lambda r: least("salt", lambda s, p: quantum(s, p, True), QUANTUM, r, G, BUILT, 150, text="player")))
    print("\nRoom of hashed salts at other lengths, 2^28 games")
    for salt in (320, 384):
        print("  %d bits: " % salt + ",  ".join("%s %s" % (n, pair(lambda r: "%+.1f" % room(lambda s: fn(s, dict(BUILT, salt=salt), True), l, r, 28))) for n, fn, l, _ in ROWS if "presampling" not in n))
    print("  drawn, 320 bits, quantum: " + pair(lambda r: "%+.1f" % room(lambda s: quantum(s, dict(BUILT, salt=320), False), QUANTUM, r, 28)))
    print("Inner hash at one call for each gate, salt hash at its whole price: least hashed salt, and room at 443 and 512")
    print("  " + ",  ".join("%s %s, %+.1f" % (n, least("salt", lambda s, p: fn(s, p, True), l, "mixed", 28, BUILT, 150, 493), room(lambda s: fn(s, BUILT, True), l, "mixed", 28)) for n, fn, l, _ in ROWS))
    print("Direct bound for a permutation by the count of starting states: room at 443 and 512, least capacity")
    for n in (6, 17, 64):
        b = dict(BUILT, starts=n)
        print("  2^%d states: %s;  %s" % (n, pair(lambda r: "%+.1f" % room(lambda s: permutation(s, b, True), CLASSICAL, r, 28)),
              pair(lambda r: 5 + least("chain", lambda s, p: permutation(s, p, True), CLASSICAL, r, 28, b, 250, 700, True))))
    print("Quantum row with the constant 10 in place of 2: room " + pair(lambda r: "%+.1f" % room(lambda s: quantum(s, BUILT, True, log2(10)), QUANTUM, r, 28))
          + ", drawn " + pair(lambda r: "%+.1f" % room(lambda s: quantum(s, BUILT, False, log2(10)), QUANTUM, r, 28)))
    long = dict(BUILT, salt=900)
    for key in ("kappa", "digest"):
        print("Least %s: classical %s, quantum %s" % (key, pair(lambda r: least(key, lambda s, p: function(s, p, True), CLASSICAL, r, 28, long)),
              pair(lambda r: least(key, lambda s, p: quantum(s, p, True), QUANTUM, r, 28, long))))
    print("A salt hash that the advice reads (Theorem 5.4): least salt %s; least entropy of a key hash:" %
          pair(lambda r: least("salt", lambda s, p: function(s, p, True, 0), CLASSICAL, r, 28, BUILT, 150)))
    for name, marks, games in (("one mark, 2^28 games", 0, 28), ("marks drawn by the game at the rate of planting", 28 + rate, G), ("marks picked by the player", 28, G)):
        print("  %s: %s" % (name, pair(lambda r: least("key", lambda s, p: function(s, p, True, marks), CLASSICAL, r, games, BUILT, 100, 400))))
    print("\nOther routes: least round error in bits")
    wide = dict(BUILT, salt=1500, digest=1500, chain=1500)
    print("  all calls quantum and in series, 10 Q^2 kappa: " + "; ".join(str(least("kappa", lambda s, p: log2(10) + 2 * add(s["Qq"], s["Qc"]) - p["kappa"], QUANTUM, "whole", x, wide)) for x in (28, G)))
    every = lambda s, p: layered(s["gates"], min(s["cap"] + log2(SIZE["deep"]), s["gates"]), s["Qc"], p)
    print("  every gate of the player a quantum call: " + "; ".join(str(least("kappa", every, QUANTUM, "gate", x, wide)) for x in (28, G)))
    print("  measure and reprogram on the salt hash: %d" % least("kappa", lambda s, p: 2 * add(1 + s["Rq"], 0) + quantum(s, p, False, chained=False), QUANTUM, "whole", 28, wide))
    s = sizes(117, 40, "whole")
    half = share(117, 117, 28) - 28 - 1
    print("  a salt hash of small range needs a salt of %d bits" % ceil(1 + s["m"] + add(s["Qq"], s["Qc"]) + log2(27) + 3 * add(s["Rq"], s["Rc"]) - 2 * half))
    print("\nIn the units of Table 1 of the main proof (advice, calls and salts all equal to the work), at 1,024 and 16,128 keys")
    U = [log2(1024), log2(16128)]
    row = lambda text, f: print("  %-78s %s" % (text, "; ".join("%.1f" % f(u) for u in U)))
    row("list", lambda u: 181.0 - u)
    row("steering a hashed salt, m R 2^-443", lambda u: (443 - u) / 2)
    row("chaining values, proved, m Q^2 2^-507", lambda u: (507 - u) / 3)
    row("  with the constant 4e", lambda u: (507 - u - log2(4 * e)) / 3)
    row("  advice, in log2 bits, from which it binds before the list", lambda u: 507 - u - log2(4 * e) - 2 * (181.0 - u))
    row("starting states, proved, m R Q 2^6 2^-507", lambda u: (507 - BUILT["starts"] - u) / 3)
    row("  with the constant 4e^2", lambda u: (507 - BUILT["starts"] - u - log2(4 * e * e)) / 3)
    row("  advice from which it binds before the list", lambda u: 507 - BUILT["starts"] - u - log2(4 * e * e) - 2 * (181.0 - u))
    row("known attack on chains of 2^13 calls, m Q 2^13 2^-507", lambda u: (507 - BLOCKS - u) / 2)
    row("bound for collisions with no inverse, m^2 Q^3 2^13 2^-1014", lambda u: (1014 - BLOCKS - u) / 5)
    for r in BOTH:
        s = sizes(143, None, r)
        print("  top of the classical line, %s: m %.1f, Q %.1f, R %.1f, Q kappa %.1f, 2 m Q^2 2^-507 %.1f" % (r, s["m"], s["Qc"], s["Rc"], s["Qc"] - 218, 1 + s["m"] + 2 * s["Qc"] - 507))
    print("\nGates at which 1,024 inner games reach 1, drawn salts (AES-192: 207, 181, 157; list of 1,024 keys: 193.8, 181.8, 179.9)")
    plain = lambda s: function0(s["Qc"], BUILT) if s["cap"] is None else layered(s["Qq"], s["d"], s["Qc"], BUILT)
    ideal = lambda s: max(function(s, BUILT, False), permutation(s, BUILT, False)) if s["cap"] is None else quantum(s, BUILT, False)
    for name, fn, text in (("no advice", plain, "attacker"), ("known attacks", lambda s: known(s, BUILT, False), "attacker"),
                           ("ideal bounds, advice 2^64", ideal, 64), ("ideal bounds, advice 2^96", ideal, 96), ("ideal bounds, advice 2^10 g", ideal, "attacker")):
        print("  %-30s " % name + ",  ".join("%s %s" % (c or "classical", pair(lambda r: "%.1f" % level(fn, c, r, 10, text))) for c in (None, 40, 64)))
    def longest(bound, cap, r, target):
        low, high = 30.0, 250.0
        if level(bound, cap, r, 10, low) < target:
            return "none"
        while high - low > 0.05:
            mid = (low + high) / 2
            low, high = (mid, high) if level(bound, cap, r, 10, mid) >= target else (low, mid)
        return "2^%d" % low
    for name, h in (("drawn", False), ("hashed", True)):
        bound = lambda s: max(function(s, BUILT, h), permutation(s, BUILT, h)) if s["cap"] is None else quantum(s, BUILT, h)
        print("  longest advice at which the level stays at 193.8, 181 and 157, %s salts: " % name
              + ",  ".join("%s %s" % (c or "classical", pair(lambda r: longest(bound, c, r, x))) for c, x in ((None, 193.8), (40, 181), (64, 157))))
    for x in (1, 2, 3):
        PRICE["slack"] = tuple(v - x * (i < 3) for i, v in enumerate(PRICE["whole"]))
        print("  calls of the inner hash at 2^-%d of their gates and depth, advice 2^96: " % x + ", ".join("%d %.1f" % (c, level(ideal, c, "slack", 10, 96)) for c in (40, 64)))
    PRICE["margins"] = (17, 20, 9, 18, 21, 10)   # the table of margins: half a call of SHA-3 in gates and in depth
    for name, fn, text in (("no advice", plain, "attacker"), ("advice 2^96", ideal, 96), ("advice 2^10 g", ideal, "attacker")):
        print("  at the prices of the table of margins, %s: " % name + ", ".join("%s %.1f" % (c or "classical", level(fn, c, "margins", 10, text)) for c in (None, 40, 64)))
    SIZE["filing"] = 27.2
    print("\nCalls filed by a sorting network, at 2^27.2 gates each for the levels and 2^26 for the sizes at category 1")
    for name, fn, text in (("no advice", plain, "attacker"), ("ideal bounds, advice 2^96", ideal, 96), ("ideal bounds, advice 2^10 g", ideal, "attacker")):
        print("  %-30s " % name + ",  ".join("%s %s" % (c or "classical", pair(lambda r: "%.1f" % level(fn, c, r, 10, text))) for c in (None, 40, 64)))
    print("  longest advice, drawn salts: " + ",  ".join("%s %s" % (c or "classical", pair(lambda r: longest(ideal, c, r, x))) for c, x in ((None, 193.8), (40, 181), (64, 157))))
    SIZE["filing"] = 26
    table(28, "attacker", BUILT)
    SIZE["filing"] = 20.3
    for FLOOR[:] in ([57, 80], [67, 94]):
        print("\nThe floor at max(2^-%d, U 2^-%d), from recursion-sizes.py" % tuple(FLOOR))
        table(28, "attacker", BUILT)


if __name__ == "__main__":
    main()
