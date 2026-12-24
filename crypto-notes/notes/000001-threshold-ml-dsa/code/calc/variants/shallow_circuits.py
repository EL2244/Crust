"""Shallow tables, a kit with no adder, and the rounds and bytes of a cold start on the engine on seeds.

Run:  python3 shallow_circuits.py   (about a minute)

Circuits run on bits. A gate keeps one sum of products. Masses are integers, and a round is one message through the coordinator.
"""
import contextlib
import io
import random
import sys
from math import ceil, comb, log2, sqrt
from pathlib import Path

import numpy as np
from mpmath import exp as mexp
from mpmath import mp, mpf

from _shallow import Circuit, Wire, alias, best, choice, keep_rows, options, run, table

mp.prec = 400
HERE, q, bad, rng, coins, LD = Path(__file__).resolve().parent, 8380417, [], np.random.default_rng(1), random.Random(1), np.longdouble
P = 330 * 2 ** 17 * q + 1
lg = lambda x: float(mp.log(x, 2))
within = lambda kind, w, t, outs, depth: min(x for x in best(options(kind, w, t, outs)) if x[1] <= depth)[2]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def gauss(var, mags, bits):
    norm = sum(mexp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    m = [int((1 + (x > 0)) * mexp(-mpf(x * x) / (2 * var)) / norm * 2 ** bits) for x in range(mags)]
    m[0] += 2 ** bits - sum(m)
    return m


def widths(p): return widths(p[1]) + widths(p[2]) if p[0] == "then" else [1 if p[0] == "bit" else widths(p[1])[0] + (1 if p[0] == "more" else widths(p[2])[0])]


print("1. The alias table of a place with its comparison in groups, masses in units of 2^-65: gates, products, rounds")
for index, n, variances in ((5, 60, (7, 9, 11)), (4, 61, ("2.6",))):
    opts = best(options("choice", index, n, index))
    got = [[run(x[2], gauss(mpf(v), 2 ** index, 65), index, n, rng) for v in variances] for x in opts]
    check(f"{2 ** index} magnitudes at the variances {variances}, exact masses: " + "; ".join("%d, %d, %d" % g[0][:3] for g in got) + f"; groups of the last form {widths(opts[-1][2])}",
          all(r[3] and r[0] == x[0] and r[2] == x[1] for g, x in zip(got, opts) for r in g))
check("control: with the product of the earlier groups left out, the masses are wrong", not run(within("choice", 5, 60, 5, 12), gauss(mpf(9), 32, 65), 5, 60, rng, wrong=True)[3])


# ---- the coin and the kit
def geometric(u, w, t, cap=None):
    """Masses of a digit of w bits with weights exp(-u j), or of min(E, cap), to the nearest step of 2^-(t + w) with the rest at 0."""
    x = [mexp(-u * j) for j in range(2 ** w)] if cap is None else [mexp(-u * j) * (1 - mexp(-u)) for j in range(cap)] + [mexp(-u * cap)] + [0] * (2 ** w - cap - 1)
    m = [int(v / sum(x) * 2 ** (t + w) + mpf(1) / 2) for v in x]
    m[0] += 2 ** (t + w) - sum(m)
    return m


class Coin:
    """E in steps of L / 2^n: fair low bits, digits (width, compared bits) from tables, and a top part of weight 2^low that is cut at cap."""

    def __init__(s, L, n, low, digits, cap, t):
        s.step, s.low, s.cap, s.t, s.parts, at = mpf(L) / 2 ** n, low, cap, t, [], low - sum(w for w, _ in digits)
        s.fair = at
        for w, b in digits:
            s.parts.append((at, w, b, geometric(s.step * 2 ** at, w, b)))
            at += w
        one = int(mexp(-s.step * 2 ** low) * 2 ** t + mpf(1) / 2)
        s.top = geometric(s.step * 2 ** low, cap.bit_length(), t, cap) if cap > 1 else [2 ** t - one, one]

    def tail(s, y):
        """Pr[E >= y], exactly."""
        if y <= 0:
            return mpf(1)
        t = mpf(2 ** s.fair - y % 2 ** s.fair) / 2 ** s.fair
        for at, w, _, m in s.parts + [(s.low, 99, 0, s.top)]:
            j = y >> at & (2 ** w - 1)
            t = (sum(m[j + 1:]) + (m[j] * t if j < len(m) else 0)) / mpf(sum(m))
        return t

    def error(s):
        """The largest relative error of a tail, over all integers up to cap 2^low, in 64-bit mantissas. More than one fair bit is bounded by a chord."""
        cut = max(s.fair - 1, 0)
        t = (LD(2 ** (s.fair - cut)) - np.arange(2 ** (s.fair - cut), dtype=LD)) / LD(2 ** (s.fair - cut))
        for at, w, _, m in s.parts:
            t = np.concatenate([(LD(sum(m[j + 1:])) + LD(m[j]) * t) / LD(sum(m)) for j in range(2 ** w)])
        rise = np.exp(np.arange(len(t), dtype=LD) * LD(str(s.step * 2 ** cut)))
        worst = max(float(np.abs((LD(sum(s.top[j + 1:])) + LD(s.top[j]) * t) / LD(sum(s.top)) * rise * LD(str(mexp(s.step * j * 2 ** s.low))) - 1).max()) for j in range(s.cap))
        return max(worst, abs(float(s.tail(s.cap << s.low) * mexp(s.step * s.cap * 2 ** s.low) - 1))) + float(s.step * 2 ** cut) ** 2 / 7.9 * (cut > 0)


def bits(w, t, masses, size):
    """Random index bits and fair bits whose first 1 lies at a uniform place; thresholds, aliases and the value by integers."""
    keep, to = alias(masses, t) if w else ([masses[1]], [0])
    cell, first, rows = rng.integers(0, 2 ** w, size), rng.integers(0, t + 1, size), keep_rows(keep, t)
    e = [Wire(np.where(first == i, 1, np.where(first < i, rng.integers(0, 2, size), 0)).astype(np.uint8)) for i in range(t)]
    kept = np.array(rows)[first, cell]
    return [Wire((cell >> i & 1).astype(np.uint8)) for i in range(w)], e, rows, to, np.where(kept == 1, cell, np.array(to)[cell]) if w else kept


DIGITS = {16: ((4, 27), (4, 31), (4, 35), (5, 40)), 32: ((4, 27), (4, 31), (4, 35), (4, 39)), 64: ((4, 25), (4, 29), (4, 33), (4, 37)), 128: ((4, 27), (5, 32), (5, 37))}


def kit(n, G, L, k0, rounds=12, less=0, size=4000, wrong=False):
    """The kit with G verdict bits: gates, products, bits of squares, rounds, and whether all wires are right."""
    g, J, C = G.bit_length() - 1, G - 1 - k0, Circuit(size)
    coin, ok, depth = Coin(L, n, n - g, [(w, t - less) for w, t in DIGITS[G]], J, 44 - less), True, 0
    for at, w, t, m in coin.parts:
        idx, e, rows, to, value = bits(w, t, m, size)
        own = [[x >> o & 1 for x in range(2 ** w)] for o in range(w)]
        outs = table(C, within("choice", w, t, w, rounds - 1), idx, e, own, [[r[x] for x in to] for r in own], rows)
        ok, depth = ok and (sum(o.v.astype(int) << i for i, o in enumerate(outs)) == value).all(), max(depth, *(o.d + 1 for o in outs))
    idx, e, rows, to, high = bits(g, coin.t, coin.top + [0] * (G - len(coin.top)), size)
    own = [[int(x >= j) for x in range(G)] for j in range(1, J + 1)]
    steps = table(C, within("choice", g, coin.t, J, rounds - 1), idx, e, own, [[r[x] for x in to] for r in own], rows)
    cell = rng.integers(0, G, size)
    mono = C.monomials([Wire((cell >> i & 1).astype(np.uint8)) for i in range(g)])
    hot = [C.linear(mono, [int(x == j) for x in range(G)]) for j in range(G)]
    for j in range(G):
        lift = lambda x: (x - j + J) % G - J
        b = C.keep([(hot[x], C.one if lift(x) >= 0 else steps[-lift(x) - 1 - wrong]) for x in range(G)])
        ok, depth = ok and (b.v == (lift(cell) + high >= 0)).all(), max(depth, b.d)
    return dict(gates=C.gates, products=C.products, squares=n * (n + 1) // 2 - 1 + sum(n - i for i in range(n - g)), n=n, rounds=depth, ok=ok, coin=coin, J=J)


def kit_serac(n, L, size=4000):
    """The kit on Serac's circle: a top bit that clears the next eleven, five digits of four bits, fair bits below, and 64 cell bits."""
    C, coin = Circuit(size), Coin(L, n, n - 1, [(4, t) for t in (30, 34, 38, 42, 46)], 1, 46)
    idx, e, rows, to, value = bits(0, 46, coin.top, size)
    top = choice(C, within("bit", 0, 46, 1, 9), idx, e, rows)[0]
    ok, depth = (top.v == value).all(), top.d
    for at, w, t, m in coin.parts:
        idx, e, rows, to, value = bits(w, t, m, size)
        k, mono = choice(C, within("choice", w, t, w, 11), idx, e, rows)
        for o in range(4):
            other, gap, cleared = C.linear(mono, [x >> o & 1 for x in to]), C.linear(mono, [(x ^ y) >> o & 1 for x, y in enumerate(to)]), at + o >= n - 12
            out = C.keep([(C.one + top, other), (k, C.keep([(C.one + top, gap)]))]) if cleared else C.keep([(C.one, other), (k, gap)])
            ok, depth = ok and (out.v == (value >> o & 1) * (1 - top.v * cleared)).all(), max(depth, out.d)
    C.monomials([Wire(rng.integers(0, 2, size).astype(np.uint8)) for _ in range(6)])
    return dict(gates=C.gates, products=C.products, squares=2 * (n * (n + 1) // 2 - 1), n=n, rounds=depth + 1, ok=ok, coin=coin, J=31)


def verdict(k, G, L, pieces, trials, scaled=True, beyond=False):
    """Runs pieces, mask and opened values on integers. Gives the largest relative gap between the exact chance of a pass and its aim, and whether each drawn verdict is the event."""
    one, G, n = G == 0, G or 64, k["n"]      # one: Serac's circle, where all of E enters the mask and 33 of 64 cells pass
    coin, J, cell, worst, right = k["coin"], k["J"], 2 ** n // G, mpf(0), True
    level, mu = mpf(L) * (9.05 / 51.8 if one else 9 / 26), pieces * coin.step
    far = (J - 1) * mpf(L) / G - level - 2 * mu - coin.step
    for _ in range(trials):
        T = int((far + (2 + coins.random()) * L / G if beyond else far - coins.random() * (far + level)) / L * P)
        theta, r = -mpf(T) / P * L, [coins.randrange(P) for _ in range(pieces)]
        down, v = lambda x, v: (2 ** n * x + v) // P, [coins.randrange(P) if scaled else P // 2 for _ in r]
        o, low, high = coins.getrandbits(n), coins.randrange(2 ** (n - 1) + 2 ** (n - 12) if one else cell), 0 if one else coins.randrange(J + 1)
        e = (o - low - sum(map(down, r, v))) % 2 ** n
        back = (2 * P * e + 2 ** n) // 2 ** (n + 1)
        D = (T + sum(r) + back) % P
        j = int(mp.ceil(G * (mpf(D) / P + (level + mu) / L)))
        Y = lambda rho: (rho + e - j * cell + J * cell) % 2 ** n - J * cell
        right &= ((o // cell - j + J) % G - J + high >= 0) == (Y(sum(map(down, r, v))) + low + high * cell >= 0)
        known = sum(down(x, y) - mpf(2 ** n * x) / P for x, y in zip(r[1:], v[1:])) + e - mpf(back) * 2 ** n / P
        omega = L * (mpf(j) / G - mpf(D) / P) - level - known * coin.step
        rest, up = sum(map(down, r[1:], v[1:])), mpf(2 ** n * r[0] % P) / P if scaled else int(2 ** n * r[0] % P >= P - P // 2)
        chance = (1 - up) * coin.tail(-Y(rest + down(r[0], 0))) + up * coin.tail(-Y(rest + down(r[0], 0) + 1))
        right &= 0 <= omega <= L / G + 2 * mu
        worst = max(worst, abs(chance / mexp(theta - level - omega) - 1))
    return worst, right


line = lambda k: f"{k['gates']}, {k['products']}, {k['squares']}, {k['n']}, {k['gates'] + k['squares'] + k['n']}, {k['rounds']}"
print("\n2. Kits with no adder: gates, products, bits of squares, bits opened, all bits, rounds; log2 of the largest error of a tail of E at L = 1.3, 1.45, 1.6, 1.75 (a chord over one step adds L^2 2^-47 at 22 bits)")
KITS = {}
for n, G, k0 in ((22, 16, 1), (22, 32, 1), (22, 64, 2), (22, 128, 4), (29, 64, 2)):
    KITS[n, G] = k = kit(n, G, 1.45, k0)
    fast, errs = kit(n, G, 1.45, k0, rounds=9), [Coin(L, n, n - G.bit_length() + 1, DIGITS[G], k["J"], 44).error() for L in (1.3, 1.45, 1.6, 1.75)]
    check(f"n {n}, G {G}, k0 {k0}, digits {DIGITS[G]}, 44 bits for the top part: {line(k)}; in nine rounds {line(fast)}; " + ", ".join("%.1f" % log2(x) for x in errs), k["ok"] and fast["ok"] and max(errs) < 2.0 ** -43)
check("control: bits [E_hi >= i] read one place off give false verdicts", not kit(22, 16, 1.45, 1, wrong=True)["ok"])
x = kit(22, 64, 1.45, 2, less=6)["coin"].error()
check(f"control: six compared bits fewer in each table leave 2^{log2(x):.1f}", x > 2.0 ** -40)
for n in (22, 29, 41):
    KITS[n, 0] = k = kit_serac(n, 0.7118)
    errs = [Coin(L, n, n - 1, [(4, t) for t in (30, 34, 38, 42, 46)], 1, 46).error() for L in (0.4746, 0.5932, 0.7118)]
    check(f"Serac's circle, n {n}: {line(k)}; at k = 480, 384, 320: " + ", ".join("%.1f" % log2(x) for x in errs) + "; printed 1,717 bits, and 1,525 in 27 rounds with the short coin", k["ok"] and max(errs) < 2.0 ** -43)
for n, G, pieces in ((22, 16, 30), (22, 64, 30), (29, 64, 300), (22, 0, 30), (29, 0, 300)):
    w, right = verdict(KITS[n, G], G, 1.45 if G else 0.7118, pieces, 400)
    check(f"the verdict on integers, n {n}, " + (f"G {G}" if G else "Serac's circle") + f", {pieces} pieces, 400 draws: each verdict is the event, and the chance of a pass is within 2^{lg(w):.1f} of its aim", right and w < 2.0 ** -43)
w, _ = verdict(KITS[22, 16], 16, 1.45, 30, 50, beyond=True)
check(f"control: beyond the far end the value wraps, and the chance of a pass is up to {float(w) + 1:.1f} times its aim", w > 1)
w, _ = verdict(KITS[22, 64], 64, 1.45, 30, 400, scaled=False)
check(f"control: pieces rounded to the nearest step leave 2^{lg(w):.1f}", w > 2.0 ** -24)
print("   the errors of all pieces at 22 bits and L = 1.45, in nats: the largest sum; Hoeffding's bound at 2^-256; the least n with a largest sum under 2^-8, and under 2^-10 at L = 0.48:",
      [((N, f), "%.2g" % (comb(N, f) * 1.45 / 2 ** 22), "%.2g" % (min(comb(N, f), sqrt(comb(N, f) * 257 * 0.6932 / 2)) * 1.45 / 2 ** 22), max(22, ceil(log2(comb(N, f) * 1.45) + 8)), max(22, ceil(log2(comb(N, f) * 0.48) + 10)))
       for N, f in ((5, 2), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12))])

# ---- rounds and bytes of a cold start
space = {"__file__": str(HERE / "moulin_cores_costs.py"), "__name__": "serac"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_cores_costs.py").read_text().split('print("1. Controls")')[0], space)
PK, Seeds, Slots, ring_batch = space["PK"], space["Seeds"], space["Slots"], space["batch"]
SE = PK["SE"]
for x in ((4, 1, 2), (10, 3, 4)):
    PK["FAM"][x] = PK["family"](*x)
whole = lambda program, products, flat: 2 + program + (1 if flat else len(SE["blocks"](products)) + 2)
print("\n3. Rounds: salt and Join, the program, and the check")
old_n, old_k = whole(65, 32 * 1280 * 91, False), whole(93, 256 * 816, False)
check(f"control: programs of 65 and 93 rounds give {old_n} for nonces and {old_k} for kits, printed 77 and 103", (old_n, old_k) == (77, 103))
print("   Serac in batches of 128 attempts, 32 nonces and 256 kits: nonces; kits; attempts on new blocks, on carried ones, blocks alone | the pool named at the deposit; with blocks alone; with a late entry",
      "| Frazil, 32 nonces; three nonces; three nonces on circuits of nine rounds")
for name, e, n in (("3 of 5 alone", Seeds(5, 2, 3), 32), ("13 of 25 alone", Seeds(25, 12, 13), 32), ("17 sign", Seeds(17, 8, 17), 32), ("1 corrupt among 4", Slots(4, 1, 3, 2), 32), ("3 among 10", Slots(10, 3, 7, 4), 36),
                   ("4 among 13", Slots(13, 4, 9, 5), 35), ("8 among 25", Slots(25, 8, 17, 9), 36)):
    f, flat, alone = e.f, e.M > 3 * e.f, e.T == e.f + 1
    top, b, r, r2, pre, low = space["pick"](space["rows"](e, alone, nonces=n), 9.4 if alone else 8.2)["profile"][2:8]      # the row in two stages
    m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + space["CO"].cut(m["weight"], b) * 1536 / q))
    new, carried, lone = (SE["core_rounds"](f, m, b, SE["sizes"](r2, low), top, **o) for o in ({}, dict(new=False), dict(alone=True)))
    core, each = int(128 * 1536 * e.core(b, m, top, pre)["rows"]), 128 * 1536 * e.attempt(r, r2, top, low, low)["rows"]
    work = core + each
    no, ki, att, old, blocks = whole(13, 32 * 1280 * 151, flat), whole(12, 256 * KITS[29, 0]["products"], flat), whole(new, work, flat), whole(carried, each, flat), whole(lone, core, flat)
    print(f"   {name}: {no}; {ki}; {att}, {old}, {blocks} | {no + att}; {max(no, blocks) + old}; {whole(max(no + carried - 2, new), work, flat)}",
          f"| {whole(13, 32 * 2816 * 151, flat) + 1}; {whole(13, 3 * 2816 * 151, flat) + 1}; {whole(9, 3 * 2816 * 162, flat) + 1}")

print("\n4. A first signature, kB sent / received by the busiest party")
plan = lambda e, nonces: space["pick"](space["rows"](e, False, nonces=nonces), 8.2)["profile"]      # the profile of the row in two stages, which a key keeps for its first batch
first = lambda e, only, nonces: min(space["rows"](e, False, first=True, only=only, nonces=nonces), key=lambda x: x["kB"])
x, y = (first(Slots(25, 8, 17, 9), only, 36) for only in (plan(Slots(25, 8, 17, 9), 36), (1, 1)))
check("control: Serac at 17 of 25 on slots, %.0f / %.0f, printed 134 / 735; on the best profile in one stage %.0f / %.0f, which misses" % (x["kB"], x["down"], y["kB"], y["down"]),
      (round(x["kB"]), round(x["down"])) == (134, 735) != (round(y["kB"]), round(y["down"])))
SET = (("3 of 5, 1 corrupt, four prepare", Slots(4, 1, 3, 2), 22, 32), ("5 sign, 2 corrupt", Seeds(5, 2, 5), 22, 32), ("7 of 10, 3 corrupt", Slots(10, 3, 7, 4), 22, 36), ("9 of 13, 4 corrupt", Slots(13, 4, 9, 5), 22, 35),
       ("17 sign, 8 corrupt", Seeds(17, 8, 17), 24, 32), ("17 of 25, 8 corrupt", Slots(25, 8, 17, 9), 29, 36), ("25 sign, 12 corrupt", Seeds(25, 12, 25), 32, 32))
print("   Serac, six attempts on the profile of its row in two stages: as printed; with the new kit on the least n above and one batch for nonces and kits | Frazil in three rounds, rings of 18 and 16 bits, kits on 22 bits with 64 cells, panels of 2f + 1, 23 and 12 bits a place in Commit; nonces spread over the slots: two attempts; three; one nonce in each slot")
KIT = dict(space["KIT"])
for name, e, n, nonces in SET:
    only = plan(e, nonces)
    old = first(e, only, nonces)
    space["KIT"].update(gates=KITS[22, 0]["gates"], lifts=n * (n + 1) - 2 + n)
    space["batch"] = lambda e, rows, ring, products: ring_batch(e, rows * 151 / 91, n, products) if ring == 17 else dict(sent=0, down=0, stream=0)
    new = first(e, only, nonces)
    space["KIT"].update(KIT)
    space["batch"] = ring_batch
    T, f, slots, out = e.T, e.f, round(1 / e.show), []
    for K, spread in ((2, True), (3, True), (max(slots, 3), False)):
        places, kit_bits, panel = 1280 * (91 + 98) + 1536 * (91 + 86), sum(KITS[22, 64][x] for x in ("gates", "squares", "n")), (2 * f + 1) / e.M
        fx, used = ring_batch(e, K * 2816 * 151, 22, 2816 * (6 * K + 1)), min(K, 3)
        paid = K if spread else ceil(K / slots) * slots      # nonces that lie in one slot each fill whole rows
        sent = paid * (places * e.show * (1.01 if slots > 1 else 1) + 256 * 18 * (panel if spread else e.show)) / 8 + ceil(used / slots) * kit_bits / 8 + fx["sent"] + used * (3680 + 2304) * panel + 64 + 33 * T + 37 * (f + 1) + used * (7 + 33 * T + 3680 / (T - f))
        out.append("%.0f / %.0f" % (sent / 1e3, (K * (places + 256 * 18) / 8 + used * (kit_bits / 8 + 2688) + fx["down"]) / 1e3))
    print("  ", name, "| %.0f / %.0f; %.0f / %.0f |" % (old["kB"], old["down"], new["kB"], new["down"]), "; ".join(out), flush=True)
sys.exit(1 if bad else 0)
