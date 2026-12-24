"""Prices of Serac for large groups (proofs/serac-large.md), on the units of _large.py.

Run:  python3 moulin_large_costs.py              (about a minute)
      python3 moulin_large_costs.py --controls   doubles the gates of a core and of a nonce; the first check must then fail

An entry gives kB sent by a signer (by a helper) / kB received by a keeper for a later signature, at a mean number of rounds after the message.
"""
import sys
from math import ceil, exp, prod, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
import _large_codes as LC
from _large import Large
from _local_cores import hints

HERE, Q, TWICE, bad = Path(__file__).resolve().parent, CO.Q, 2 if "--controls" in sys.argv else 1, []
CODES = LC.CODES
add = lambda *xs: tuple(sum(c * x[i] for c, x in xs) for i in (0, 1))
TK, T4, T17, T62 = 14e-9, 1e-6, 4e-6, 15e-6      # seconds for a product in GF(2^256) and in the check rings over 4, 17 and 62 bits (estimates)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def plans(columns):
    """Stages as numbers of columns, the longer ones first."""
    return [[columns // n + (i < columns % n) for i in range(n)] for n in (1, 2, 3, 4) if n <= columns]


def words(x, group=None):
    """The least deal of a dealer, in words. Drawn words come in groups of w, and over a prime field one by one (group=1)."""
    return max(group or x.w, ceil(prod(range(x.M - x.d - x.g + 1, x.M - x.d - 1)) / prod(range(1, x.g - 1))))


def engines(e):
    """On keys of three or more the wedge runs on points, but for the adders of cores on keys of three, and wires over 62 bits take pair keys."""
    return (Large(e.M, e.f, e.g, w=e.w, lanes=e.l, columns=False), Large(e.M, e.f, w=e.w, lanes=e.l)) if e.g > 2 else (e, e)


def groups(e, lines):
    """Elements of the check keys K and K'. Groups stay inside columns, and rows past the last place enter no tag."""
    sizes = [min(lines, 1536 // e.l - i) for i in range(0, 1536 // e.l, lines)]
    return sum(ceil(x * e.l / 11) for x in sizes), sum(ceil(x / (e.ell // e.w)) for x in sizes)


def rows(e, T, code=None, size=(8, 8, 68, 272), gates=(76, 86, 66), unpack=False, first=False, mac=32, chains=None):
    """size: parts of a batch in units of k whole cores, attempts in units of k, nonces, kits. first: one batch of each kind, at these sizes; "fill" makes a nonce for each attempt, in equal batches no larger than this size."""
    M, f, k, out, code = e.M, e.f, e.k, [], code or CODES[e.M, e.f]
    lines, wide, (e, pair) = LC.USED[code[0]], e, engines(e)
    left = lambda x, bits: (1 if first else 0.5 if size[0] * k >= 100 else 0.75) * (e.d > f) * words(x) * x.listed(M - x.d - 2, k - 1) * x.w * bits / 8      # bytes of deals that are not used up
    h, n, whole = T - f, e.l * e.k, lambda bits: e.by_values(bits, kind="residue", single=True)
    columns = ceil(1536 / e.l / lines)
    fill, pan, eK = columns * lines * e.l / 1536, (f + 1 if unpack else max(e.d, T // 2) + 1) / T, e.ell / 8
    lifts = lambda ring, ms, masks=True: add(*((1, e.lift(ring, m, masks=masks)) for m in ms))
    lane = lambda bits, products=True: e.by_values(bits, products, single=True)
    plain = lambda bits: add((bits, ((2 * e.d + 1) / M, 0)), (bits * e.w, pair.drawn(1, "residue", True)), (bits * (e.w - 1) / e.out, (1, 0)))      # in kits only
    nonce = add((TWICE * gates[0] - 5, e.gate()), (gates[2] - 1, e.drawn()), (1, lifts(17, (17, 16, 15, 14, 13))), (1, lifts(17, (17,), False)), (1, e.gate(17)), (0.2, lane(17)))
    extras = add((8 * (2 * 32 + 8 * eK + (f + 1) * eK), e.drawn(1, "residue", True)))
    kit = add((585, pair.gate()), (302, pair.drawn()), *((1, pair.lift(62, m, masks=False)) for m in range(1, 63)), (1, pair.by_values(62, single=True)), (1, plain(64)), (62 * e.w, pair.drawn(1, "residue", True)))
    whole4, wholeq = 2 * 4, 2 * 23 / e.w * words(e, 1) / words(e)      # a nonce's blinds and screens, and b_y: two codes modulo 16, and two modulo q with points of 23 bits
    spare = (left(e, 3 + 5 * 4 + 2 * wholeq) + (wide.columns and e.g == 3) * 0.5 * e.w * (M - f - 2) * wide.listed(M - f - 2, 0) * e.w / 8, left(e, 3 + 5 * 4), left(e, 4 + 6 * 17 + whole4 + wholeq), left(pair, 4 + 5 * 62))      # a batch of parts runs a whole check modulo q, on four codes
    dither = (4 * e.owned()[0] * M / h * ceil(1536 / e.l / h) * h / (1536 / e.l), 4 * e.gate()[1])      # from signers only
    for c in chains or [LC.core(code, b) for b in (18, 19, 20, 21, 22)] + [LC.best_core(code, extra=x, middle=6) for x in (20, 60)]:
        b, D = c["inner"], c["numbers"]
        for r, r2 in ((10, 10), (11, 9), (11, 10), (12, 9), (12, 10)):
            for pre, low in [x for x in CO.DIGITS[r2 - 4] if x[1] == 1]:      # two groups of middle digits
                g = TWICE * (c["kept"] + pre)
                dealt = add((D * (b + 6 if b < 20 else 26), e.owned(chosen=True)), (D * max(20 - b, 0), e.owned(1, "witness", True)), (e.d > f, e.mixed(D)))
                core = add((g, wide.gate()), (1, dealt), (1, lifts(4, (4, 3, 2))), (1, e.gate(4)), (unpack, e.unpack(23, "residue")))
                att = add((low, e.by_values()), (1, e.lift(4)), (1, e.unpack(4) if unpack else e.gate(4)), (r2, (0, 1)), (unpack, lane(4, False)))
                tagF, tagW = (add((not unpack, whole(8 * x))) for x in (32, 4 * eK))
                lost = c["cut"] + 16
                spread = sqrt(T * 1200 ** 2 / h + CO.noise(T, r, r2) ** 2 + 83 ** 2 / 256)
                window, hint = (1 - (32 * 196 + lost) / Q) ** 1536, hints(round(spread, -2), round(196 + lost / 32, -1))[0]
                for scale in (320, 384, 480):
                    step = scale * Q / 2 ** 17
                    sigma, B, circle = sqrt(step ** 2 * (9 + T * 1.7 / h) + T * 32 * 1183 ** 2 / h), 843 / (3 * step), 2 ** 17 / (9 * step)
                    test, fit = exp(-9.05 * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                    for plan in plans(columns):
                        for ahead in (1, 0):
                            ends = [min(sum(plan[:i]) * lines * e.l / 1536, 1) for i in range(len(plan) + 1)]      # shares of the places before each stage; rows past the last place never open
                            reach = [0.985 * window ** x for x in ends[:-1]]
                            a, void = 1 / (0.985 * window * test * fit), T * 1536 / Q
                            cores, parts, lows = (a * sum(p * x for p, x in zip(reach, w)) for w in ([c / columns for c in plan], [1] * len(plan), [y - x for x, y in zip(ends, ends[1:])]))
                            last, calls, tries = a * reach[-1], 1 / (test * fit), (a + ahead) / (1 - void)
                            made, pieces, nn, kn = cores + tries * void, parts + tries * void * len(plan), calls, last
                            nb = (size[0] * k, size[1] * k) + size[2:]
                            if first:
                                made, pieces, ready, nn, kn = nb[0], nb[0] * len(plan), nb[1], nb[1 if first == "fill" else 2], nb[3]
                                nb = nb[:2] + (nn / ceil(nn / nb[2]), nb[3])
                            else:
                                ready = tries
                            P = 1536 * fill
                            fx = [(made / nb[0], e.batch(2 * P * nb[0] * (g + c["rows"] - c["kept"] + 3 * D) / n, [(4, 4 * P * nb[0] * 3 / n + 12)], 23 * D * P * nb[0], dealers=code[0], primes=[(32, groups(e, lines)[0])])),
                                  (ready / nb[1], e.batch(2 * 1536 * nb[1] * low / n, [(4, 4 * 1536 * nb[1] / n + 12)])),
                                  (nn / nb[2], e.batch(2 * 1280 * nb[2] * gates[1] / n, [(17, 4 * 6 * 1280 * nb[2] / n + 1280)], forms=(32, 4 * eK))),      # blinds and screens lie in two more rings
                                  (kn / nb[3], pair.batch(2 * 1500 * nb[3] / n, [(62, 4 * 62 * nb[3] / n)]))]
                            both = dict(cores=add((made * P / 8, core), (pieces / 8, tagF), (pieces / 8, tagW)), attempts=add((192 * ready, att), (ready / 8, tagW)), nonces=add((160 * nn, nonce), (nn / 8, extras)),
                                        kits=add((kn / 8, kit)), batches=tuple(sum(c * (x[key] + (key == "sent") * y) for (c, x), y in zip(fx, spare)) for key in ("sent", "down")))
                            tested, tops = 32 + 4 * eK, a + ahead      # a void attempt closes before Top
                            own = dict(dither=add((192 * ready, dither)), cells=(192 * r * ready, 0), top=(768 * pan * tops, 768 * tops), low=(4416 * pan * lows, 4416 * lows),
                                       release=(8 * last + calls * (mac * (T - 1 + f) + 2 * tested + 62 * e.w / 8 + (f + 1) * eK), 8 * last + calls * (2 * mac + tested + f * (tested + 62 * e.w / 8))), z=(3680 * calls, 0))
                            if first:      # one batch has no turns: a dealer sends its lists whole, and a holder that deals no line reads all lists
                                own["dealer"] = (M / code[0] - 1) * (made * P / 8 * dealt[0] + fx[0][1]["up"]["link"]), (code[0] < M) * fx[0][1]["listed"] * code[0] / M
                            secs = (made * P * (g * (10 * e.w / n + 1) * TK + 23 * D * (4 + 9.5 / M) * TK + 12 * 5 * e.w * T4 / n) + ready * 1536 * (4 * 5 * e.w * T4 / n + 2 * TK)
                                    + nn * (1280 * (gates[1] * (10 * e.w / n + 1) * TK + 24 * 5 * e.w * T17 / n) + 0.02) + kn * 248 * 5 * e.w * T62 / n
                                    + (made * P * (g + 60) + ready * 1536 * 20 + nn * 1280 * 400) / n * (e.work()["products"] / CO.GF + e.work()["stream"] * e.w / CO.AES))
                            programs = [both[key][0] + (key == "attempts") * own["dither"][0] + c * (x["sent"] + y) for key, (c, x), y in zip(both, fx, spare)]      # bytes sent for each program, with its batches
                            out.append(dict(programs=programs, kB=sum(x[0] for x in {**both, **own}.values()) / 1e3, helper=sum(x[0] for x in both.values()) / 1e3, down=sum(x[1] for x in {**both, **own}.values()) / 1e3,
                                            rounds=(1 + 0.015 * a if ahead else a) + parts + 3 * calls, profile=(tuple(c["places"]), r, r2, pre, scale, tuple(plan), ahead), secs=secs, parts={**both, **own}, core=[x * P / 8e3 for x in core], nonce=[0.16 * x for x in nonce],
                                            ahead=[2 + p + x["rounds"] for p, (_, x) in zip((depth(code, c["places"]) + 3 if len(code[2]) else 0, 5 + low, (65 if gates[0] == 76 else 22), 29), fx)], kit=kit[0] / 8,
                                            at=f"places {c['places']}, cells {r}, {r2}, products {pre}, k {scale}, test {test:.3f}, window {window:.3f}, format {fit:.3f}, stages {plan}, ahead {ahead}; {a:.2f} attempts, {cores:.2f} cores, {calls:.2f} nonces, {last:.2f} kits"))
    return out


def depth(code, places):
    """Rounds of the chain of adders. Sums are linear, so a digit is ready once the carries into its column are."""
    r = len(code[1])
    ready = [0] * (places[0] + 4)
    for n, b in zip([r] * (r > 1) + [2] * (len(code[2]) - 1) + [3], places):
        ready, into, out = ready[len(ready) - b - 4:], [], []
        for t in ready:
            col = sorted([t] * n + into)
            out.append(col[-1])
            into = [max(col[:3]) + 1] + [col[-1] + 1] * (len(col) > 3)
        ready = out
    return max(ready)


pick = lambda res, n: min((x for x in res if x["rounds"] <= n), key=lambda x: x["kB"])
show = lambda x: "%.0f (%.0f)/%.0f at %.1f" % (x["kB"], x["helper"], x["down"], x["rounds"])
AT = (8.3, 10.3, 12.5, 17)


def table(name, e, T, full=True, **k):
    res = rows(e, T, **k)
    print("  ", name, "|", " | ".join(show(pick(res, n)) for n in AT), flush=True)
    x = pick(res, AT[1])
    if full:
        print("      %s; a core %.1f/%.1f, a nonce %.1f/%.1f kB, a kit %.0f B; %.2f core-seconds; rounds of batches %s" % (x["at"], *x["core"], *x["nonce"], x["kit"], x["secs"], x["ahead"]))
        print("      parts:", ", ".join("%s %.1f/%.1f" % (k, u / 1e3, d / 1e3) for k, (u, d) in x["parts"].items()))
    return x


class Nine(Large):
    """A control: the units of nine slots on seeds among 25, where masks cost nothing, wires have degree f and replies are public."""
    def __init__(s): super().__init__(25, 8, w=8); s.k, s.l, s.d = 9, 1, 8
    def gate(s, n=1, kind="wire"): return n / 9, n
    def drawn(s, n=1, kind="wire", single=False): return 0, 0
    def owned(s, n=1, kind="wire", chosen=False, single=False): return chosen * n / 25, chosen * n
    def opened(s, n=1, kind="wire", public=True): return (0, 0) if kind == "residue" else (n / 9, n)
    def lift(s, n, m=None, points=True, masks=True): return ((m or n) + masks) / 9, (m or n) + masks
    def by_values(s, n=1, products=True, kind="wire", public=False, single=False): return n / 9, n
    def batch(s, entries, rings=(), leaves=0, **k): return dict(sent=15e3 if leaves else 1.6e3 + sum(24 * 32 * n for n, _ in rings), down=239e3 if leaves else 2e3, rounds=0)


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


ML = part("helped_lines.py", "good, missed =")
HM = ML["importlib"].import_module("_majority_model")


def layer(r, T):
    """kB that the sealed layer adds to what a party of packed Moulin sends."""
    return (HM.seal(r.m, 16) + HM.seal(T, 2)) / 32 / HM.STANDARD / 1e3


def moulin(T, N, f):
    """Packed Moulin: kB sent and received, MB of a batch of 32, kB on keys of three (with lists for masks halved and no sealed layer; as printed), kB in three rounds an attempt with no sealed layer.
    On lines, at 16 slots at most: kB sent and received, kB on keys of three (lists for masks halved; whole), MB of a batch."""
    r, on, p = HM.Run(T, N, f, N, 32), HM.six_rounds(f, T, 1), 0.572      # the chance on lines, as in helped_lines.py
    k = min(16, (N - 2 * f + 1) // 2)
    m, signs = max(T, 2 * (f + k) - 1), 4007733 / 240
    lines = [ML["packed"](35, g, True, 0, 1, f, k, m, T) / 1e3 for g in (2, 3)]
    cover = 5.5 * (k - 1) * (signs + 5 * 2816 + 764 + 1409) / k / (m - f) / p / 1e3
    got = (5.5 * signs + 5.5 * (signs + 4 * 2816 + 1929) / k * (m - f - k) / m + (5.5 * 4018 + 2.875 * 3520) * (T - f - 1) / T + 5.5 * (4 * 2816 + 2173) / k * (m - f) / m + 5.5 * 3072 + 2.875 * 1536 + HM.six_rounds_received(f, T, 1)) / p / 1e3
    three, wide = ML["packed"](0, 3, True, 0, 1, f, r.kappa, r.m, T) / 1e3, dict(r.rounds(1))["wide masks"] / 32 / HM.STANDARD / 1e3
    HM.SEALED = False
    fast = (max(HM.Run(T, N, f, N, 32, three=True).sent) / 32 + HM.three_rounds(T, 1)) / HM.STANDARD / 1e3
    HM.SEALED = True
    return (HM.later(max(r.sent), on, HM.STANDARD) / 1e3, (HM.packed_received(f, r.kappa, r.m, T, 32, True) / 32 + HM.six_rounds_received(f, T, 1)) / HM.STANDARD / 1e3, max(r.sent) / 1e6, three - wide / 2 - layer(r, T), three, fast,
            lines[0], got, lines[1] - cover / 2, lines[1], ((lines[0] - on[1] / 1e3) * p - on[0] / 1e3) * 240 * k / 1e3)


RIVALS = "      packed Moulin %.0f/%.0f, batch %.1f MB, keys of three %.0f to %.0f, in three rounds an attempt %.0f; on lines %.0f/%.0f, keys of three %.0f to %.0f, batch %.0f MB"


def keygen(e, code):
    """kB sent by a dealer of lines, and received by a holder that reads all lists. The lines take the code (1, ..., 1) on f + 1 dealers and fill whole wires.
    The code of the cores sets only the number of check keys. Half of a least deal stays unused in each code."""
    (e, pair), M, f, k, dealers = engines(e), e.M, e.f, e.k, e.f + 1
    one = lambda n: e.by_values(n, kind="residue", single=True, public=True)
    plain = lambda n: add((n, ((2 * e.d + 1) / M, 1)), (n * e.w, pair.drawn(1, "residue", True)), (n * (e.w - 1) / e.out, (1, 1)))
    equal = lambda free: (e.listed(M - e.d - 2, k - free) / e.out, (e.out - free) / M)      # a drawn wire with equal slots, which hold 'free' elements
    left = lambda x, bits: words(x) * x.listed(M - x.d - 2, k - 1) * x.w * bits / 16
    lines, (nF, nW) = e.l * k * ceil(256 / (e.l * k)), groups(e, LC.USED[code[0]])
    dealt = add((lines * dealers * 23, (e.owned(chosen=True)[0], 1 + e.owned()[1])), (256 * dealers * 23, (e.owned(1, "residue", single=True)[0], 0)), (256 * 23, (0, e.out / M)))      # public lists under owned masks, and one merged slice for each row
    bits = add((5632, one(23)), (5632, e.drawn(23, "residue", True)), (5632 * 23 + 1536 * 23 + 256 * 23, (1, 1)), (256, add((1, e.drawn()), (1, (1, 1)))), (lines * (24 * f + 20), (e.gate()[0], 1)), (1, dealt),
               (1280, add(*((1, pair.lift(62, 62 - i, False)) for i in range(4)))), (1280 + 129, plain(62)), (1280 * 17, (1, 1)), (1280 * 17 * e.w, equal(1 / e.w)),
               (8 * (nF * 32 + nW * e.ell / 2), add((1, equal(1)), (1, one(1)))), (8 * 256 * 32, one(1)),
               *((2, pair.lift(62, i, False, False)) for i in range(1, 63)), (2 * 62, (1, 1)), (2 * (61 + 62) + 1, (e.gate()[0], 1)))      # the key test
    fx = e.batch(2 * lines * 24 * f / (e.l * k), [(17, 2), (4, 2)], 256 * 23 * dealers, dealers=dealers, primes=[(32, 5632 * 2 + nF * 256)])
    ring = [pair.batch(0, [(62, 3000)])[key] - pair.batch(0)[key] for key in ("sent", "down")]      # the check over 62 bits, on pair keys
    up = bits[0] / 8 + fx["sent"] + ring[0] + left(pair, 5 * 62) + left(e, 2 * 17 + 2 * 4 + 12) + (M / dealers - 1) * (dealt[0] / 8 + fx["up"]["link"])
    return up / 1e3, (bits[1] / 8 + fx["down"] + ring[1] + fx["listed"] * dealers / M) / 1e3


if __name__ == "__main__":
    print("1. Controls")
    m = next(m for m in CO.MATRICES if (m["f"], m["k"]) == (8, 6))
    chain = [dict(kept=CO.shows(m, b + 4), rows=CO.shows(m, b + 4), inner=b, places=[b], numbers=m["dealers"] / 6, cut=CO.cut(m["weight"], b)) for b in (18, 19)]
    x = pick(rows(Nine(), 17, (25, (), ()), (14, 14, 36, 256), chains=chain), 10.3)
    check("with the units of nine slots on seeds the model sends %.0f kB at 17 of 25, the 38 of the main file within 6%%" % x["kB"], abs(x["kB"] / 38.3 - 1) < 0.06)
    r25, r100 = moulin(17, 25, 8), moulin(67, 100, 33)
    check("the rivals' models return the printed 363, 362, 373, 177, 143 and 110 MB at 17 of 25, the built 303 within 2%, and 187, 186, 117 and 191 MB at 67 of 100",
          [round(v) for v in (r25[0], r25[1], r25[5], r25[6], r25[9], r25[10], r100[0], r100[5], r100[6], r100[10])] == [363, 362, 373, 177, 143, 110, 187, 186, 117, 191] and abs(r25[7] / 303 - 1) < 0.02)
    if TWICE > 1:
        print(len(bad), "of 2 checks fail (the second reads no gate of ours)")
        sys.exit(len(bad) != 1)
    print("\n2. Later signatures within 8.3, 10.3, 12.5 and 17 rounds; batches of k times 24, 20, 14, 12 and 8 cores and attempts")
    SET = ((25, 8, 17, 5, 3, (2, 3, 5), (24, 24, 30, 255)), (34, 11, 23, 6, 3, (2, 3), (20, 20, 36, 270)), (50, 16, 34, 8, 4, (2, 3), (14, 14, 36, 288)), (64, 21, 43, 8, 4, (2, 3), (12, 12, 44, 264)), (100, 33, 67, 8, 4, (2, 3), (8, 8, 68, 272)))
    for M, f, T, w, l, gs, size in SET:
        for g in gs:
            e = Large(M, f, g, w=w, lanes=l)
            x = table(f"{T} of {M}, GF(2^{w}), {e.k} slots, keys of {g} ({e.keys:,} at a party)", e, T, size=size)
            one = lambda s, first: next(y for y in rows(e, T, size=s, first=first) if y["profile"] == x["profile"])      # a key keeps its profile
            a, b = one((1, 1, 6, 4), True), one(size, "fill")
            full = [sum(v[i] for key, v in b["parts"].items() if key not in ("top", "low", "release", "z")) / 1e6 for i in (0, 1)]      # a fill ends before the message
            print("      first batch %.2f MB sent, %.1f received; fill %.2f, %.2f, %.0f s; all parties send %.1f MB; key generation %.0f/%.0f kB" % (a["kB"] / 1e3, a["down"] / 1e3, *full, b["secs"], (T * x["kB"] + (M - T) * x["helper"]) / 1e3, *keygen(e, CODES[M, f])))
            four = pick(rows(e, T, size=size, gates=(90, 133, 66)), AT[1])
            print("      four blocks in the table: %.1f kB more, and a batch of nonces takes %d rounds" % (four["kB"] - x["kB"], four["ahead"][2]))
        print(RIVALS % moulin(T, M, f))
        print("      the sealed layer sends %.1f kB of the first figure and of the high end on keys of three; the low end and three rounds leave it out" % layer(HM.Run(T, M, f, M, 32), T))
    print("\n3. 67 of 100 on pair keys: other batches (cores, attempts in units of 17; nonces; kits), and other forms")
    e = Large(100, 33)
    for size in ((2, 2, 17, 68), (4, 4, 34, 136), (16, 16, 136, 544), (32, 32, 272, 1088)):
        table(f"batches {size}", e, 67, False, size=size)
    table("outputs unpacked, no check key", e, 67, False, unpack=True)
    table("three lanes in GF(128)", Large(100, 33, w=7, lanes=3), 67, False, size=(8, 8, 51, 255))
    table("four blocks in the table", e, 67, True, gates=(90, 133, 66))
    table("all 100 sign", e, 100, False)
    table("MACs of 24 bytes", e, 67, False, mac=24)
    sys.exit(1 if bad else 0)
