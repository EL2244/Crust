"""The attacks on rows 1 and 8 of proofs/engine-carries.md (section 5) at the moduli, widths and bounds of specs/glaze-pooled-engine.md (Table 1), on the steps of engine_carries_toy.py in degree 16.
Run: python3 engine_carries_widths_toy.py   (under a minute)
Real: upload, joint key, products, ties and E1. Ideal: the final check, which also runs E2 on the true totals of the phases, beside the masks ym of honest parties and with none from cheaters.
Gaussian values are rounded normal values. A play reads messages and the state of corrupt parties. The judge reads honest phases and shares.
In the play on one mask it also reads the honest masks, to skip sessions in which the two digits cannot differ."""
import random
import sys
from fractions import Fraction
from functools import cache
from math import log2, pi, sqrt

import engine_carries_toy as E
from engine_carries_toy import add, centre, mul, n, neg, slots
from _inputs_kit import flow, step

p0, p1, p2, p3, p4 = 2**43 - 175, 2**34 - 143, 2**34 - 207, 2**51 - 495, 2**51 - 559
D, REST, Q2, UPS, BKEY, PB1 = p0 * p1, p2 * p3 * p4, p0 * p1 * p2, 5 * 2**53, 27 * 2**38, 23 * 2**182
Q, GAP = D * REST, 2**114      # GAP weighs a shift of the opened key against what it leaves between a term and an edge
E.D, E.REST, E.Q, E.Q2, E.UPS, E.LONG = D, REST, Q, Q2, UPS, 2**96      # E2 below bounds the phases in place of LONG
A = E.A = [E.public(j, Q) for j in range(4)]
E.KA = E.public("ka", Q2)
a = [0, 1, 6]
while len(a) < 65:
    a.append(7 * a[-1] - a[-2])
chain = lambda m, last: 13.2 * sqrt(sum(x * x for x in a[:m + 1]) + last**2)
WIDTH = dict(sk=4.2, uk=4.2, e0=4.2, e1=4.2, nz=chain(26, 36 * 2**66), kd=chain(13, 3 * a[13]), pm=chain(64, 2**175), ym=chain(31, 36 * 2**80))
WIDTH["kd'"] = WIDTH["kd"]


def normal(seed, name, count=n):
    r, w = random.Random(flow(16, seed, name)), WIDTH[name[0] if isinstance(name, tuple) else name]
    if w < 2**50:
        return [round(r.gauss(0, w)) for _ in range(count)]
    return [int(r.gauss(0, 1) * 2**30) * (int(w) >> 30) + r.randrange(int(w) >> 30) for _ in range(count)]


class Signer(E.Signer):
    def draw(s, name, _):
        x = normal(s.seed, name)
        if name[0] == "pm":
            s.masks = getattr(s, "masks", []) + [x[0]]
        return x

    @step("ko")
    def multiply(s, ko):
        x = centre(ko, Q2)
        ms = [(u + UPS // 2) // UPS for u in x]
        s.need(E1=len(ko) == n and all(abs(m) <= s.t * BKEY and abs(u - UPS * m) <= s.t * BKEY for u, m in zip(x, ms)))
        return super().multiply(ko=ko)


class Ring(E.Ring):
    def final(net, s, roots, tie):
        sk, r = add(*[x.sk for x in net.all]), random.Random(flow(16, "toss", s.ct))
        ph = [u for j in range(4) for u in centre(add(s.ct[j], neg(mul(A[j], sk))), Q)]
        ym = add(*[normal(x.seed, "ym", 256) for x in net.all if not x.corrupt])
        return super().final(s, roots, tie) and all(len(x) == n for x in s.ct) and sum((y + sum(r.choice((0, 0, 1, -1)) * u for u in ph)) ** 2 for y in ym) <= s.t**2 * PB1


E.Signer = Signer
dot = lambda x, y: sum(u * v for u, v in zip(x, y))


def lll(b):
    """Integral LLL on independent rows."""
    d, lam, k, top = [1, dot(b[0], b[0])] + [0] * len(b), [[0] * len(b) for _ in b], 1, 0

    def cut(k, j):
        q = (2 * lam[k][j] + d[j + 1]) // (2 * d[j + 1])
        b[k], lam[k][j] = [u - q * v for u, v in zip(b[k], b[j])], lam[k][j] - q * d[j + 1]
        for i in range(j):
            lam[k][i] -= q * lam[j][i]
    while k < len(b):
        if k > top:
            top = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        cut(k, k - 1)
        m = lam[k][k - 1]
        if 4 * d[k + 1] * d[k - 1] < 3 * d[k] ** 2 - 4 * m * m:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            new = (d[k - 1] * d[k + 1] + m * m) // d[k]
            for i in range(k + 1, top + 1):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                lam[i][k - 1] = (new * t + m * lam[i][k]) // d[k + 1]
            d[k], k = new, max(k - 1, 1)
        else:
            for j in reversed(range(k - 1)):
                cut(k, j)
            k += 1
    return b


@cache
def basis(pairs):
    """A reduced basis for shifts of two coefficients of the opened key for each pair, beside what they add to the constant terms of the pairs modulo Q."""
    m = 2 * len(pairs)
    b = [[GAP * (i == k) for k in range(m)] + [mul(mul(A[j], A[k]), [int(i == c) for c in range(n)])[0] % Q for j, k in pairs] for i in range(m)]
    b, o = lll(b + [[0] * m + [Q * (i == k) for k in range(len(pairs))] for i in range(len(pairs))]), []
    for x in b:
        o.append([Fraction(u) - sum(dot(x, y) / dot(y, y) * y[i] for y in o) for i, u in enumerate(x)])
    return b, o


SHIFTS = []


def session(net, t, phases, pairs):
    """Party 0 is honest and has rank 0. Party 1 takes the given constant terms in its phases, up to a multiple of D. If pairs are named, it shifts the opened key so that an edge of a cell lies at zero of the honest cross terms."""
    def first(ps, up, sums):
        for j, want in phases.items():
            move = [(u + D // 2) // D for u in add([want] + [0] * (n - 1), neg(ps[1].ph[j]))]
            sums["ct"][j] = [(u + v) % REST for u, v in zip(sums["ct"][j], move)]
            ps[1].ph[j] = add(ps[1].ph[j], [D * u for u in move])

    def shift(ps, ko):
        c, (b, o) = ps[1], basis(pairs)
        m = len(b) - len(pairs)
        rest = [0] * m + [Q // 4 - mul(c.ph[j], c.ph[k])[0] + E.part(c.ct, c.sk, c.lk, None, j, k)[0] for j, k in pairs]
        for x, y in reversed(list(zip(b, o))):
            q = round(dot(rest, y) / dot(y, y))
            rest = [u - q * v for u, v in zip(rest, x)]
        d = [-u // GAP for u in rest[:m]] + [0] * (n - m)
        SHIFTS.append((max(map(abs, d)), max(map(abs, rest[m:]))))
        c.lk = add(c.lk, d)
        return [(u + UPS * v) % Q2 for u, v in zip(ko, d)]
    r = E.run(net, t, [0], first=first, shift=shift if pairs else None)
    return r if r and r["passed"] and all(E.exact(r, p) for p in range(4)) else None


def signs(drop, long=10 * 2**87, count=40):
    """Right guesses at the sign of an honest phase from one digit, and sessions that passed with exact products."""
    rs = [r for k in range(count) for r in [session(Ring(k, drop), 2, {2: long}, ((3, 2),))] if r]
    return sum((r["ms"][0]["c"][2][0] == 1) == (r["ps"][0].ph[3][0] > 0) for r in rs), len(rs)


def two(drop, names, want, long=7 * 2**87):
    """Phases +L and -L in two ciphertexts that meet a third. Where the two digits differ, the first is the guess. names are the streams of the two honest masks.
    Gives right guesses, guesses, sessions run, sessions in all, and whether the skip is sound: it read the masks that the party formed, all cross terms lie within 2^169, and the digits agree in 20 skipped sessions."""
    right = differ = ran = k = tried = 0
    sound = True
    while differ < want:
        k += 1
        seed = Ring(k).rng.bytes(32)
        ms = [normal(seed, ("pm", p), 1)[0] for p in names]
        skip = min(ms) > 2**169 or max(ms) < -2**169
        if skip and tried == 20:
            continue
        r = session(Ring(k, drop), 2, {2: long, 0: -long}, ((3, 2), (3, 0)))
        if not r:
            return right, differ, ran, k, False
        (h, c), x, y = r["ps"], r["ms"][0]["c"][2][0], r["ms"][0]["c"][3][0]
        sound &= h.masks[2:] == ms and all(abs(add(mul(h.ph[3], c.ph[j]), mul(c.ph[3], h.ph[j]))[0]) < 2**169 - 2**160 for j in (2, 0)) and not (skip and x != y)
        tried, ran, differ, right = tried + skip, ran + 1, differ + (x != y), right + (x != y and (x == 1) == (h.ph[3][0] > 0))
    return right, differ, ran, k, sound


def again(net, t=17):
    """Four passes through the key step and the products on shifted sums move a term by known multiples of the honest secret. Each coefficient is the one value in [-48, 48] that fits all digits.
    A last pass on the true sums ends well, and the secret opens the honest upload."""
    steps = [REST // t] + [int.from_bytes(flow(20, "step", j), "little") % REST for j in range(3)]
    back = E.inverse(A[2])

    def first(ps, up, sums):
        out = []
        for u in steps:
            ps[1].key(**dict(sums, ct=sums["ct"][:3] + [[(x - u * y) % REST for x, y in zip(sums["ct"][3], back)]]))
            out.append(ps[1].multiply(ko=[0] * n))
        return out
    r = E.run(net, t, [1], first=first)
    if not r or not r["passed"]:
        return False

    def fits(i, s):
        start = lo = r["ms"][1]["c"][2][i] * Q // t
        hi = lo + Q // t + 1
        for u, m in zip(steps, r["seen"]):
            x = start + centre([m["c"][2][i] * Q // t - D * u * s - start], Q)[0]
            lo, hi = max(lo, x), min(hi, x + Q // t + 1)
        return lo < hi
    found = [[s for s in range(-48, 49) if fits(i, s)] for i in range(n)]
    return all(len(x) == 1 for x in found) and slots(centre(add([D * u for u in r["up"][1]["ct"][3]], neg(mul(A[3], [x[0] for x in found]))), Q)) == r["ps"][1].val[3]


if __name__ == "__main__":
    results = []

    def check(name, ok):
        results.append(bool(ok))
        print("ok  " if ok else "FAIL", name)

    print("bits of Q1 %d; log2 of the widths: noise %.1f, mask of the key %.1f, mask of a product %.1f, mask of a projection %.1f" % (Q.bit_length(), *(log2(WIDTH[x]) for x in ("nz", "kd", "pm", "ym"))))
    check("honest runs among 2, 5 and 17 parties pass with exact products and true signs", all(E.honest(t)(Ring(t)) for t in (2, 5, 17)))
    gone, kept = ([again(Ring(k, drop)) for k in range(5)] for drop in (["once"], []))
    check("row 1: four more passes through the key step and the products give the secret of the session, and the run ends well: %d of 5, and %d under the rule" % (sum(gone), sum(kept)), all(gone) and not any(kept))
    gone, kept = signs(["mask"]), signs([])
    check("row 8, no mask: one digit gives the sign of an honest phase: right in %d of %d sessions that pass, and in %d of %d under the rule" % (gone + kept), gone[0] == gone[1] >= 36 and kept[1] >= 36 and abs(kept[0] - kept[1] / 2) < 10)
    gone, kept = two(["mask apart"], (0, 0), 12), two([], (2, 3), 40)
    check("row 8, one mask for two pairs: two digits that differ give this sign: right in %d of %d, and in %d of %d under the rule" % (gone[:2] + kept[:2]), gone[0] == 12 and abs(kept[0] - 20) < 10 and gone[4] and kept[4])
    phase = sqrt(WIDTH["nz"] ** 2 + D**2 / 12)
    print("     with one mask the digits differed in %d of %d sessions (2^%.1f), of which %d ran; by the widths 2^%.1f, and 2^%.1f at 17 parties on phases ten times as long"
          % (gone[1], gone[3], log2(gone[1] / gone[3]), gone[2], *(log2(2 / pi * x * 2**87 * phase / WIDTH["pm"]) for x in (7, 70))))
    check("all shifts of the opened key lie under 2^%.1f, where E1 allows 2^%.1f, and leave the edges within 2^%.1f" % (log2(max(x[0] for x in SHIFTS)), log2(2 * BKEY), log2(max(x[1] for x in SHIFTS))), max(x[0] for x in SHIFTS) < BKEY and max(x[1] for x in SHIFTS) < 2**156)
    far = lambda t, x: sum(bool(session(Ring(k), t, {2: x * 2**87, 0: -x * 2**87}, ())) for k in range(3))
    check("two phases of 70 * 2^87 pass E2 at 17 parties: %d of 3; controls, 11 * 2^87 at two parties and 100 * 2^87 at 17: %d and %d of 3" % (x := (far(17, 70), far(2, 11), far(17, 100))), x == (3, 0, 0))
    net = Ring(0)
    check("control: E1 refuses a shift of 2^45 at two parties", not E.run(net, 2, [0], shift=lambda ps, ko: [(ko[0] + UPS * 2**45) % Q2] + ko[1:]) and net.refused[0][2] == "E1")
    print("%d of %d checks hold" % (sum(results), len(results)))
    sys.exit(0 if all(results) else 1)
