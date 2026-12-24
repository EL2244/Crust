#!/usr/bin/env python3
"""Plays against Table E2 of proofs/glaze-menu.md (section 6). Run: python3 glaze_menu_engine_toy.py   (about a minute)
Part 1 runs the session of lasting_levers_toy.py (degree 8, two samples, Q = 2^61 - 1, L = 6, 24 projections) with free places, summed differences and Check. Samples at free places,
counters, keys, the column test and linear claims are those of proofs/glaze-lasting-samples.md, at its constants for a place modulo Q, on 20 digits of 11 bits for a pair. The store is dealt,
and the products of an own secret or a long tag with the vector of a label are ideal: uniform residues, from which those of the long key follow.
Part 2 runs one wired coin and one lane at the true prime, on ideal slots and products, with the claims of Check tested in the clear.
Part 3 runs a node of depth two and the places of the key on samples that are a value plus a mask of its label, with one digit for a pair and an ideal rounding.
The three parts share no run, and none signs. The coordinator and parties 4 and 5 are corrupt. A row says so if its play is handed a rare draw or a guess.
A play takes sent and public fields (d, z, ct, G, chi, ck) from the object of a party. It reads secrets of an honest party only to compare them with what the coalition has computed."""
import random
from math import log2

import _menu_engine_program as wired
import lasting_levers_toy as levers
from _inputs_kit import H, Net, Party, Refused, controls, step
from lasting_levers_toy import *

CE, LOW, WD, DIG, PL = wired.P, 28, 47 * 10**9, 20, M + 8  # Q2 / Q, the cut, the margin, columns; places: M for fr, six for the group, two masks
Q2, JOIN = CE * Q, O(pow(2, 11 * c, Q) for c in range(DIG))
centre = lambda fs: (fs << LOW) + 2 ** (LOW - 1)
shifts = lambda cs: O(CE // 256 * (97 * cs[a // 28] % 256) for a in range(PL))
own_secret = lambda st, label: res(PL, Q2, "os", st["os"], label)
long_tag = lambda st, h, label: res(DIG * PL, Q2, "lt", st["lt"][h], label).reshape(DIG, PL)
long_key = lambda st, j, h, label: (st[h]["dg"][j][:, None] * own_secret(st[j], label) - long_tag(st[j], h, label)) % Q2


def links(net):
    """The part of the store that samples read: own secrets, and for each ordered pair long tags, digits, and joined tags and keys on the share."""
    st, g = net.world[0], net.rng
    for x in st:
        x.update(os=g.bytes(16), lt={}, tg={}, dg={}, ky={})
    for j, h in ((j, h) for j in range(N) for h in range(N) if h != j):
        st[j]["lt"][h], st[j]["tg"][h], st[h]["dg"][j] = g.bytes(16), res(RANK * DEG, Q, g.bytes(16)), O(g.integers(-1024, 1024, DIG))
        st[h]["ky"][j] = (st[j]["tg"][h] + JOIN.dot(st[h]["dg"][j]) * st[j]["f"][:RANK * DEG]) % Q


def counters(nb, rs):
    """For each column and chunk of 28 places the least counter that keeps all numbers off the ends of their cells, and the tags."""
    mg = WD + 1024 * abs(rs)
    fits = lambda x, m: all(m <= x) and all(x < CE - m)
    ctr = [[next(c for c in range(256) if fits((row[a:a + 28] + CE // 256 * (97 * c % 256)) % CE, mg[a:a + 28])) for a in range(0, PL, 28)] for row in nb]
    return ctr, np.array([(row + shifts(c)) % Q2 // CE for row, c in zip(nb, ctr)], object)


class Free(Lever):
    def second(s): return "zeta'"  # pads toward a verifier fall on free places, and the rule on their two kinds falls with them
    def place(s, j): return "upload", j, s.sid if s.uses("label names the run") else 0
    def part(s, j, x): return inner(s.a, weight(s.S, j) * x % Q)

    @step("nonces")
    def upload(s, nonces):
        out = Lever.upload.__wrapped__(s, nonces)
        s.net.book.update({(s.sid, s.i, h): (0,) for h in s.o})  # the samples of the base on y and on pads fall
        whole = (own_secret(s.st, s.place(s.i)) + s.gauss(2**19.9, PL)) % Q2
        s.w, s.x, s.ctr, s.tg, s.told, s.gap = -(whole // CE) % Q, whole % CE, {}, {}, {}, 0
        s.fs = s.x >> LOW
        for h in s.o:
            s.ctr[h], s.tg[h] = counters((long_tag(s.st, h, s.place(s.i)) + s.gauss(2**32.2, DIG * PL).reshape(DIG, PL)) % Q2, s.x - centre(s.fs))
        s.Y, s.spent, s.rho = near(s.gauss(SW, 3), 0), False, s.w[:M + 6]
        s.d = (np.concatenate([s.y, s.Y, O([0] * 3)]) - s.rho + (s.zs(M + 6, Q, "difference", s.sid) if s.uses("pad on differences") else 0)) % Q
        return dict(out, d=s.d, fs=s.fs, hand={h: s.handed(h) for h in s.o})

    def handed(s, h): return s.ctr[h], s.tag(h, s.i, h, s.sid, s.fs, s.ctr[h])

    def keyed(s, j, fs, ctr):
        s.need(range_of_a_free_sample=all(0 <= x < 2**16 for x in fs))
        return (s.st["dg"][j][:, None] * centre(fs) - long_key(s.net.world[0], j, s.i, s.place(j)) + np.array([shifts(c) for c in ctr], object)) % Q2 // CE

    @step("ct", "carry", "cm", "D", "fs", "hand")
    def toss1(s, ct, carry, cm, D, fs, hand):
        if len(D) != M + 6 or any(len(x) != PL for x in fs.values()):
            raise Refused("count")
        s.tags({j: x[1] for j, x in hand.items()}, "tag_at_Upload", s.sid, fs, {j: x[0] for j, x in hand.items()})
        s.D, s.ky = D, {j: s.keyed(j, fs[j], hand[j][0]) for j in s.o}
        if s.uses("sums in the digest"):
            s.view(D)
        if s.uses("free samples in the digest"):
            s.view([s.fs if j == s.i else fs[j] for j in s.S])
        return Lever.toss1.__wrapped__(s, ct, carry, cm)

    def total(s, e, rnd, tags):
        out = Lever.total(s, e, rnd, tags)
        s.col = np.hstack([res(2 * (PL - 2), Q, "columns", out).reshape(2, -1), np.eye(2, dtype=int).astype(object)])  # the two lanes of the column test
        return out

    def early(s, j, v, x): return s.chi.dot(v[:M] - s.G.dot(s.part(j, x))) % Q
    def omega(s, j, v, x): return (v[M:M + 3] + s.ck[1].dot(v[M + 3:M + 6]) - s.ck[0].dot(s.part(j, x))) % Q
    def claim(s, j, book=None): return s.told.get(j, 0)
    def toward(s, h, count, use): return s.chi.dot(s.D[:M] - s.y + s.rho[:M] + s.gap) % Q if use == "zeta" and hasattr(s, "chi") else O([0] * count)

    def digits(s, ok):
        bad = {j for j in s.o if not (ok[j] or s.corrupt)}
        s.st["marks"] |= bad
        if bad:
            raise Refused("digit test")

    @step("z", "D?", "image?")
    def test(s, z, D=None, image=None):
        s.D = s.D if D is None or s.keeps("sums first") else D
        if image is not None and not s.keeps("the early test reads all sums"):  # the road of Table E4 on which K4 takes a claimed image of the later sample
            s.gap = image - s.G[:, DEG:].dot(s.sum[DEG:])
        Lever.test.__wrapped__(s, z)
        x, u = s.early(s.i, s.w, s.st["f"][:RANK * DEG]), s.col.dot(s.w) % Q
        out = {h: (x, u, H("sums", s.dg, x, u, s.tg[h].dot(s.col.T) % Q, s.early(s.i, JOIN.dot(s.tg[h]) % Q, s.st["tg"][h]))) for h in s.o}
        return {h: (m, s.tag(h, s.i, h, s.dg, m)) for h, m in out.items()}

    @step("hand", "late?")
    def multiply(s, hand, late=None):
        s.turn(4)
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, {j: x[0] for j, x in hand.items()})
        if late and not s.keeps("free samples first"):
            s.ky.update({j: s.keyed(j, *x) for j, x in late.items()})
        sums = lambda j, x, u, dg: ((s.ky[j].dot(s.col.T) - dg[:, None] * u) % Q, (s.early(j, JOIN.dot(s.ky[j]) % Q, s.st["ky"][j]) - JOIN.dot(dg) * x) % Q)
        s.digits({j: got == H("sums", s.dg, x, u, *sums(j, x, u, s.st["dg"][j])) for j, ((x, u, got), _) in hand.items()})
        s.at, s.told = 4, {j: m[0] for j, (m, _) in hand.items()}
        return Lever.multiply.__wrapped__(s, {j: (x, s.tag(j, j, s.i, s.dg, x)) for j, x in s.told.items()})  # the base adds K4 and the products

    @step("claims")
    def check(s, claims):
        s.turn(9)
        s.need(group=not s.spent)
        _, wf, phi, t = check_weights(s.a, s.dg, 0, claims, True, s.uses("beta"))
        s.spent, s.ck, s.at = True, (phi, wf[:, M + 6:M + 9], t, claims), 9
        x = s.omega(s.i, s.w, s.st["f"][:RANK * DEG])
        out = {h: (x, H("check", s.dg, claims, x, s.omega(s.i, JOIN.dot(s.tg[h]) % Q, s.st["tg"][h]))) for h in s.o}
        return {h: (m, s.tag(h, s.i, h, s.dg, claims, m)) for h, m in out.items()}

    @step("hand", "D?")
    def accept(s, hand, D=None):
        s.turn(9)
        D, (phi, beta, t, claims) = s.D if D is None or s.keeps("sums first") else D, s.ck
        s.tags({j: x[1] for j, x in hand.items()}, "tag_in_Check", s.dg, claims, {j: x[0] for j, x in hand.items()})
        s.digits({j: got == H("check", s.dg, claims, x, (s.omega(j, JOIN.dot(s.ky[j]) % Q, s.st["ky"][j]) - JOIN.dot(s.st["dg"][j]) * x) % Q) for j, ((x, got), _) in hand.items()})
        w = cen(sum(hand[j][0][0] for j in s.o) + s.rho[M:M + 3] + D[M:M + 3] - s.Y + beta.dot(s.rho[M + 3:] + D[M + 3:]) + phi.dot(s.sum - s.ct + s.pad), Q)
        s.need(K9=all(abs(w) <= len(s.o) * BW) and all((w + phi.dot(s.ph) - t) % P == 0))
        return True


class Session(Run):
    def all(r, name, msg, until):
        if name == "start":
            if "os" not in r.net.world[0][0]:
                links(r.net)
            r.p = {i: Free(r.net, i, r.net.world[0][i], i in BAD) for i in r.S}
        if name == "toss1":
            up, was = r.log["upload"], msg
            D = sum(u["d"] for u in up.values()) % Q
            msg = lambda i: dict(was(i), D=D, fs={j: up[j]["fs"] for j in r.S}, hand={j: up[j]["hand"][i] for j in r.S if j != i})
        if name == "call":
            a, w = r.net.slots(r.p[r.S[0]]), O(range(1, NS + 1))
            r.claims = [(w, w.dot(a) % P)]  # one true claim on the slots, as the caller forms it
            c = Run.all(r, "check", lambda i: dict(claims=r.claims), until)
            Run.all(r, "accept", lambda i: dict(hand={j: c[j][i] for j in r.S if j != i}), until)
        return Run.all(r, name, msg, until)


pad = lambda p, j, count, *label: (1 if j > p.i else -1) * res(count, Q, "zs", p.st["k"][j], label)
moved = lambda D, at, x: np.concatenate([D[:at], (D[at:at + len(x)] + x) % Q, D[at + len(x):]])


def by(d):
    """Party 4 adds Q // d to the first entry of its first sample. G turns this into multiples of 1/d modulo Q and a short rest."""
    def run(r, out):
        p = r.p[4]
        sa = (p.ct + O([Q // d] + [0] * (NS - 1))) % Q
        new = (sa >> CUT << CUT) + 2 ** (CUT - 1)
        p.off = cen(new - p.ct, Q)
        p.ph, p.ct, out[4]["ct"] = p.ph + p.off, new, sa >> CUT
    return run


def reads(r, d, square=False):
    """From the six bits of each product the coalition computes the phase of party 0 modulo d: on sample 1 from the cross, or twice that on sample 0 from the square."""
    if r.log.get("multiply", {}).get(0) is None:
        return False
    p, q, w = r.p[4], r.p[5], lag([0, 5, 6], 1)
    known = cross_ds(p.a, p.sum, weight(r.S, 0) * (w[1] * p.st["f"] + w[2] * q.st["f"]) % Q) + pairs(p.ph + q.ph, p.ph + q.ph) - sum(pad(x, 0, 3 * DEG, "product", p.dg) for x in (p, q))
    got = cut((2 * d * (((2 * r.log["multiply"][0]["cy"] + 1) * Q >> BITS + 1) - known) % (2 * d * Q) + Q) // (2 * Q) % d)
    true = cut(r.p[0].ph)
    return not any((got[0] - 2 * true[0]) % d if square else (got[2] - true[1]) % d)


lone = lambda square=False, **h: lambda n: reads(Session(n, [0, 4, 5], until="multiply", upload=by(7), project=short, **h), 7, square)
late_sum = lone(**{"to test": lambda r, i, m: dict(m, D=moved(r.p[4].D, 0, -r.p[4].G.dot(r.p[4].off)))})
late_image = lone(True, **{"to test": lambda r, i, m: dict(m, image=r.p[4].G[:, DEG:].dot(r.p[4].sum[DEG:]) - r.p[4].G.dot(r.p[4].off))})
ahead = lambda r, m, x: gmat(H("G", H("view", H("view", r.p[4].dg, (x,)), (m["ct"], m["cm"], listed(r.net, r.p[4].sid, r.S)))))  # the hashed G, if the digest holds x alone beside the fields of the base


def fitted_sum(r, i, m):
    r.G = r.G if hasattr(r, "G") else ahead(r, m, [m["fs"][j] for j in r.S])
    return dict(m, D=moved(m["D"], 0, -r.G.dot(r.p[4].off)))


def parts(p, G, d):
    """The numbers v for which v/d modulo Q meets the shift. A free sample spans one unit of its value, so one v with |v| < d keeps it in range. For d = 1 the sample leaves its range."""
    u = -G.dot(p.off) % Q if d == 1 else cen(-d * G.dot(p.off) % Q, Q) % d
    return u - d * (d * p.x[:M] + u * CE >= d * CE) * (d > 1)


def move(p, v, d, guess):
    """Party 4 forms other samples, counters and tags toward party 0. Its values move by v/d in each column whose digit has the guessed residue modulo d."""
    v, guess, inv = np.append(v, O([0] * (PL - M))), guess[:, None], pow(d, -1, Q)
    x = (p.x + v * CE // d) % Q2
    p.fs = x >> LOW
    p.ctr[0], tg = counters((long_tag(p.st, 0, p.place(4)) + guess * v * CE // d) % Q2, x - centre(p.fs))
    p.tg[0], p.w = (tg - guess * v * inv) % Q, (p.w + v * inv) % Q


def fraction(d, hashed=False, wrong=0, guess=None, until="multiply"):
    """A shift by Q / d under a short z, which free values meet once G is known. The play is handed the 20 digits of party 0 modulo d, with as many wrong ones as the caller names."""
    luck = guess or (lambda n: (n.world[0][0]["dg"][4] + (np.arange(DIG) < wrong)) % d)

    def rest(r, out):
        p = r.p[4]
        out[4] = out[4] - p.G.dot(p.off) + cen((p.G.dot(p.off) + parts(p, p.G, d) * pow(d, -1, Q)) % Q, Q)

    def after(r, i, m):
        if i == 4:
            move(r.p[4], parts(r.p[4], r.p[4].G, d), d, luck(r.net))
        return m

    def before(r, i, m):
        p = r.p[4]
        if i == 0:
            move(p, parts(p, ahead(r, m, m["D"]), d), d, luck(r.net))
            r.log["upload"][4].update(fs=p.fs, hand={h: p.handed(h) for h in p.o})
        return dict(m, fs={**m["fs"], 4: p.fs}, hand={**m["hand"], 4: p.handed(i)}) if i != 4 else m
    hook = {"to toss1": before} if hashed else {"to test": after, "to multiply": lambda r, i, m: dict(m, late={4: (r.p[4].fs, r.p[4].ctr[0])}) if i == 0 else m}
    return lambda n: Session(n, [0, 4, 5], until=until, hashed=hashed, upload=by(d if d > 1 else 7), project=rest, **hook)


shows = lambda d, **k: lambda n: reads(fraction(d, **k)(n), d if d > 1 else 7)


def columns(d, runs=60):
    """Random guesses: the columns in which keys and tags fit the moved values, those with a right guess, and those where the two agree."""
    fit = right = same = 0
    for seed in range(runs):
        n = Net(seed)
        guess = O(n.rng.integers(0, d, DIG))
        r = fraction(d, guess=lambda n: guess, until="test")(n)
        a, p = r.p[0], r.p[4]
        fits, hits = ((a.keyed(4, p.fs, p.ctr[0]) - p.tg[0] - a.st["dg"][4][:, None] * p.w) % Q == 0).all(1), (a.st["dg"][4] - guess) % d == 0
        fit, right, same = fit + fits.sum(), right + hits.sum(), same + (fits == hits).sum()
    return fit, right, same, runs * DIG


def until(n, name, S, **h):
    while True:
        r = Session(n, S, until=name, **h)
        if name in r.log or {x[2] for x in n.refused} - {"C7"}:
            return r
        n.refused.clear()


def bare(n):
    r = Session(n, [0, 1, 4], until="test")
    a = r.p[0]
    got = r.log["test"][0][4][0][0] + a.chi.dot(a.d[:M] - a.z + a.G.dot(a.ct - pad(a, 4, NS, "upload", a.sid)))
    known = a.chi.dot(pad(a, 4, M + 6, "difference", a.sid)[:M])  # the part of the pad that party 4 holds, if there is a pad
    return any(not any((got - k * known - a.chi.dot(a.G.dot(pad(a, 1, NS, "upload", a.sid)))) % Q) for k in (0, 1))


false_claim = lambda r, i, m: dict(claims=[(w, (t + 1) % P) for w, t in m["claims"]])  # what the caller forms after a false opening


def late_check(n):
    fit = lambda r, i, m: dict(m, D=moved(r.p[4].D, M, lanes_of(r.p[4].dg, 0, r.p[4].ck[3])[:, 0]))
    return until(n, "accept", [0, 4, 5], **{"to check": false_claim, "to accept": fit}).log.get("accept", {}).get(0) is True


def two_views(n):
    r = until(n, "check", [0, 1, 4], **{"to check": lambda r, i, m: dict(claims=[((w + (i == 1)) % P, t) for w, t in m["claims"]])})
    a, b = r.p[0], r.p[1]
    known = lambda p: p.d[M:] - pad(p, 4, M + 6, "difference", p.sid)[M:]
    got = sum(r.log["check"][p.i][4][0][0] + known(p)[:3] + p.ck[1].dot(known(p)[3:]) + p.ck[0].dot(p.ct - pad(p, 4, NS, "upload", p.sid)) for p in (a, b))
    return all(abs(cen(got - (a.ck[0] - b.ck[0]).dot(pad(a, 1, NS, "upload", a.sid)), Q)) <= 3 * BW)


def twice(n):
    r = until(n, "check", [0, 4, 5])
    a, first = r.p[0], r.p[0].ck
    again = a.check(claims=[((w + 1) % P, t) for w, t in r.claims])
    second_ = sum(pad(a, j, M + 6, "difference", a.sid) for j in BAD)[M + 3:] - a.d[M + 3:]
    return again is not None and not any((r.log["check"][0][4][0][0] - again[4][0][0] - (first[1] - a.ck[1]).dot(second_) + (first[0] - a.ck[0]).dot(a.part(0, a.st["f"][:RANK * DEG]))) % Q)


def same_place(n):
    a, b = (Session(n, [0, 4, 5], until="project").p[0] for _ in range(2))
    known = lambda p: p.d - sum(pad(p, j, M + 6, "difference", p.sid) for j in BAD)
    return not any((known(a) - known(b))[:M] % Q - (a.y - b.y) % Q)


def marked_(name, bend, last=None):
    """The coordinator changes a field from honest party 1 to honest party 0."""
    def run(n):
        until(n, last or name, [0, 1, 4], **{"to " + name: lambda r, i, m: dict(m, hand={**m["hand"], 1: (bend(m["hand"][1][0]), m["hand"][1][1])}) if i == 0 else m})
        return 1 in n.world[0][0]["marks"]
    return run


plus_one = lambda x: ((x[0] + 1) % Q, *x[1:])
other_counter = lambda c: [[(c[0][0] + 1) % 256] + c[0][1:]] + c[1:]


def whole(S, hashed):
    def run(n):
        r = until(n, "weigh", S, hashed=hashed)
        return all(r.log["weigh"].values()) and not r.false(0) and not r.false(1)
    return run


# ---- part 2
PP, CH, PLAN, POINTS = wired.P, 9, "3a", 16
SIZE = CH + 4 + wired.shape(PLAN, POINTS)[0]
CHAIN, COMB_ = [1000 * c for c in range(CH)] + [10 ** 9], list(range(7, 7 + 16 * 5, 5))
LARGE = dict(wired.SUMS[CH], count=[CH - 1] * 23)  # a table that gives one large count for each value of the sum
OTHER = PLAN + " on other factors"  # the factors of a plan follow from its name
wired.PLANS[OTHER] = wired.PLANS[PLAN]


class Wait(Exception):
    pass


class Coin(Party):
    def __init__(s, net, i, S, corrupt, build=None):
        super().__init__(net, i, corrupt)
        s.i, s.S, s.at, s.sums, s.build = i, S, {}, None, build

    def place(s, x): return CH + 6 if x == CH + 7 and "a mask for each opening" in s.net.drop else x
    def share(s, f, *label): return (sum(c * (s.net.share(s.i, tuple(sorted(map(s.place, k)))) if k else s.i == s.S[0]) for k, c in f.items()) + s.net.zero(s.i, label)) % PP

    def run(s, b, rd):
        """The forms up to round rd, on the values that have opened."""
        out, seen = [], {r: list(v) for r, v in s.got[b].items()}

        def opened(r, f):
            if r > rd:
                raise Wait
            out.append((r, f))
            return seen[r].pop(0) if r < rd else 1
        try:
            wired.coin(CH, OTHER if s.build == "plan" else PLAN, POINTS, CHAIN, COMB_, opened, void=False, sqrt=wired.safe_root, sums=s.sums)
        except Wait:
            pass
        return out

    @step("plan?")
    def task(s, plan=None):
        s.net.met.add("a mask for each opening")
        own = LARGE if s.build == "table" else None
        s.sums, s.got, s.dg, s.group, s.ended = plan if plan and not s.keeps("plan from the row") else own, {}, b"", True, False
        return True

    @step("block")
    def word(s, block):
        if s.ended:
            raise Refused("ended")
        s.need(each_block_once=block not in s.got)
        s.got[block], s.at[block] = {}, 0
        return [s.share(f, s.dg, j) for j, (r, f) in enumerate(s.run(block, 0))]

    @step("block", "sums")
    def more(s, block, sums):
        rd, ended, s.ended = s.at[block], s.ended, True  # a refusal in round 0 or 1 ends the pool
        if ended:
            raise Refused("ended")
        if rd == 0:
            s.need(C7=all(x % PP and wired.residue(x) for x in sums[:CH + 4]), zero=0 < sums[CH + 4] < PP)
        if rd == 1:
            s.need(outside_the_values=not (sums[0] < 23) and sums[0] < PP)
        s.got[block][rd], s.at[block], s.dg, s.ended = list(sums), rd + 1, H(s.dg, sums), False
        return [s.share(f, s.dg, j) for j, (r, f) in enumerate(s.run(block, rd + 1)) if r == rd + 1] or "ready"

    @step("block")
    def call(s, block):
        if s.at.get(block) != 5 or not s.group or s.ended:
            raise Refused("fields")
        s.group, log, left, g = False, s.run(block, 9), {r: list(v) for r, v in s.got[block].items()}, random.Random(H("V1", s.dg))
        psi = s.psi = [g.randrange(PP) * (s.net.met.add("each opening is weighed") or "each opening is weighed" not in s.net.drop or len(f) == 1 or r == 4) for r, f in log]
        s.whole, s.told = wired.add(*[(w, {tuple(sorted(map(s.place, k))): c for k, c in f.items()}) for w, (_, f) in zip(psi, log)]), sum(w * left[r].pop(0) for w, (r, _) in zip(psi, log))
        s.fs = wired.squares_of({k: c for k, c in s.whole.items() if len(k) == 2}, SIZE, sqrt=wired.safe_root)
        s.fs = [s.fs[1], s.fs[0]] + s.fs[2:] if s.build == "order" else s.fs
        return [s.share({**{(j,): x for j, x in enumerate(f)}, (("sp", i),): PP - 1}, "df", i) for i, f in enumerate(s.fs)]

    @step("df")
    def weigh(s, df):
        a, w = s.net.a, [1] * SIZE + [7]
        if len(df) != len(s.fs):
            raise Refused("fields")
        forms = all((sum(x * a[j] for j, x in enumerate(f)) - a["sp", i] - d) % PP == 0 for i, (f, d) in enumerate(zip(s.fs, df)))
        lf = s.told - sum(c * (a[k[0]] if k else 1) for k, c in s.whole.items() if len(k) < 2)
        s.need(claims_on_forms=forms, lane=(lf - sum(x * (d * d + 2 * d * a["sp", i] + a["sp", i] ** 2) for i, (x, d) in enumerate(zip(w, df)))) % PP == 0)
        return True


def coins(n, S=(0, 4, 5), draw=None, lie=None, plan=None, fit=None, stop=None, build=None):
    """One block of one coin. It gives whether party 0 accepted, whether the coin is true, the replies, the parties and the sum of the bits."""
    g, shares = random.Random(n.rng.bytes(8)), {}
    a = n.a = {k: g.randrange(1, PP) for k in list(range(SIZE)) + ["u"] + [("sp", i) for i in range(SIZE + 1)]}
    b = [int(a[i] == wired.safe_root(a[i] ** 2 % PP)) for i in range(CH + 4)]
    total = sum(w * x for w, x in zip(wired.SUMS[CH]["weights"], b))
    a.update(draw(total) if draw else {})
    split = lambda key, v: shares.setdefault(key, (lambda x: dict(zip(S, x + [(v - sum(x)) % PP])))([g.randrange(PP) for _ in S[1:]]))
    n.share, n.zero = lambda i, k: split(k, a[k[0]] * (a[k[1]] if len(k) > 1 else 1))[i], lambda i, label: split(("zero", repr(label)), 0)[i]
    p = {i: Coin(n, i, list(S), i in BAD, build if i == 1 else None) for i in S}
    [x.task(**(dict(plan=plan) if plan else {})) for x in p.values()]
    out, log = [x.word(block=0) for x in p.values()], []
    for rd in range(5):
        sums = [sum(y) % PP for y in zip(*out)]
        log.append((lie or (lambda r, v: v))(rd, sums))
        out = [x.more(block=0, sums=log[-1]) for x in p.values()]
        if None in out or rd == stop:
            return False, True, log, p, total
    out = [x.call(block=0) for x in p.values()]
    df = [sum(y) % PP for y in zip(*out)]
    value = CHAIN[wired.SUMS[CH]["count"][total]] + COMB_[sum(x << i for i, x in enumerate(b[CH:]))]
    return p[0].weigh(df=fit(p[4], df) if fit else df) is True, (a["u"] + log[-1][0] - value) % PP == 0, log, p, total


bend = lambda at, j: lambda r, v: [(x + (r == at and i == j)) % PP for i, x in enumerate(v)]
false_coin = lambda **k: lambda n: (lambda x: x[0] and not x[1])(coins(n, **k))


def empty_slots(p, df):
    """The last opening is moved by 1, which leaves its public weight as a gap. A lane has more spare slots than forms, so some slots have the form 0, two on this coin. Their weighted squares fill the gap."""
    (i, v), (j, w) = [(i, 7 if i == SIZE else 1) for i, f in enumerate(p.fs) if not any(f)][:2]
    x, y = next((x, y) for x in range(99) for y in [wired.safe_root((p.psi[-1] - v * x * x) * pow(w, -1, PP) % PP)] if y is not None)
    return [(d + x * (k == i) + y * (k == j)) % PP for k, d in enumerate(df)]


def shared_mask(n):
    _, _, log, _, total = coins(n, stop=1)
    c, x, y, t = *log[0][CH + 4:], log[1][0]
    return [s for s in range(23) if ((s - t) ** 2 - c * c * pow(s - t, -2, PP) - x + y) % PP == 0] == [total]


def again(n):
    _, _, log, p, _ = coins(n, stop=1)
    if None in [x.word(block=0) for x in p.values()]:
        return False
    t = sum(x.more(block=0, sums=[4 * log[0][0] % PP] + log[0][1:])[0] for x in p.values())
    r, wide = wired.root(log[0][0]), wired.root(4 * log[0][0])
    return (2 * wide * (log[1][0] - t) - (wide - r) * (1 if n.a[0] == r else -1)) % PP == 0


excluded = lambda n: (lambda x: x[0] and x[2][1][0] < 23)(coins(n, draw=lambda s: {CH + 4: (s - (s + 1) % 23) % PP}))
planned = lambda n: all((lambda x: x[0] and 1000 * (CH - 1) <= (n.a["u"] + x[2][-1][0]) % PP < 1000 * CH)(coins(n, plan=LARGE)) for _ in range(3))


# ---- part 3
class Prover(Party):
    """A node is a tree of depth two over the leaf of the key, two blocks of two leaves and an empty place. A pair has one digit, and the key on kappa is its tag plus digit times kappa."""

    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.os, s.digit, s.marks, s.sids = i, s.fresh(), int(net.rng.integers(2, 1000)), set(), set()

    def sample(s, label, v): return (v + int.from_bytes(H(s.os, label)[:8], "little")) % PP
    def echo(s, frm, to, *m): return H("tag", s.net.pairs.setdefault(frozenset((frm, to)), s.net.rng.bytes(32)), frm, to, m)
    def forms(s, rule): return s.net.met.add(rule) or rule not in s.net.drop
    def covered(s, proof): return proof if s.forms("the hash under the tag of a proof") else 0

    @step("sid", "kappa")
    def list(s, sid, kappa):
        if sid in s.sids:
            raise Refused("state")
        s.sids.add(sid)
        s.sid, s.kappa, s.kept, s.held, s.toward, s.done, s.ended = sid, kappa, {}, {}, {}, set(), False
        s.key = s.sample(("key", sid if s.forms("label of the key names the run") else 0), kappa)
        s.leaf = {(b, k): (s.fresh(), s.sample((sid, b), int(s.net.rng.integers(100)))) for b in range(2) for k in range(2)} | {"key": (s.fresh(), s.key)}
        s.h = {x: H("leaf", sid, s.i, x, v) for x, v in s.leaf.items()}
        return s.node()

    def node(s):
        s.roots = [s.h["key"], H("in", s.h[0, 0], s.h[0, 1]), H("in", s.h[1, 0], s.h[1, 1]), b"empty"]
        s.mid = [H("in", *s.roots[:2]), H("in", *s.roots[2:])]
        return H("node", s.sid, s.i, H("in", *s.mid))

    @step("nodes")
    def toss(s, nodes):
        """Toss comes once. The echo that holds all verifiers to one list of nodes is left out, and each play sends one list."""
        if s.kept:
            raise Refused("state")
        s.kept = nodes
        return True

    @step("block", "k", "to")
    def prove(s, block, k, to):
        if block in s.done or s.ended:
            raise Refused("fields")
        s.done.add(block)
        if to not in s.toward or not s.forms("counters once"):
            s.toward[to] = s.fresh(), int(s.net.rng.integers(2 ** 40))
            s.net.tg[s.sid, s.i, to, s.toward[to][0]] = s.toward[to][1], s.kappa
        counters, tg = s.toward[to]
        proof = H("sums", tg, block)
        out = dict(at=(block, k), leaf=s.leaf[block, k], path=[s.h[block, 1 - k], s.roots[(block + 1) ^ 1], s.mid[1 - (block + 1) // 2]], key=s.leaf["key"], up=[s.roots[1], s.mid[1]], counters=counters,
                   own=s.echo(s.i, to, "key", s.sid, s.h["key"], counters), tag=s.echo(s.i, to, "proof", s.sid, block, k, s.leaf[block, k], counters if s.forms("counters in the string of a proof") else 0, s.covered(proof)), proof=proof)
        return out if s.keeps("tags of places stay") else dict(out, tg=tg)

    def key_on(s, who, counters):
        """The ideal rounding: the right key on the counters that the prover formed, and noise on any others."""
        tg, kappa = s.net.tg.get((s.sid, who, s.i, counters), (int.from_bytes(H(counters)[:5], "little"), 1))
        return tg + s.digit * kappa, kappa

    @step("who", "block", "k", "at", "leaf", "path", "key", "up", "counters", "own", "tag", "proof", "tg?")
    def answer(s, who, block, k, at, leaf, path, key, up, counters, own, tag, proof, tg=None):
        ended, s.ended = s.ended, True  # each refusal of this step ends the pool
        if ended:
            raise Refused("ended")
        b, a = (block, k) if s.keeps("place from block and attempt") else tuple(at)
        x = H("leaf", s.sid, who, (block, k), leaf)
        for side, y in zip((a, (b + 1) % 2, (b + 1) // 2), path, strict=True):
            x = H("in", y, x) if side else H("in", x, y)
        if block not in (0, 1) or k not in (0, 1) or H("node", s.sid, who, x) != s.kept[who] or who in s.marks:
            raise Refused("path")
        if who not in s.held or not s.keeps("a held key stays"):
            h = H("leaf", s.sid, who, "key", key)
            s.need(the_key_opens_the_node=H("node", s.sid, who, H("in", H("in", h, up[0]), up[1])) == s.kept[who], tag_on_the_counters=own == s.echo(who, s.i, "key", s.sid, h, counters))
            s.held[who] = key[1], counters
        if tag != s.echo(who, s.i, "proof", s.sid, block, k, leaf, s.held[who][1] if s.forms("counters in the string of a proof") else 0, s.covered(proof)):
            raise Refused("tag")
        ky, kappa = s.key_on(who, s.held[who][1])
        if proof != H("sums", ky - s.digit * kappa, block):
            s.marks.add(who)
            raise Refused("digits")
        s.ended = False
        return leaf[1], s.held[who][0]


def pool(n, sid=b"a", p=None, tree=None):
    n.pairs, n.tg = getattr(n, "pairs", {}), getattr(n, "tg", {})
    p = p or {i: Prover(n, i, i == 4) for i in (0, 1, 4)}
    nodes = {i: x.list(sid=sid, kappa=10 + i + len(sid)) for i, x in p.items()}
    nodes[4] = tree(p[4]) if tree else nodes[4]
    [x.toss(nodes=nodes) for x in p.values()]
    return p


def other_key(first):
    def run(n):
        p = pool(n)
        if first:
            p[0].answer(who=4, block=0, k=0, **p[4].prove(block=0, k=0, to=0))
        m, key = p[4].prove(block=1, k=0, to=0), (p[4].fresh(), (p[4].key + 5) % PP)
        got = p[0].answer(who=4, block=1, k=0, **dict(m, key=key, own=p[4].echo(4, 0, "key", b"a", H("leaf", b"a", 4, "key", key), m["counters"])))
        return got is not None and got[1] != p[4].key
    return run


def renamed(n):
    """Party 4 lists a second leaf under the name of block 0 and attempt 0, at the place of block 1 and attempt 1. It opens one of the two to each verifier."""
    p = pool(n, tree=lambda c: c.h.update({(1, 1): H("leaf", c.sid, 4, (0, 0), c.leaf[1, 1])}) or c.node())
    m = p[4].prove(block=1, k=1, to=0)
    proof = H("sums", p[4].toward[0][1], 0)
    m.update(tag=p[4].echo(4, 0, "proof", b"a", 0, 0, m["leaf"], m["counters"], proof), proof=proof)
    got = p[0].answer(who=4, block=0, k=0, **m), p[1].answer(who=4, block=0, k=0, **p[4].prove(block=0, k=0, to=1))
    return None not in got and got[0][0] != got[1][0]


def two_keys(n):
    p = pool(n)
    a = p[0].prove(block=0, k=0, to=4)["key"][1]
    return (pool(n, b"bb", p)[0].prove(block=0, k=0, to=4)["key"][1] - a) % PP == 1


def swapped(n):
    """The coordinator changes the counters between two honest parties, and then relays the next call as it is."""
    p = pool(n)
    p[1].answer(who=0, block=0, k=0, **dict(p[0].prove(block=0, k=0, to=1), counters=n.rng.bytes(32)))
    p[1].answer(who=0, block=1, k=0, **p[0].prove(block=1, k=0, to=1))
    return 0 in p[1].marks


def other_hash(n):
    """The coordinator changes the hash of sums between two honest parties."""
    p = pool(n)
    p[1].answer(who=0, block=0, k=0, **dict(p[0].prove(block=0, k=0, to=1), proof=n.rng.bytes(32)))
    return 0 in p[1].marks


def shown(n):
    p = pool(n)
    m = p[0].prove(block=0, k=0, to=4)
    return "tg" in m and (p[4].key_on(0, m["counters"])[0] - m["tg"]) // p[4].digit == p[0].kappa


two_counters = lambda n: (lambda p: p[0].prove(block=0, k=0, to=4)["counters"] != p[0].prove(block=1, k=0, to=4)["counters"])(pool(n))
signed = lambda n: (lambda p: all(p[1].answer(who=0, block=b, k=1, **p[0].prove(block=b, k=1, to=1)) == (p[0].leaf[b, 1][1], p[0].key) for b in (0, 1)))(pool(n))

TABLE = [("sums first", "a sum of differences that comes after the toss passes a shift by Q/7, and the products show a phase modulo 7", [late_sum]),
         ("sums first", "a sum that comes after the lanes of Check passes a false claim", [late_check]),
         ("sums in the digest", "a sum that is fitted to a hashed matrix passes the same shift, with the same gain", [lone(hashed=True, **{"to toss1": fitted_sum})]),
         ("free samples first", "free values that move by sevenths after the toss pass a shift by Q/7 on a handed guess of 20 digits modulo 7, and a phase shows modulo 7", [shows(7)]),
         ("free samples first", "the same by fifths and by quarters, on such a guess", [shows(5), shows(4)]),
         ("free samples in the digest", "free values that are fitted by sevenths, fifths or quarters to a hashed matrix do the same, on such a guess", [shows(d, hashed=True) for d in (7, 5, 4)]),
         ("free samples first, range of a free sample", "free samples out of range move by any value after the toss, and pass a shift by Q/7 with no guess", [shows(1)]),
         ("the early test reads all sums", "a claimed image of the later sample cancels a shift of the first, and the square shows a phase modulo 7", [late_image]),
         ("pad on differences", "one difference and one claim give three sums on the pad of two honest samples", [bare]),
         ("label names the run", "a free place that serves two runs shows the difference of two masks", [same_place]),
         ("beta", "two views of Check give sums on the pad of two honest samples", [two_views]),
         ("group", "two calls on one group give exact sums on a share", [twice]),
         ("tag at Upload", "the coordinator has an honest prover marked on a changed counter", [marked_("toss1", other_counter, "multiply")]),
         ("tag on opening", "the same on a listed claim", [marked_("multiply", plus_one)]),
         ("tag in Check", "the same on a listed value of Check", [marked_("accept", plus_one)]),
         ("K4", "a shift by Q/7 under a short z shows a phase modulo 7", [lone()]),
         ("K9", "a false claim passes Check", [lambda n: until(n, "accept", [0, 4, 5], **{"to check": false_claim}).log["accept"][0] is True]),
         ("lane", "a false wire gives a false coin", [false_coin(lie=bend(2, 0))]),
         ("each opening is weighed", "the same if the lane leaves out the wires", [false_coin(lie=bend(1, 2))]),
         ("claims on forms", "a moved last opening passes on the spare slots with the form 0, with no guess", [false_coin(lie=bend(4, 0), fit=empty_slots)] * 6),
         ("zero", "a mask that is zero, which the play is handed, gives a coin of another value", [false_coin(draw=lambda s: {CH + 5: 0})]),
         ("outside the values", "an opened sum among the values, which the play is handed, rules out one value of a coin that is released", [excluded]),
         ("a mask for each opening", "two wires on one mask show the sum of the bits", [shared_mask]),
         ("plan from the row", "a table of counts from a message makes each coin large", [planned]),
         ("each block once", "a block that opens twice, on two squares, shows a bit", [again]),
         ("the key opens the node", "a key that is chosen after the toss is taken", [other_key(False)]),
         ("a held key stays, the key opens the node", "a second key is taken in a later call", [other_key(True)]),
         ("place from block and attempt", "two verifiers take two leaves for one block and attempt", [renamed]),
         ("label of the key names the run", "two pools show the difference of two keys", [two_keys]),
         ("counters once", "two sets of counters leave for one place and verifier", [two_counters]),
         ("tag on the counters, counters in the string of a proof", "the coordinator has an honest prover marked", [swapped]),
         ("the hash under the tag of a proof", "the same on another hash of sums", [other_hash]),
         ("tags of places stay", "a verifier reads the key from its own key and a tag that left", [shown])]
IDLE = [("free samples first", "the rule on late samples, if one of the 20 guesses is wrong", [shows(d, wrong=1) for d in (7, 5, 4)]),
        ("free samples in the digest", "free samples in the digest, if one of the 20 guesses is wrong", [shows(d, hashed=True, wrong=1) for d in (7, 5, 4)]),
        ("free samples first", "the rule on late samples alone, on samples out of range", [shows(1)]),
        ("range of a free sample", "the range of a free sample alone", [shows(1)]),
        ("a held key stays", "the rule that a held key stays, alone", [other_key(True)]),
        ("tag on the counters", "the tag on the counters, alone", [swapped]),
        ("counters in the string of a proof", "the counters in the string of a proof, alone", [swapped]),
        ("C7, K3, echo, commitments, order, unmarked, unmarked now, size, task, tag on the store, handed first, range of carries, masks in the digest, z in the view, "
         "pad on products, own rank, digest of the block, own nonce, own commitment, own piece", "the tests of the bases, on two plays of other rows", [late_check, bare])]

if __name__ == "__main__":
    bad = []
    check = lambda name, ok: (print("ok  " if ok else "FAIL", name, flush=True), bad.extend([] if ok else [name]))
    controls(check, TABLE, IDLE, [whole(S, h) for S in ([0, 1, 2], [0, 2, 3, 5], [0, 1, 2, 3, 4, 5]) for h in (False, True)] + [lambda n: all(coins(n, (0, 1, 2))[:2])] * 6 + [signed])
    for d in (7, 5, 4):
        fit, right, same, count = columns(d)
        check("on random guesses modulo %d a moved list fits %d of %d columns, %d guesses are right, and the two agree in %d; so 20 columns fit with chance 2^%.1f at most"
              % (d, fit, count, right, same, DIG * log2(-(-2048 // d) / 2048)), same == count and abs(fit - count / d) < 3 * (count / d) ** 0.5)
    late, more = {d: fraction(d)(Net(d, ["free samples first"])) for d in range(2, 11)}, {}
    for levers.L in (60, 12, 6):  # the judge of lasting_levers_toy.py compares the phase with another in its class modulo P L
        more[levers.L] = [d for d, r in late.items() if leak(r)]
    check("on late samples and a handed guess the early test passes and the phase shows modulo d for d = %s; this tells more than its class modulo P L at d = %s"
          % ([d for d, r in late.items() if reads(r, d)], "; ".join("%s for L = %d" % (v, k) for k, v in more.items())),
          all(reads(r, d) for d, r in late.items()) and all(v == [d for d in late if k % d] for k, v in more.items()))
    for build, text in (("plan", "the factors of a plan"), ("table", "the table of a chain"), ("order", "the order of forms in a lane")):
        nets = [Net(seed) for seed in range(6)]
        ends = [len(x[2]) == 5 and not x[0] and {y[1] for y in n.refused} == {"weigh"} for n in nets for x in [coins(n, (0, 1, 2), build=build)]]
        check("under all rules, two honest builds that differ in %s pass all rounds and end at the call: %d of 6" % (text, sum(ends)), all(ends))
    raise SystemExit(int(bool(bad)))
