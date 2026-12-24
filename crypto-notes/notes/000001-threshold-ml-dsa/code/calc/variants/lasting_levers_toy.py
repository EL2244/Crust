#!/usr/bin/env python3
"""Plays against Table 1 and the list of rules in section 4 of proofs/glaze-lasting-levers.md, on the small ring of _lasting_session.py.

Run: python3 lasting_levers_toy.py
Two samples, their squares and their cross, products and sums by carries, hashed weights and projections, two blocks of one coin and one group of two lanes.
Commitments to masks and pads and the call Check are ideal. The coordinator and parties 4 and 5 are corrupt.
The model has one class, no K2 and no signature. After a long shift the judge tells the true phase from a decoy, and does not solve for it.
security/attacks-glaze-levers-rules.py plays five of the rules at full size, and lasting_levers_key.py goes on to the engine key.
"""
from fractions import Fraction

from _inputs_kit import Net, controls
from _lasting_session import *

BAD, W, BITS, TWO = (4, 5), 61, 6, [(0, 0), (1, 1), (0, 1)]
LONG = O([Q // 7 + 12345 * i for i in range(NS)])
SOURCES, PLAIN, SPARES, HALF = [(0, 8), (1, 9)], [12, 13], [((2, 3), 14), ((4, 5), 15)], pow(2, -1, P)
root = lambda v: next((r for r in range(1, P // 2 + 1) if r * r % P == v), None)
pairs = lambda x, y: np.concatenate([mul(cut(x)[j], cut(y)[k]) for j, k in TWO])
square = lambda x: x % DEG + DEG * (x // DEG)
FRAME = np.array([[0, 0, FIELD], [1, 0, 1], [0, 1, 0]], object)


def cross_ds(a, ct, f):
    x, out = cut(inner(a, f[:RANK * DEG])), []
    for j, k in TWO:
        t = sum(mul((mul(a[j][u], a[k][v]) + (mul(a[j][v], a[k][u]) if u != v else 0)) % Q, y) for (u, v), y in zip(PAIRS, cut(f[RANK * DEG:])))
        out.append((t - mul(cut(ct)[j], x[k]) - mul(cut(ct)[k], x[j])) % Q)
    return np.concatenate(out)


def hashed(vw, beta=True):
    b = res(3, Q, "beta", vw) * beta
    return res(3 * M, Q, "chi", vw).reshape(3, M), (b[0] * np.eye(3, dtype=object).astype(int) + b[1] * FRAME + b[2] * FRAME.dot(FRAME)) % Q


def lane(view, l, sq):
    """The weight of the last opening, those of the two squares, and the two forms."""
    psi, o0, o1 = (int(x) + 1 for x in res(3, P - 1, "lane", view, l))
    f = [HALF * pow(root(v) or 1, -1, P) % P for v in sq]
    c = psi * f[0] * f[1] * pow(2 * o0, -1, P) % P
    return psi, (o0 * o0 % P, (o1 * o1 + c * c) % P), ((o0, c), (0, o1)), f


def few(G, rows): return G * (np.arange(M) < rows).astype(int).astype(object)[:, None]  # a matrix with fewer rows than a sample has columns
def listed(net, sid, S, i=None): return [H("sample", next((v[0] for k, v in net.book.items() if k[:2] == (sid, j) and (i in (None, j) or k[2:] == (i,))), 0)) for j in S]  # stands for the listed samples of y, as party i got them


class Lever(Signer):
    def second(s): return "zeta'" if s.uses("two kinds") else "zeta"

    @step("nonces")
    def upload(s, nonces):
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        s.sid = s.dg = H("sid", s.st["name"], s.S, nonces)
        s.a, s.f, s.nz, s.pad = vec(s.st["name"], s.sid), weight(s.S, s.i) * s.st["f"] % Q, s.gauss(SIG, NS), s.zs(NS, Q, "upload", s.sid)
        sa = (inner(s.a, s.f[:RANK * DEG]) + s.nz + s.pad) % Q
        s.ct = (sa >> CUT << CUT) + 2 ** (CUT - 1)
        s.ph, s.y, s.rnd, s.at = s.nz - (sa - s.ct), s.gauss(SY, M), [s.fresh()], 1
        s.early_u = slots(s.ph)[PLAIN]
        for h in s.o:
            s.net.book[s.sid, s.i, h] = s.y, s.toward(h, 3, "zeta"), s.toward(h, 3, s.second())
        return dict(ct=sa >> CUT, cm=[H("cm", s.sid, s.i, 0, s.rnd[0])])

    @step("ct", "carry", "cm")
    def toss1(s, ct, carry, cm):
        s.turn(1)
        s.need(own_commitment=cm.get(s.i) == [H("cm", s.sid, s.i, 0, s.rnd[0])])
        s.need(handed_first=all((s.sid, j, s.i) in s.net.book for j in s.o), range_of_carries=all(0 <= x < len(s.S) for x in carry))
        s.held = {j: s.net.book.get((s.sid, j, s.i)) for j in s.o}
        if s.i == s.S[0]:
            move = np.append(O(carry) * (2**W - Q), O([0] * DEG))
            s.ct, s.ph = s.ct - move, s.ph - move
        s.sum, s.cm = (ct << CUT) + len(s.S) * 2 ** (CUT - 1), cm
        s.view(ct, cm, listed(s.net, s.sid, s.S, s.S[0] if s.corrupt else s.i) if s.uses("masks in the digest") else 0)  # a cheater follows the view of rank 0
        s.first = s.dg
        return s.opening(0, 2)

    @step("rnd", "tags")
    def project(s, rnd, tags):
        """With hashed projections the text sends z beside the piece of the toss. The model keeps the two messages apart, and G reads only the digest after Upload."""
        s.turn(2)
        s.need(own_piece=rnd.get(s.i) == s.rnd[0])
        total = s.total(0, rnd, tags)
        s.G = few(gmat(H("G", s.first) if s.net.hashed else total), s.net.rows)
        s.z, s.at = s.y + s.G.dot(s.ph), 3
        return s.z

    def claim(s, j, book): return (s.chi.dot(book[0] - s.G.dot(inner(s.a, weight(s.S, j) * s.net.world[0][j]["f"][:RANK * DEG] % Q))) + book[1] + s.beta.dot(book[2])) % Q

    @step("z")
    def test(s, z):
        s.turn(3)
        s.need(K3=lambda: sum((z - s.z) ** 2) <= len(s.o) * B1)
        before, s.zsum = s.dg, z
        s.view(z)
        s.chi, s.beta = hashed(s.dg if s.uses("z in the view") else before, s.uses("beta"))
        s.at = 4
        return {h: (lambda x: (x, s.tag(h, s.i, h, s.dg, x)))(s.claim(s.i, s.net.book[s.sid, s.i, h])) for h in s.o}

    @step("hand")
    def multiply(s, hand):
        s.turn(4)
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, {j: x[0] for j, x in hand.items()})
        bad = {j for j in s.o if any((hand[j][0] - s.claim(j, s.held[j] or s.net.book[s.sid, j, s.i])) % Q)}
        s.st["marks"] |= bad
        if bad:
            raise Refused("keys")
        got = sum(hand[j][0] for j in s.o) + s.toward(s.i, 3, "zeta") + s.beta.dot(s.toward(s.i, 3, s.second()))
        s.need(K4=not any((got - s.chi.dot(s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad))) % Q))
        ow, pm, s.dg0 = pairs(s.ph, s.ph), s.gauss(SPM, 3 * DEG), s.dg
        X = cross_ds(s.a, s.sum, s.f) - ow + pm + pairs(s.sum, s.sum) * (s.i == s.S[0]) + (s.zs(3 * DEG, Q, "product", s.dg) if s.uses("pad on products") else 0)
        X %= Q
        s.ps, s.sh, s.at, s.known = slots(X - pm + ow), slots(s.ph), 5, {}
        return dict(cy=(X << BITS) // Q, sq=s.squares(0))

    def squares(s, b): return (s.ps[list(SOURCES[b])] + s.zs(2, P, "squares", b, s.dg)) % P

    def last(s, b, sq):
        s.need(C7=all(root(v) for v in sq))
        f, (x, y) = lane(0, 0, sq)[3], SOURCES[b]
        s.known[b] = [list(sq)]
        s.view(sq)
        return (f[0] * HALF * s.sh[x] + f[1] * HALF * s.sh[y] + f[0] * f[1] * s.ps[2 * DEG + b] + HALF * HALF * (s.i == s.S[0]) - s.sh[PLAIN[b]] + s.zs(1, P, "last", b, s.dg)[0]) % P

    @step("sq", "kappa")
    def program(s, sq, kappa):
        s.turn(5)
        if any(not 0 <= e < len(TWO) for e in kappa):
            raise Refused("fields")
        s.need(own_rank=all(s.S[e % len(s.S)] == s.i for e in kappa))
        for e, k in kappa.items():
            s.ps[DEG * e:DEG * e + DEG] -= slots(Q * O(k))
        t, s.at = s.last(0, sq), 6
        return np.append((O(s.ps[a] + s.ps[b] - s.sh[u] for (a, b), u in SPARES) + s.zs(2, P, "spare", s.dg)) % P, t)

    @step("t")
    def ready(s, t):
        s.turn(6)
        s.ss, s.group, s.at = t[:2], True, 7
        s.known[0].append(t[2])
        s.view(t)
        s.dgs = {0: s.dg}
        return s.squares(1)

    @step("sq")
    def ahead(s, sq):
        s.turn(7)
        s.at = 8
        return s.last(1, sq)

    @step("t")
    def ready_again(s, t):
        s.turn(8)
        s.known[1].append(t)
        s.view(t)
        s.dgs[1], s.at = s.dg, 9
        return True

    @step("block")
    def call(s, block):
        if block not in s.dgs or not s.group:
            raise Refused("fields")
        s.group, s.block = False, block
        s.v1 = H("V1", s.dgs[block if s.uses("digest of the block") else 0], block)
        s.lanes = [lane(s.v1, l, s.known[block][0]) for l in range(2)]
        x = s.sh[list(SOURCES[block])]
        return (O(O(form).dot(x) - s.sh[sp] for z, (pl, _) in zip(s.lanes, SPARES) for form, sp in zip(z[2], pl)) + s.zs(4, P, "df", s.v1)) % P

    @step("df")
    def weigh(s, df):
        a, (sq, t), (x, y), ok = s.net.slots(s), s.known[s.block], SOURCES[s.block], True
        if len(df) != 2 * len(s.lanes):
            raise Refused("fields")
        forms = all((O(form).dot(a[[x, y]]) - a[sp] - d) % P == 0 for (form, sp), d in zip([(g, e) for z, (pl, _) in zip(s.lanes, SPARES) for g, e in zip(z[2], pl)], df))
        for l, ((psi, on, _, f), (pl, u)) in enumerate(zip(s.lanes, SPARES)):
            lf = psi * (t - f[0] * HALF * a[x] - f[1] * HALF * a[y] - HALF * HALF + a[PLAIN[s.block]]) + on[0] * sq[0] + on[1] * sq[1]
            ok &= (lf - sum(2 * d * a[e] + d * d for d, e in zip(df[2 * l:2 * l + 2], pl)) - a[u] - s.ss[l]) % P == 0
        s.need(claims_on_forms=forms, lane=ok)
        return True


class Run:
    def __init__(r, net, S, until=None, block=1, hashed=False, rows=M, **hook):
        net.hashed, net.rows = hashed, rows
        net.world, net.book = getattr(net, "world", None) or deal(net), getattr(net, "book", {})
        net.slots = lambda p: slots(r.phase(p))
        r.net, r.S, r.hook, r.log, r.ok = net, S, hook, {}, False
        r.p = {i: Lever(net, i, net.world[0][i], i in BAD) for i in S}
        try:
            r.go(until, block)
        except StopIteration:
            pass

    def phase(r, p): return cen(p.sum - inner(p.a, r.net.world[1] % Q), Q)

    def all(r, name, msg, until):
        out = r.log[name] = {}
        for i in sorted(r.S, key=lambda i: i in BAD):
            out[i] = getattr(r.p[i], name)(**r.hook.get("to " + name, lambda r, i, m: m)(r, i, msg(i)))
        r.hook.get(name, lambda r, o: None)(r, out)
        if name == until or any(v is None for i, v in out.items() if i not in BAD):
            raise StopIteration
        return out

    def go(r, until, block):
        A, total = lambda name, msg: r.all(name, msg, until), lambda o: sum(o.values()) % P
        no = A("start", lambda i: dict(S=r.S, form="late"))
        up = A("upload", lambda i: dict(nonces=no))
        c = sum(u["ct"] for u in up.values())
        wrapped = np.append(c[:DEG] % 2 ** (W - CUT), c[DEG:])
        t1 = A("toss1", lambda i: dict(ct=wrapped, carry=list(c[:DEG] >> (W - CUT)) if i == r.S[0] else [], cm={j: up[j]["cm"] for j in r.S}))
        z = A("project", lambda i: dict(rnd={j: t1[j][0] for j in r.S}, tags={j: t1[j][1][i] for j in r.S if j != i}))
        e = A("test", lambda i: dict(z=sum(z.values())))
        pf = A("multiply", lambda i: dict(hand={j: e[j][i] for j in r.S if j != i}))
        k = cut((sum(x["cy"] for x in pf.values()) * 2 + len(r.S) + 2**BITS) >> BITS + 1)
        off = np.concatenate([slots(Q * x) for x in k])
        o1 = A("program", lambda i: dict(sq=(sum(x["sq"] for x in pf.values()) - off[list(SOURCES[0])]) % P, kappa={e: x for e, x in enumerate(k) if r.S[e % len(r.S)] == i}))
        s1 = A("ready", lambda i: dict(t=total(o1)))
        o2 = A("ahead", lambda i: dict(sq=total(s1)))
        A("ready_again", lambda i: dict(t=total(o2)))
        df = A("call", lambda i: dict(block=block))
        A("weigh", lambda i: dict(df=total(df)))
        r.ok = True

    def false(r, b=1):
        p, a = r.p[r.S[0]], r.net.slots(r.p[r.S[0]])
        bit = lambda x: int(a[x] <= P // 2)
        return any((a[x] ** 2 - v) % P for x, v in zip(SOURCES[b], p.known[b][0])) or (p.known[b][1] + a[PLAIN[b]] - bit(SOURCES[b][0]) * bit(SOURCES[b][1])) % P != 0


def honest(S, block):
    def run(n):
        while True:
            r = Run(n, S, block=block, hashed=len(S) == 4)
            if r.ok or {x[2] for x in n.refused} - {"C7", "K2"}:
                return r.ok and not r.false(0) and not r.false(1) and (sum(p.early_u for p in r.p.values()) - n.slots(r.p[S[0]])[PLAIN]).dot(O([1, 1])) % P == 0
            n.refused.clear()
    return run


def leak(r, move=None, on=slice(None)):
    """Do the bits of party 0 fit its true phase, and not a decoy in the same class modulo P L? A play may name the move to the decoy and the coefficients that count."""
    if r.log.get("multiply", {}).get(0) is None:
        return False
    p, tp = r.p[0], r.phase(r.p[0])
    w = lag([0] + [j + 1 for j in BAD], 1)
    known = weight(r.S, 0) * (w[1] * r.net.world[0][4]["f"] + w[2] * r.net.world[0][5]["f"]) % Q
    pad = sum(res(3 * DEG, Q, "zs", p.st["k"][j], ("product", p.dg0)) for j in p.o if j in BAD)

    def fits(move):
        t, ph = tp + move, p.ph + move
        X = (weight(r.S, 0) * w[0] * (pairs(t, t) - pairs(p.sum, p.sum)) + cross_ds(p.a, p.sum, known) - pairs(ph, ph) + pairs(p.sum, p.sum) + pad) % Q
        return all(min(x, 2**BITS - x) <= 1 for x in (((X << BITS) // Q - r.log["multiply"][0]["cy"]) % 2**BITS)[on])
    return fits(0) and not fits(P * L * O(r.net.rng.integers(1, 4, NS)) if move is None else move)


def nearest(r, d, known):
    """The multiple of Q / d that lies next to the share of party 0 in each product, from its bits less known terms. The cheaters try it with and without their pads toward party 0."""
    c, bits = r.p[4], r.log["multiply"][0]["cy"]
    w = lag([0] + [j + 1 for j in BAD], 1)
    theirs = weight(r.S, 0) * (w[1] * r.net.world[0][4]["f"] + w[2] * r.net.world[0][5]["f"]) % Q
    known = known + cross_ds(c.a, c.sum, theirs) + (1 - weight(r.S, 0) * w[0]) * pairs(c.sum, c.sum)
    pad = sum(res(3 * DEG, Q, "zs", r.p[j].st["k"][0], ("product", c.dg0)) for j in r.S if j in BAD)
    return [(2 * d * (((2 * bits + 1) * Q >> BITS + 1) - x) + Q) // (2 * Q) % d for x in (known % Q, (known + pad) % Q)]


def modulo_nine(n):
    """Parties 0 and 3 are honest, and the share of party 0 holds 10/9 of the key. So its bits give each product of total phases modulo 9. A search on the two squares and
    the cross then leaves a few pairs of phases modulo 9, which L = 6 does not fix."""
    r = Run(n, [0, 3, 4], until="multiply")
    small = np.indices((3,) * DEG).reshape(DEG, -1).T
    product = lambda x, y: np.stack([sum(x[:, i] * y[:, (k - i) % DEG] * (1 if i <= k else -1) for i in range(DEG)) for k in range(DEG)], 1)
    fit = lambda x, y, v, m: ((product(x, y) - v) % m == 0).all(1)
    roots = lambda v: [y for a in small[fit(small, small, v, 3)] for x in [a + 3 * small] for y in x[fit(x, x, v, 9)]]
    for bits in nearest(r, 9, 0):
        v = [x.astype(int) for x in cut(-Q * bits % 9)]
        left = [np.append(x, y) for x in roots(v[0]) for y in roots(v[1]) if fit(x[None], y[None], v[2], 9)[0]]
        if len(left) <= 4 and any(all((r.phase(r.p[0]) - x) % 9 == 0) for x in left):
            return True
    return False


def halves(count):
    """Under all rules, on a matrix of four rows: party 4 shifts sample 0 by one half and sends its projection modulo Q, which is short if the four entries on the shift are even.
    For each session that passes K3 and K4 it gives the products whose bits give the phase of party 0 modulo 2, and those that tell it from a decoy in its class modulo 3 P and modulo 6 P."""
    n, out, at = Net(1), [], lambda e: slice(DEG * e, DEG * e + DEG)
    for _ in range(count):
        r = Run(n, [0, 4, 5], until="multiply", rows=4, upload=lambda r, out: shift(r, out, O([(Q + 1) // 2] + [0] * (NS - 1))), project=lambda r, out: out.update({4: cen(out[4], Q)}))
        if r.log.get("multiply", {}).get(0) is not None:
            others, odd = r.p[4].ph + r.p[5].ph, O(2 * n.rng.integers(0, 2, NS) + 1)
            read = [e for e in range(3) if any(all((cut(x)[e] - cut(r.p[0].ph)[TWO[e][1]]) % 2 == 0) for x in nearest(r, 2, pairs(others, others)))]
            out.append((read, *([e for e in range(3) if leak(r, P * d * odd, at(e))] for d in (3, 6))))
    return out, {x[2] for x in n.refused}


def shift(r, out, by=LONG):
    p = r.p[4]
    sa = (p.ct + by) % Q
    new = (sa >> CUT << CUT) + 2 ** (CUT - 1)
    p.off = cen(new - p.ct, Q)
    p.ph, p.ct, out[4]["ct"] = p.ph + p.off, new, sa >> CUT


def short(r, out): out[4] = out[4] - r.p[4].G.dot(r.p[4].off)
one = lambda **h: lambda n: leak(Run(n, [0, 4, 5], until="multiply", upload=h.pop("upload", shift), **h))


def late_pad(n):
    def up(r, out):
        shift(r, out)
        r.kept = n.book.pop((r.p[4].sid, 4, 0))

    def fit(r, i, m):
        if i == 4:
            chi = hashed(H("view", r.p[4].dg, (m["z"],)))[0]
            n.book[r.p[4].sid, 4, 0] = r.kept[0], (r.kept[1] - chi.dot(r.p[4].G.dot(r.p[4].off))) % Q, r.kept[2]
        return m
    return one(upload=up, project=short, **{"to test": fit})(n)


def fitted_masks(n, toward=(0, 5)):
    """The matrix is hashed, so party 4 reads it before the reply and fits its masks, in the samples for all partners or in those for party 0 only."""
    def fit(r, i, m):
        p = r.p[4]
        if i == 0:
            G = gmat(H("G", H("view", p.dg, (m["ct"], m["cm"], 0 if "masks in the digest" in n.drop else listed(n, p.sid, r.S)))))
            p.y = p.y - G.dot(p.off)
            for h in toward:
                n.book[p.sid, 4, h] = (p.y, *n.book.pop((p.sid, 4, h))[1:])
        return m
    return leak(Run(n, [0, 4, 5], until="multiply", hashed=True, upload=shift, **{"to toss1": fit}))


def own_piece(n):
    """The coordinator lists a commitment and then a piece of its own at the place of party 0, so it knows G before Upload, and party 4 fits its masks."""
    alt = n.rng.bytes(32)

    def up(r, out):
        shift(r, out)
        p = r.p[4]
        p.y = p.y - gmat(toss(p.sid, 0, {0: alt, 4: p.rnd[0], 5: r.p[5].rnd[0]})).dot(p.off)
        for h in p.o:
            n.book[p.sid, 4, h] = (p.y, *n.book[p.sid, 4, h][1:])
    return one(upload=up, **{"to toss1": lambda r, i, m: dict(m, cm=m["cm"] | {0: [H("cm", r.p[4].sid, 0, 0, alt)]}), "to project": lambda r, i, m: dict(m, rnd=m["rnd"] | {0: alt})})(n)


def replayed(n):
    """A list of nonces serves twice. Vectors and pads repeat, so two samples of party 0 differ by its phases."""
    a = Run(n, [0, 1, 4], until="upload")
    b = Run(n, [0, 1, 4], until="upload", **{"to upload": lambda r, i, m: dict(nonces=a.log["start"])})
    x, y = a.log["upload"][0], b.log["upload"][0]
    return y is not None and any(a.p[0].ph - b.p[0].ph) and not any((((x["ct"] - y["ct"]) << CUT) - a.p[0].ph + b.p[0].ph) % Q)


def near_vector(basis, target):
    """A textbook reduction and rounding, on integers: the target less a near point of the lattice."""
    b = [list(x) for x in basis]

    def gram():
        out = []
        for x in b:
            y = [Fraction(v) for v in x]
            for u in out:
                c = sum(p * q for p, q in zip(x, u)) / sum(q * q for q in u)
                y = [p - c * q for p, q in zip(y, u)]
            out.append(y)
        return out
    dot, k, g = lambda x, y: sum(p * q for p, q in zip(x, y)), 1, gram()
    while k < len(b):
        for j in range(k - 1, -1, -1):
            c = round(dot(b[k], g[j]) / dot(g[j], g[j]))
            b[k] = [p - c * q for p, q in zip(b[k], b[j])]
        mu = dot(b[k], g[k - 1]) / dot(g[k - 1], g[k - 1])
        if dot(g[k], g[k]) >= (Fraction(3, 4) - mu * mu) * dot(g[k - 1], g[k - 1]):
            k += 1
        else:
            b[k], b[k - 1], k = b[k - 1], b[k], max(k - 1, 1)
            g = gram()
    for j in range(len(b) - 1, -1, -1):
        c = round(dot(target, g[j]) / dot(g[j], g[j]))
        target = [p - c * q for p, q in zip(target, b[j])]
    return target


def fitted_z(n, size=11):
    """The weights are known before z, so party 4 moves its projection by a short vector that cancels the error in all three lanes."""
    def fit(r, out):
        short(r, out)
        p = r.p[4]
        chi = hashed(p.dg)[0]
        rows = [[int(x) for x in list(chi[l][:size]) + [chi[l].dot(p.G.dot(p.off)) % Q]] for l in range(3)]
        for i in range(3):
            rows[i] = [x * pow(rows[i][i], -1, Q) % Q for x in rows[i]]
            rows = [x if j == i else [(u - x[i] * v) % Q for u, v in zip(x, rows[i])] for j, x in enumerate(rows)]
        basis = [[Q * (i == j) for j in range(size)] for i in range(3)] + [[-rows[j][i] % Q for j in range(3)] + [int(i == j) for j in range(3, size)] for i in range(3, size)]
        out[4] = out[4] + O(near_vector(basis, [x[-1] for x in rows] + [0] * (size - 3)) + [0] * (M - size))
    return one(project=fit)(n)


def on_phases(r, w, got):
    """got claims to be w times the pad of parties 0 and 1. The cheaters take it off both samples and cancel the key. True if this leaves an exact relation on the two phases."""
    sides, bad = [], [r.net.world[0][j] for j in BAD]
    for p, sign in ((r.p[0], 1), (r.p[1], -1)):
        lg = lag([0] + [j + 1 for j in BAD], p.i + 1)
        theirs = weight(r.S, p.i) * (lg[1] * bad[0]["f"] + lg[2] * bad[1]["f"])[:RANK * DEG] % Q
        sides.append((weight(r.S, p.i) * lg[0], w.dot(p.ct - res(NS, Q, "zs", bad[0]["k"][p.i], ("upload", p.sid)) - inner(p.a, theirs)) - sign * got))
    (x, u), (y, v) = sides
    return any((w % Q).flat) and not any((y * u - x * v - w.dot(y * r.p[0].ph - x * r.p[1].ph)) % Q)


def split(n):
    """Two honest parties get two sums z. Their messages toward party 4 then give three sums on the pad of their samples."""
    r = Run(n, [0, 1, 4], until="test", **{"to test": lambda r, i, m: dict(z=m["z"] + (i == 1))})
    a, b, k = r.p[0], r.p[1], r.p[4].st["k"]
    mine = lambda p, use: res(3, Q, "zs", k[p.i], (p.sid, 4, use))
    got = sum(r.log["test"][p.i][4][0] - p.chi.dot(p.z - p.G.dot(p.ct)) - mine(p, "zeta") - p.beta.dot(mine(p, "zeta'")) - p.chi.dot(p.G.dot(res(NS, Q, "zs", k[p.i], ("upload", p.sid)))) for p in (a, b))
    return on_phases(r, (a.chi - b.chi).dot(a.G), got)


def one_kind(n):
    """The same with one kind for both pads: each message is multiplied by the inverse of 1 + beta."""
    r = Run(n, [0, 1, 4], until="test", **{"to test": lambda r, i, m: dict(z=m["z"] + (i == 1))})
    a, b, k = r.p[0], r.p[1], r.p[4].st["k"]

    def undo(p, v):
        rows = [[int(x) + (i == j) for j, x in enumerate(p.beta[i])] + [int(y) for y in np.atleast_1d(v[i])] for i in range(3)]
        for i in range(3):
            k = next(k for k in range(i, 3) if rows[k][i] % Q)
            rows[i], rows[k] = rows[k], rows[i]
            rows[i] = [x * pow(rows[i][i], -1, Q) % Q for x in rows[i]]
            rows = [x if j == i else [(u - x[i] * w) % Q for u, w in zip(x, rows[i])] for j, x in enumerate(rows)]
        return np.array([x[3:] for x in rows], object)
    up = lambda p: p.chi.dot(p.G.dot(res(NS, Q, "zs", k[p.i], ("upload", p.sid))))
    got = sum(undo(p, r.log["test"][p.i][4][0] - p.chi.dot(p.z - p.G.dot(p.ct)) - up(p))[:, 0] - res(3, Q, "zs", k[p.i], (p.sid, 4, "zeta")) for p in (a, b))
    return on_phases(r, undo(a, a.chi.dot(a.G)) - undo(b, b.chi.dot(b.G)), got)


def marked(n):
    def bend(r, i, m):
        if i == 0:
            m["hand"][1] = ((m["hand"][1][0] + 1) % Q, m["hand"][1][1])
        return m
    Run(n, [0, 1, 4], until="multiply", **{"to multiply": bend})
    return 1 in n.world[0][0]["marks"]


def wins(**h):
    def run(n):
        for _ in range(6):
            r = Run(n, [0, 4, 5], **h)
            if "weigh" in r.log:
                return r.ok and r.false()
    return run


def moved_carry(r, i, m):
    """Pair 2 is the cross, and its carries go to rank 2."""
    return dict(m, kappa={2: m["kappa"][2] + O([1] + [0] * (DEG - 1))}) if i == 5 else m


def fitted_block(n):
    """The weights for block 1 are read from the digest of block 0. The coordinator scales both squares and moves the last opening so that both lanes miss it.
    The known weights meet one lane, and a search on the scales meets the other."""
    def sq(r, i, m):
        if not hasattr(r, "fit"):
            view, true = H("V1", r.p[4].dgs[0], 1), [int(x) for x in m["sq"]]
            r.fit = true, 1
            for u in range(2, P // 2):
                for v in range(1, P // 2):
                    new = [true[0] * u * u % P, true[1] * v * v % P]
                    e = [-(on[0] * (new[0] - true[0]) + on[1] * (new[1] - true[1])) * pow(psi, -1, P) % P for psi, on, _, _ in (lane(view, l, new) for l in range(2))]
                    if e[0] == e[1]:
                        r.fit = new, e[0]
                        break
                else:
                    continue
                break
        return dict(sq=O(r.fit[0]))
    return wins(**{"to ahead": sq, "to ready_again": lambda r, i, m: dict(t=(m["t"] + r.fit[1]) % P)})(n)


def moved_form(n):
    """The last opening is moved, and one difference in each lane is fitted to the value of its form. The opened square gives this value up to one sign, which the cheaters guess."""
    def fit(r, i, m):
        p, df = r.p[4], O(m["df"])
        for l, (psi, _, form, _) in enumerate(p.lanes):
            s = form[1][1] * root(p.known[1][0][1]) % P
            x = root((s * s + psi) % P)
            if x is None:
                return m
            df[2 * l + 1] = (df[2 * l + 1] + x - s) % P
        return dict(df=df)
    return any(wins(**{"to ready_again": lambda r, i, m: dict(t=(m["t"] + 1) % P), "to weigh": fit})(n) for _ in range(40))


def long_quotient(n):
    """The matrix is hashed and has four rows. The coordinator adds a long vector of its kernel to the quotients of party 0."""
    def add(r, i, m):
        if i == 0:
            p = r.p[4]
            G = few(gmat(H("G", H("view", p.dg, (m["ct"], m["cm"], listed(n, p.sid, r.S))))), 4)[:4, :5]
            minor = lambda c: round(np.linalg.det(np.delete(G, c, 1).astype(float)))
            m["carry"] = [x + (-1) ** c * minor(c) * (Q // 7 >> 20) * (c < 5) if c < 5 else x for c, x in enumerate(m["carry"])]
        return m
    return any(leak(Run(n, [0, 4, 5], until="multiply", hashed=True, rows=4, **{"to toss1": add})) for _ in range(3))


other_rank = wins(**{"to program": lambda r, i, m: dict(m, kappa={**m["kappa"], 2: O([1] + [0] * (DEG - 1))}) if i == 0 else m})
TABLE = [("K4", "a long shift under a short z shows the noise in the bits of the products", [one(project=short)]),
         ("K3", "a long shift under its true z does the same", [one()]),
         ("handed first", "a pad that is fixed after the weights passes a long shift", [late_pad]),
         ("masks in the digest", "masks that are fitted to a hashed matrix pass a long shift", [fitted_masks, lambda n: fitted_masks(n, [0])]),
         ("range of carries", "a long quotient in the kernel of a hashed matrix passes K3 and K4", [long_quotient]),
         ("z in the view", "a projection that is fitted to the weights passes a long shift", [fitted_z]),
         ("beta", "two sums z give three sums on the pad of two honest samples, and so three relations on their phases", [split]),
         ("two kinds", "with one kind for both pads two sums z do the same", [one_kind]),
         ("tag on opening", "the coordinator has an honest prover marked", [marked]),
         ("pad on products", "the bits of one party give both total phases modulo 9, up to four pairs", [modulo_nine]),
         ("lane", "a false carry of the cross gives a false coin", [wins(**{"to program": moved_carry})]),
         ("claims on forms", "a moved last opening passes on a guess of one sign", [moved_form]),
         ("digest of the block", "a block whose program ran later is fitted to known weights", [fitted_block]),
         ("own nonce", "a replayed list of nonces shows a difference of phases", [replayed]),
         ("own commitment, own piece", "a foreign commitment and piece at the own place pass a long shift", [own_piece])]
IDLE = [("own commitment", "the own commitment alone", [own_piece]),
        ("own piece", "the own piece alone", [own_piece]),
        ("own rank", "the test that carries are those of the own rank", [other_rank]),
        ("C7, echo, commitments, order, unmarked, unmarked now, size, task, tag on the store, pad over all", "the other tests of the base, which its own toy plays", [one(project=short), late_pad])]

if __name__ == "__main__":
    bad = []
    check = lambda name, ok: (print("ok  " if ok else "FAIL", name, flush=True), bad.extend([] if ok else [name]))
    controls(check, TABLE, IDLE, [honest(S, b) for S in ([0, 1, 2], [0, 2, 3, 5], [0, 1, 2, 3, 4, 5]) for b in (0, 1)])
    plain_ = [Run(Net(i), [0, 4, 5], until="multiply") for i in range(10)]
    check("control on the judge: with no shift the bits leave and fit the decoy too, in 10 sessions", all(r.log["multiply"][0] is not None and not leak(r) for r in plain_))
    spoilt = [Run(Net(i), [0, 1, 4], **{"to program": lambda r, i, m: dict(m, kappa={0: m["kappa"][0] + O([1] + [0] * (DEG - 1))}) if i == 0 else m}) for i in range(20)]
    ends = [r.net.refused[-1][2] for r in spoilt]
    check("under all rules a false carry of a square ends the pool at C7 in %d of 20 sessions and at the lane in %d, with no mark" % (ends.count("C7"), ends.count("lane")),
          set(ends) == {"C7", "lane"} and not any(r.ok or p.st["marks"] for r in spoilt for p in r.p.values()))
    seen, why = halves(160)
    check("under all rules a shift by one half passes four rows in %d of 160 sessions, and the others end at %s; the cross then gives a phase modulo 2, and the squares do not" % (len(seen), ", ".join(why)),
          4 <= len(seen) <= 20 and why == {"K3"} and all(x[0] == [2] for x in seen))
    check("so with L = 3, which serves squares, the cross tells the phase from a decoy in its class, and with L = 6 no product does", all(x[1:] == ([2], []) for x in seen))
    raise SystemExit(int(bool(bad)))
