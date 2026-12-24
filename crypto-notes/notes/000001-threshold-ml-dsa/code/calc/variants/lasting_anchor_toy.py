#!/usr/bin/env python3
"""Plays against Table 1 and section 6 of proofs/glaze-lasting-anchor.md, on the small model of _lasting_anchor.py, whose head says what is real and what is ideal.

Run: python3 lasting_anchor_toy.py
The coordinator and parties 4 and 5 are corrupt. A play works if the adversary gets the key or a coefficient of it, gets an honest party marked, or gets an exact relation on honest noise.
For product shares and for the noise of the anchor a judge hands it the true value and a decoy, and the play works if only the true one fits.
The last lines play limits of the design, which work under all rules.
"""
import itertools

import numpy as np

from _inputs_kit import controls
from _lasting_anchor import *
from lasting_pool_toy import BAD, Run, claims, early_err, false_sum, known, leak, retag, shift, short_z


class Session(Run):
    def __init__(r, net, name, S, anchor, until=None, **hook):
        r.net, r.name, r.S, r.anchor, r.hook, r.log, r.form = net, name, list(S), anchor, hook, {}, "late" if anchor else "anchor"
        r.p, r.ok = {i: net.ps[i] for i in S}, False
        try:
            r.go(until)
        except StopIteration:
            pass

    def go(r, until):
        A = lambda name, msg: r.all(name, msg, until)
        hand = lambda out, i: {j: out[j][i] for j in r.S if j != i}
        echo = lambda out: lambda i: dict(rnd={j: out[j][0] for j in r.S}, tags={j: out[j][1][i] for j in r.S if j != i})
        no = A("start", lambda i: dict(S=r.S, name=r.name, form=r.form, anchor=r.anchor))
        up = A("upload", lambda i: dict(nonces=no))
        t1 = A("toss1", lambda i: dict(ct=sum(u["ct"] for u in up.values()), cm={j: up[j]["cm"] for j in r.S}, hand={j: up[j]["hand"][i] for j in r.S if j != i}))
        z = A("project", echo(t1))
        t2 = A("toss2", lambda i: dict(z=sum(z.values()) % Q if r.anchor else sum(z.values())))
        e = A("early", echo(t2))
        if not r.anchor:
            r.ok = bool(A("anchored", lambda i: dict(hand=hand(e, i))))
            return
        pf = A("multiply", lambda i: dict(hand=hand(e, i)))
        r.dec = slots(-Q * ((P * (sum(pf.values()) % 2**BT) + 2 ** (BT - 1)) >> BT))
        o1 = A("program1", lambda i: dict(squares=[r.dec[x] for x in (0, 1)], hidden={x: r.dec[x] for x in range(2, NS) if r.S[x % len(r.S)] == i}))
        o2 = A("program2", lambda i: dict(t=sum(o1.values()) % P))
        A("toss3", lambda i: dict(t=sum(o2.values()) % P))
        r.ok = True


def link(n, name, j, h, last=True):
    a, b = n.ps[j], n.ps[h]
    x = a.link_offer(name=name, h=h, nonce=b.link_ask(name=name, j=j))
    y = x and b.link_take(nonce=x[0], diff=x[1], tag=x[2])
    z = y and a.link_open(seed=y[0], tag=y[1])
    return last and z and b.link_done(x=z[0], tag=z[1])


def mesh(n, name, S):
    for j in S:
        for h in S:
            if j != h and (h not in n.ps[j].stores[name]["p"] or j not in n.ps[h].stores[name]["v"]):
                link(n, name, j, h)


def anchor(n, name, S, **hook):
    """An anchor run. It returns the record of its least member, and the judge keeps the noise of this member and the sum of the noise of all members."""
    r = Session(n, name, S, None, **hook)
    if not r.ok:
        return None
    a = list(r.p[min(S)].st["anchors"].values())[-1]
    a["noise"], a["own"], a["tags"] = sum(p.ph for p in r.p.values()), r.p[min(S)].ph, r.log["anchored"]
    return a


def join(n, name, S, who, a, root=None, view=None, point=None, give=None, told=None, factors=None):
    """view maps a party to another set and joiner. It returns what the helpers sent, and the joiner's reply."""
    args = lambda i: dict(zip(("S", "n"), (view or {}).get(i, (S, who))), name=name, root=root or name, anchor=give["id"] if give and i in (told if told is not None else [who]) else a["id"])
    no = {i: n.ps[i].join_start(**args(i)) for i in set(S) | {who} | set(view or ()) if i < N}
    if any(v is None for i, v in no.items() if i not in BAD):
        return None, None
    out = {i: n.ps[i].join_give(nonces=no, **({} if point is None else dict(point=point)), **({} if factors is None else dict(factor=factors[i]))) for i in S}
    if who >= N or who in S or None in out.values():
        return out, None
    b = give or a
    return out, n.ps[who].join_take(nonces=no, total=sum(x[0] for x in out.values()) % Q, tags={i: x[1] for i, x in out.items()}, sid=b["sid"], t=b["t"])


def world(n, S0=(0, 4, 5), **hook):
    """A first store among S0 with its anchor. Parties 4 and 5 then hold their points, by a join if they are not in S0."""
    name = first(n, list(S0))
    a = anchor(n, name, list(S0), **hook)
    for j in BAD:
        if a and j not in S0:
            join(n, name, list(S0), j, a)
    learn(n, name)
    return name, a


def learn(n, name): n.world = {j: dict(f=n.ps[j].stores[name]["f"].copy()) for j in BAD if name in n.ps[j].stores}, None
def solve(n, name, i, lf, value): return all((value - lf * known(n, i)[1] - lf * known(n, i)[0] * n.truth[name]) % Q == 0) and lf * known(n, i)[0] % Q != 0
def seen(n, i, j, kind, lab, count=5 * DEG): return n.ps[j].stream(i, i, j, count, kind, lab)  # a cover toward the corrupt j


def offset(n, name, h=0, xi=None, S=None):
    """Party 4 moves its share so that the weighted sum on S misses the key by xi, and makes a new link toward h on it."""
    st, xi = n.ps[4].stores[name], res(X, Q, "xi") if xi is None else xi
    st["f"] = st["f"].copy()
    st["f"][:X] = (st["f"][:X] + xi * pow(int(weight(S or [h, 4, 5], 4)), -1, Q)) % Q
    link(n, name, 4, h), link(n, name, 4, 5)
    return xi


def shows(n, name, a, h=0, **hook):
    mesh(n, name, [h, 4, 5])
    return leak(Session(n, name, [h, 4, 5], a["id"], until="multiply", **hook), h)


def relinked(n, hide=False):
    name, a = world(n)
    xi = offset(n, name)

    def z(r, out): out[4] = (out[4] + r.p[4].G2.dot(a["mat"].dot(xi))) % Q
    return shows(n, name, a, **(dict(project=z) if hide else {}))


def inverse(A):
    """Gaussian elimination modulo Q."""
    k = len(A)
    R = [[int(x) % Q for x in row] + [int(i == j) for j in range(k)] for i, row in enumerate(A)]
    for c in range(k):
        p = next(r for r in range(c, k) if R[r][c])
        R[c], R[p] = R[p], R[c]
        R[c] = [x * pow(R[c][c], -1, Q) % Q for x in R[c]]
        R = [row if r == c else [(x - row[c] * y) % Q for x, y in zip(row, R[c])] for r, row in enumerate(R)]
    return np.array([row[k:] for row in R], object)


def few(n):
    """With as many samples as the rank, a short image has a preimage."""
    name, a = world(n)
    offset(n, name, xi=inverse(a["mat"][:X]).dot(O([1] * X)) % Q)
    return shows(n, name, a)


def forged(n, name, a, xi):
    r = record(name, a["sid"], (a["t"] + a["mat"].dot(xi)) % Q, a["A"])
    for j in BAD:
        n.ps[j].stores[name]["anchors"][r["id"]] = r
    return r


def false_anchor(n, by):
    name, a = world(n)
    join(n, name, [0, 4, 5], 1, a)
    b = forged(n, name, a, offset(n, name))
    if n.ps[0].take_anchor(name=name, sid=b["sid"], t=b["t"], tags=[(j, n.ps[j].vouch_for(name=name, anchor=b["id"], h=0)) for j in by]) is None:
        return False
    return shows(n, name, b)


def untied(n):
    name = first(n, [0, 4, 5])
    learn(n, name)
    offset(n, name)
    a = anchor(n, name, [0, 4, 5])
    return a is not None and shows(n, name, a)


def swapped(n):
    """Party 4 makes a later link on a moved share once the anchor run has started."""
    name = first(n, [0, 4, 5])
    learn(n, name)
    a = anchor(n, name, [0, 4, 5], start=lambda r, out: offset(n, name))
    return a is not None and shows(n, name, a)


def early_fault(n):
    """One word of the share of party 0 changes before the anchor run."""
    name = first(n, [0, 4, 5])
    learn(n, name)
    n.fault, st = O(np.arange(5 * DEG) == 0), n.ps[0].stores[name]
    st["f"] = (st["f"] + n.fault) % Q
    a = anchor(n, name, [0, 4, 5])
    return a is not None and shows(n, name, a)


def bent_anchor(n, short):
    """Party 4 adds A' xi to its samples of the anchor run, with its true or with a short projection."""
    xi = res(X, Q, "xi")

    def up(r, out):
        p = r.p[4]
        p.off = cen(inner(p.a, xi), Q)
        p.ph, p.ct = p.ph + p.off, (p.ct + p.off) % Q
        out[4]["ct"] = p.ct
    name, a = world(n, upload=up, **(dict(project=short_z) if short else {}))
    if a is None:
        return False
    offset(n, name, xi=xi)
    return shows(n, name, a)


def kernel(n):
    A = [[u, 0 * v] for u, v in avec(b"any", 0, NA)]
    name, a = world(n, **{"to upload": lambda r, i, m: dict(m, A=A)})
    if a is None:
        return False
    offset(n, name, xi=np.append(O([0] * DEG), res(DEG, Q, "xi")))
    return shows(n, name, a)


def anchor_samples(n):
    name = first(n, [0, 1, 4])
    r = Session(n, name, [0, 1, 4], None, until="upload")
    sid, e = r.p[0].sid, [r.p[i].ph for i in (0, 1)]
    a = anchor(n, name, [0, 1, 4])
    join(n, name, [0, 1, 4], 5, a), learn(n, name)
    (al, ka), (be, kb), lam = known(n, 0), known(n, 1), [weight([0, 1, 4], i) for i in (0, 1)]
    A, (u, v) = avec(name, sid, NA), (r.log["upload"][i]["ct"] for i in (0, 1))
    pad = lambda i: res(NA * DEG, Q, "zs", n.ps[4].key_of(i), ("anchor", sid)) * n.ps[4].uses("pad on anchor samples")
    x, y = lam[0] * al % Q, lam[1] * be % Q
    left = y * (u - pad(0) - lam[0] * inner(A, ka[:X])) - x * (v - pad(1) - lam[1] * inner(A, kb[:X]))
    return all((left - y * e[0] + x * e[1]) % Q == 0)


def noise_fits(r, i, a, gamma, rest, sent):
    """The share of i times its weight is gamma sk plus rest. Does its projection fit the anchor's noise, and no decoy?"""
    p = r.p[i]
    short = lambda e: max(abs(cen(sent + p.G2.dot(a["mat"].dot(rest[:X]) + gamma * (a["t"] - e)), Q))) < 2**28
    return short(a["noise"]) and not short(a["noise"] + O(np.arange(NA * DEG) % 2))


def project(n, name, S, a, i):
    """A session up to Project. It returns the run and the message of i less its pads with corrupt members."""
    mesh(n, name, S)
    r = Session(n, name, S, a["id"], until="project")
    if r.sent("project", i) is None:
        return r, None
    pad = sum((1 if j > i else -1) * res(M, Q, "zs", n.ps[j].key_of(i), ("project", r.p[i].dg)) for j in S if j in BAD) * n.ps[4].uses("pad on z")
    return r, r.sent("project", i) - pad


def bare_z(n):
    name, a = world(n, (0, 1, 4))
    r, z = project(n, name, [0, 1, 4], a, 0)
    al, ka = known(n, 0)
    return noise_fits(r, 0, a, r.p[0].lam * al % Q, r.p[0].lam * ka % Q, z)


def masked(n, r, a):
    """y + G ph of party 0 plus G' times the anchor's noise, from its message among 0, 4, 5."""
    z = r.sent("project") - sum(res(M, Q, "zs", n.ps[j].key_of(0), ("project", r.p[0].dg)) for j in BAD)
    return cen(z - r.p[4].G2.dot(a["mat"].dot(r.p[4].f[:X] + r.p[5].f[:X]) - a["t"]), Q)


def wide_noise(n, runs=96):
    """Each of eight decoys turns the signs of the noise of party 0 on four places, so it is as likely as the true noise. Squared distances add up over the runs, and all eight decoys must lie further off."""
    name, a = world(n)
    decoys, gain = [a["noise"] - 2 * a["own"] * O(np.arange(NA * DEG) // 4 == b) for b in range(8)], [0] * 8
    for _ in range(runs):
        r = Session(n, name, [0, 4, 5], a["id"], until="project")
        u, G2 = masked(n, r, a), r.p[4].G2
        gain = [g + sum((u - G2.dot(d)) ** 2) - sum((u - G2.dot(a["noise"])) ** 2) for g, d in zip(gain, decoys)]
    return all(g > 0 for g in gain)


def edge(n, tries=14):
    """The coordinator puts z at the edge of K3, between the places that the true noise and a decoy would give."""
    name, a = world(n)
    true = a["noise"]
    decoy = true + O(n.rng.integers(-3, 4, NA * DEG))
    for _ in range(tries):
        pair, got = [true, decoy][::int(n.rng.choice([1, -1]))], {}

        def to(r, i, m):
            if i:
                return m
            p = r.p[4]
            u = masked(n, r, a)
            v = [p.G2.dot(e) for e in pair]
            c = max(range(M), key=lambda k: abs(v[0][k] - v[1][k]))
            w = O([0] * M)
            w[c] = int(((len(r.S) - 7 / 8) * B1) ** 0.5) - (v[0][c] + v[1][c]) // 2
            got["low"] = int(v[1][c] < v[0][c])
            return dict(z=(u + w - p.G2.dot(a["t"])) % Q)
        r = Session(n, name, [0, 4, 5], a["id"], until="toss2", **{"to toss2": to})
        if pair[got["low"] if r.sent("toss2") is not None else 1 - got["low"]] is not true:
            return False
    return True


def two_anchors(n, until="multiply", each=False):
    """Party 1 is told another anchor. The play reads marks, or the sum of the three projections, which holds 11/5 of one noise less 6/5 of the other.
    With each, a party gets a sum of projections that passes K3 on the anchor that it was told."""
    S = [0, 1, 2]
    name, a = world(n, S)
    b = anchor(n, name, S)
    fit = {"to toss2": lambda r, i, m: past(b if i == 1 else a)["to toss2"](r, i, m)} if each else {}
    r = Session(n, name, S, a["id"], until=until, **{"to start": lambda r, i, m: dict(m, anchor=b["id"]) if i == 1 else m}, **fit)
    if until == "multiply" or any(r.sent(until, i) is None for i in S):
        return marks(n)

    def short(noise):
        v = sum(x["mat"].dot(weight(S, i) * known(n, i)[1][:X] % Q) + weight(S, i) * known(n, i)[0] % Q * (x["t"] - e) for i, x, e in ((0, a, noise), (1, b, b["noise"]), (2, a, noise)))
        return max(abs(cen(sum(r.sent(until, i) for i in S) + r.p[0].G2.dot(v % Q), Q))) < 2**28
    return short(a["noise"]) and not short(a["noise"] + O(np.arange(NA * DEG) % 2))


def marks(n): return any(st["marks"] & {0, 1, 2, 3} for p in n.ps[:4] for st in p.stores.values())
def past(a): return {"to toss2": lambda r, i, m: dict(z=-r.p[i].G2.dot(a["t"]) % Q)}  # a sum of projections that passes K3, whatever was sent


def late_link(n):
    """Party 4 shifts its samples. After toss 2 it makes a new link on the same seeds, on a share that meets the one tossed sum."""
    name, a = world(n)
    n.ps[4].seeds = [[n.rng.bytes(16) for _ in range(2**B)] for _ in COL]
    link(n, name, 4, 0)

    def early(r, out):
        p = r.p[4]
        old = p.st["f"].copy()
        p.st["f"][0] = (old[0] - p.chi.dot(p.G.dot(p.off)) * pow(int(p.lam * p.w[0][0]), -1, Q)) % Q
        link(n, name, 4, 0)
        x = p.open(0, p.lam * p.w[0] % Q, p.w[1], p.cover[0][0], p.dg)
        out[4][0] = x, p.tag(0, 4, 0, p.dg, x)
    return shows(n, name, a, upload=shift(), project=short_z, early=early)


def half_link(n):
    name, a = world(n, (0, 1, 2))
    link(n, name, 0, 1, last=False)
    Session(n, name, [0, 1, 2], a["id"], until="multiply")
    return marks(n)


THREE = [2 * K - 2, 2 * K - 1, 2 * K]  # the columns that a false sum moves
def with_digits(n, name, a, cols): return shows(n, name, a, upload=shift(), project=short_z, early=false_sum("early", early_err, "guess", cols))


def passed_again(n):
    """Party 4 guesses one digit of its link in each session. After each mark the last message of the link comes again."""
    name, a = world(n)
    p, cols = n.ps[4], {}
    x = p.link_offer(name=name, h=0, nonce=n.ps[0].link_ask(name=name, j=4))
    y = n.ps[0].link_take(nonce=x[0], diff=x[1], tag=x[2])
    last = dict(zip(("x", "tag"), p.link_open(seed=y[0], tag=y[1])))
    n.ps[0].link_done(**last)
    for c, g in itertools.product(THREE, range(2**B)):
        def up(r, out):
            d = out[4]["hand"][0][0]
            d[0][0][c] = (d[0][0][c] + 1) % Q
            out[4]["hand"][0] = d, p.tag(0, 4, 0, p.sid, p.names(4, 0), d)

        def early(r, out):
            W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
            tags = (W * np.concatenate([p.st["p"][0][1], p.rows[0][1]])).sum(0) + p.cover[0][0][1]
            tags[c] -= g * W[10][c]
            out[4][0] = retag(p, 0, (out[4][0][0][0], H("tags", (p.dg,), tags % Q)))
        if c in cols:
            continue
        if Session(n, name, [0, 4, 5], a["id"], until="multiply", upload=up, early=early).sent("multiply") is not None:
            cols[c] = g
        elif not n.ps[0].link_done(**last):
            return False
    return with_digits(n, name, a, cols)


def tried_again(n):
    """Party 4 bends three columns of the mask row of its link, and tries the opening for each value of their digits."""
    name, a = world(n)
    p = n.ps[4]
    nonce, diff, _ = p.link_offer(name=name, h=0, nonce=n.ps[0].link_ask(name=name, j=4))
    diff[4][THREE], lid = (diff[4][THREE] + 1) % Q, p.lo["lid"]
    seed, tag = n.ps[0].link_take(nonce=nonce, diff=diff, tag=p.tag(0, 4, 0, "link", lid, diff))
    values, tags = p.link_open(seed=seed, tag=tag)[0][0], betas(lid, seed).dot(p.lo["tag"])
    for g in itertools.product(range(2**B), repeat=3):
        cols = dict(zip(THREE, g))
        x = values, H("tags", lid, seed, values, (tags - O(cols.get(c, 0) for c in range(COLS))) % Q)
        if n.ps[0].link_done(x=x, tag=p.tag(0, 4, 0, "open", lid, x)):
            return with_digits(n, name, a, cols)
    return False


def opened_again(n):
    """The corrupt verifier 4 sends five seeds for one link of party 0. The five openings are five sums on four rows of its share and one mask row."""
    name, a = world(n)
    p = n.ps[4]
    x = n.ps[0].link_offer(name=name, h=4, nonce=p.link_ask(name=name, j=0))
    p.link_take(nonce=x[0], diff=x[1], tag=x[2])
    lid, seeds = p.lk["lid"], [b"seed %d" % r for r in range(5)]
    got = [n.ps[0].link_open(seed=b, tag=p.tag(0, 4, 0, "seed", lid, b)) for b in seeds]
    if any(x is None for x in got):
        return False
    rows = inverse([betas(lid, b) for b in seeds]).dot(np.array([x[0][0] for x in got], object)) % Q
    back = np.array([lag(COL[:K], m) for m in MSG], object)
    f = np.concatenate([back.dot(row) % Q for row in rows[:4]])
    return all((lag([1, 5, 6], 0).dot(np.array([f, n.world[0][4]["f"][:X], n.world[0][5]["f"][:X]], object)) - n.truth[name][:X]) % Q == 0)


def third(n, name, x, value): return all((lag([x, 5, 6], 0).dot(np.array([value, n.world[0][4]["f"], n.world[0][5]["f"]], object)) - n.truth[name]) % Q == 0)
def again(n, name, j): n.ps[j].stores.pop(name)
def lab(n, i, kind): return n.ps[i].last if n.ps[4].uses(kind + " on sid") else 0


def join_at(n, point):
    name, a = world(n, (0, 1, 2))
    again(n, name, 4)
    out, _ = join(n, name, [0, 1, 2], 4, a, point=point)
    f = n.ps[4].stores[name]["f"]
    return all(f == n.truth[name]) if point == 0 else third(n, name, point, f)


def join_weighed(n):
    """The coordinator names the weight 1 for holder 0 and 0 for the others, so the corrupt joiner 4 takes the share of 0."""
    name, a = world(n, (0, 1, 2))
    again(n, name, 4)
    join(n, name, [0, 1, 2], 4, a, factors={0: 1, 1: 0, 2: 0})
    return third(n, name, 1, n.ps[4].stores[name]["f"])


def join_small(n):
    name, a = world(n, (0, 1, 2))
    again(n, name, 4)
    out, ok = join(n, name, [0, 1], 4, a)
    if not ok:
        return False
    w, (al, ka), (be, kb) = lag([1, 2], 5), known(n, 0), known(n, 1)
    g = (w[0] * al + w[1] * be) % Q
    return g != 0 and all((n.ps[4].stores[name]["f"] - w[0] * ka - w[1] * kb - g * n.truth[name]) % Q == 0)


def join_filled(n):
    """The stranger 6 fills the set, so the corrupt joiner 5 knows all pads of the one honest holder."""
    name, a = world(n)
    again(n, name, 5)
    no = {i: n.ps[i].join_start(S=[0, 4, 6], n=5, name=name, root=name, anchor=a["id"]) for i in (0, 4, 5)}
    if no[0] is None:
        return False
    out = n.ps[0].join_give(nonces={**no, 6: n.rng.bytes(32)})[0]
    pads = sum(res(5 * DEG, Q, "zs", k, ("join", lab(n, 0, "pad"))) for k in (n.ps[4].key_of(0), b"no key"))
    return third(n, name, 1, (out - pads - seen(n, 0, 5, "join", lab(n, 0, "cover"))) * pow(int(lag([1, 5, 7], 6)[0]), -1, Q) % Q)


def join_known(n, S):
    """No member of S is honest. Party 3 stores a share and an anchor that the cheaters chose, passes the early test on them, and its samples show its phase."""
    name, a = world(n)
    w = res(5 * DEG, Q, "chosen")
    b = record(name, a["sid"], a["mat"].dot(w[:X]) % Q, a["A"])
    for j in BAD:
        n.ps[j].stores[name]["f"], n.ps[j].stores[name]["anchors"][b["id"]] = w, b
    no = {i: n.ps[i].join_start(S=S, n=3, name=name, root=name, anchor=b["id"]) if i < N else n.rng.bytes(32) for i in S + [3]}
    if no[3] is None:
        return False
    n.ps[4].join_give(nonces=no)
    sid, key = n.ps[4].last, lambda j: n.ps[j].key_of(3) if j < N else b"no key"
    total = (w + sum(res(5 * DEG, Q, "cover", key(j), j, 3, ("join", sid)) for j in S)) % Q
    n.ps[3].join_take(nonces=no, total=total, tags={j: H("tag", key(j), b"signing key", j, 3, ("join", sid)) for j in S}, sid=b["sid"], t=b["t"])
    mesh(n, name, [3, 4, 5])
    r = Session(n, name, [3, 4, 5], b["id"], until="multiply")
    if r.sent("multiply", 3) is None:
        return False
    p = r.p[4]
    pad = sum(res(NS, Q, "zs", key(j), ("upload", p.sid)) for j in BAD)
    return all(((r.sent("upload", 3)["ct"] << CUT) + 2 ** (CUT - 1) - pad - inner(p.a, weight(r.S, 3) * w[:X] % Q) - r.p[3].ph) % Q == 0)


def join_inside(n):
    name, a = world(n)
    out, _ = join(n, name, [0, 4, 5], 0, a)
    if out is None:
        return False
    return third(n, name, 1, (out[0][0] - sum(res(5 * DEG, Q, "zs", n.ps[j].key_of(0), ("join", lab(n, 0, "pad"))) for j in BAD)) % Q)


def join_stranger(n):
    name, a = world(n, (0, 1, 2))
    out, _ = join(n, name, [0, 1, 2], 6, a)
    if out is None:
        return False
    return third(n, name, 7, sum(out[i][0] - res(5 * DEG, Q, "cover", b"no key", i, 6, ("join", lab(n, i, "cover"))) for i in out) % Q)


def join_single(n):
    name, a = world(n, (0, 1, 5))
    again(n, name, 4)
    out, _ = join(n, name, [0, 1, 5], 4, a)
    pad = res(5 * DEG, Q, "zs", n.ps[5].key_of(0), ("join", lab(n, 0, "pad"))) * n.ps[4].uses("join pad")
    return solve(n, name, 0, lag([1, 2, 6], 5)[0], out[0][0] - pad - seen(n, 0, 4, "join", lab(n, 0, "cover")))


def join_sum(n):
    name, a = world(n, (0, 1, 2))
    out, _ = join(n, name, [0, 1, 2], 3, a)
    return third(n, name, 4, sum(x[0] for x in out.values()) % Q)


def join_crossed(n):
    """Party 0 helps 4 among 0, 1, 5, and party 1 helps 5 among 0, 1, 4. Their pad cancels if it names neither."""
    name, a = world(n, (0, 1, 2))
    out, _ = join(n, name, [0, 1], 4, a, view={0: ([0, 1, 5], 4), 1: ([0, 1, 4], 5)})
    got = sum(out[i][0] - seen(n, i, j, "join", lab(n, i, "cover")) - res(5 * DEG, Q, "zs", n.ps[k].key_of(i), ("join", lab(n, i, "pad"))) for i, j, k in ((0, 4, 5), (1, 5, 4)))
    w, (al, ka), (be, kb) = (lag([1, 2, 6], 5)[0], lag([1, 2, 5], 6)[1]), known(n, 0), known(n, 1)
    g = (w[0] * al + w[1] * be) % Q
    return g != 0 and all((got - w[0] * ka - w[1] * kb - g * n.truth[name]) % Q == 0)


def join_two_stores(n):
    """Party 3 joins two stores. If covers name no run, the two sums differ by the difference of its points, and so of the keys."""
    got = []
    for _ in range(2):
        name, a = world(n, (0, 1, 2))
        total = sum(x[0] for x in join(n, name, [0, 1, 2], 3, a)[0].values())
        got.append(lag([4, 5, 6], 0).dot(np.array([total, n.world[0][4]["f"], n.world[0][5]["f"]], object)) - n.truth[name])
    return all((got[0] - got[1]) % Q == 0)


def join_false_anchor(n, told):
    name, a = world(n, (0, 1, 2))
    xi = res(X, Q, "xi")
    b = forged(n, name, a, xi)
    if not join(n, name, [0, 1, 2], 3, a, give=b, told=told)[1]:
        return False
    mesh(n, name, [3, 4, 5]), offset(n, name, 3, xi)
    return shows(n, name, b, 3)


def join_offset(n):
    """Only the honest joiner 0 names the false anchor, so covers on two names leave an offset in its share. It takes the true anchor on tags, and a further join toward 4 shows the offset."""
    name, a = world(n, (1, 2, 3))
    xi = res(X, Q, "xi")
    b = forged(n, name, a, xi)
    if not join(n, name, [1, 2, 3], 0, a, give=b)[1]:
        return False
    if n.ps[0].take_anchor(name=name, sid=a["sid"], t=a["t"], tags=[(j, n.ps[j].vouch_for(name=name, anchor=a["id"], h=0)) for j in (1, 4, 5)]) is None:
        return False
    old = n.ps[4].stores.pop(name)
    if not join(n, name, [0, 1, 5], 4, a)[1]:
        return False
    n.fault = (n.ps[4].stores[name]["f"] - old["f"]) * pow(int(lag([1, 2, 6], 5)[0]), -1, Q) % Q
    n.ps[4].stores[name] = old
    mesh(n, name, [0, 4, 5]), offset(n, name, 0, (xi - weight([0, 4, 5], 0) * n.fault[:X]) % Q)
    return shows(n, name, b)


def join_vouched(n):
    """The honest joiner 1 and the cheaters name a false anchor, and the honest holder 0 names the true one. The joiner then vouches for the false anchor, and party 0 takes it."""
    name, a = world(n)
    b = forged(n, name, a, offset(n, name))
    if not join(n, name, [0, 4, 5], 1, a, give=b, told=[1, 4, 5])[1]:
        return False
    if n.ps[0].take_anchor(name=name, sid=b["sid"], t=b["t"], tags=[(j, n.ps[j].vouch_for(name=name, anchor=b["id"], h=0)) for j in (1, 4, 5)]) is None:
        return False
    return shows(n, name, b)


def join_mixed(n):
    """Parties 0 and 1 weigh their shares for two sets, and the honest 2 stores the sum. Among 2, 4, 5 its weighted share holds 4/3 of the key."""
    name, a = world(n, (0, 1, 3))
    no = {i: n.ps[i].join_start(S=S, n=2, name=name, root=name, anchor=a["id"]) for i, S in ((0, [0, 1, 4]), (1, [0, 1, 5]), (2, [0, 1, 4]), (4, [0, 1, 4]))}
    out = {i: n.ps[i].join_give(nonces=no) for i in (0, 1, 4)}
    pads = sum(res(5 * DEG, Q, "zs", n.ps[k].key_of(i), ("join", lab(n, i, "pad"))) for i, k in ((0, 4), (1, 5)))
    total = (out[0][0] + out[1][0] - pads + n.ps[4].stream(2, 4, 2, 5 * DEG, "join", lab(n, 4, "cover"))) % Q
    if not n.ps[2].join_take(nonces=no, total=total, tags={i: x[1] for i, x in out.items()}, sid=a["sid"], t=a["t"]):
        return False
    w, (al, ka), (be, kb) = (lag([1, 2, 5], 3)[0], lag([1, 2, 6], 3)[1]), known(n, 0), known(n, 1)
    r, z = project(n, name, [2, 4, 5], a, 2)
    return noise_fits(r, 2, a, r.p[2].lam * (w[0] * al + w[1] * be) % Q, r.p[2].lam * (w[0] * ka + w[1] * kb) % Q, z)


def overwrite(n):
    """A second join gives party 3 a false share beside its old links."""
    name, a = world(n, (0, 1, 2))
    join(n, name, [0, 1, 2], 3, a), mesh(n, name, [0, 1, 3])
    no = {i: n.ps[i].join_start(S=[0, 1, 2], n=3, name=name, root=name, anchor=a["id"]) for i in range(4)}
    if no[3] is not None:
        out = {i: n.ps[i].join_give(nonces=no) for i in range(3)}
        n.ps[3].join_take(nonces=no, total=(sum(x[0] for x in out.values()) + 1) % Q, tags={i: x[1] for i, x in out.items()}, sid=a["sid"], t=a["t"])
    mesh(n, name, [0, 1, 3]) if not n.ps[3].stores[name]["p"] else None
    Session(n, name, [0, 1, 3], a["id"], until="multiply", **past(a))
    return marks(n)


def replay(n):
    """One list of nonces in two joins. The messages of the honest 0 under one pad and cover are compared."""
    name, a = world(n)
    got, no = [], None
    for _ in range(2):
        new = {i: n.ps[i].join_start(S=[0, 4, 5], n=3, name=name, root=name, anchor=a["id"]) for i in (0, 4, 5)}
        got.append(n.ps[0].join_give(nonces=(no := no or new)))
    return got[1] is not None and any(got[0][0] != got[1][0])


def fault(n, fit=False):
    """One word of the share of party 0 changes on its disk, by a value that the cheaters guess. They may move their own share to meet the anchor."""
    name, a = world(n)
    n.fault, st = O(np.arange(5 * DEG) == 0), n.ps[0].stores[name]
    st["f"] = (st["f"] + n.fault) % Q
    if fit:
        offset(n, name, xi=-weight([0, 4, 5], 0) * n.fault[:X] % Q)
    return shows(n, name, a)


def fault_marks(n):
    """The same change beside honest partners, whose rows are on the old word."""
    name, a = world(n, (0, 1, 2))
    st = n.ps[0].stores[name]
    st["f"] = (st["f"] + O(np.arange(5 * DEG) == 0)) % Q
    Session(n, name, [0, 1, 2], a["id"], until="multiply", **past(a))
    return marks(n)


def flipped(n):
    """A session starts on a later link. A start of an anchor run is refused, and the open run goes on as an anchor run."""
    name, a = world(n)
    offset(n, name)
    b = anchor(n, name, [0, 4, 5], **{"to start": lambda r, i, m: dict(m, form="late", anchor=a["id"]) if i == 0 else m, "start": lambda r, out: n.ps[0].start(S=r.S, name=name, form="anchor")})
    return b is not None and shows(n, name, b)


def fault_again(n, S):
    """The word changes after the first anchor run, and a second one follows. Its holder stores a false anchor, whoever its partners are."""
    name, a = world(n, S)
    n.fault, st = O(np.arange(5 * DEG) == 0), n.ps[0].stores[name]
    st["f"] = (st["f"] + n.fault) % Q
    Session(n, name, S, None)
    b = list(st["anchors"].values())[-1]
    if b["id"] == a["id"]:
        return False
    for j in BAD:
        n.ps[j].stores[name]["anchors"][b["id"]] = b
    mesh(n, name, [0, 4, 5]), offset(n, name, xi=(weight(S, 0) - weight([0, 4, 5], 0)) * n.fault[:X] % Q)
    return shows(n, name, b)


def zeroed(n, how):
    """The word becomes zero. One projection, or one join, shows a coefficient of the key."""
    name, a = world(n, (0, 4, 5) if how == "project" else (0, 1, 2))
    st, (f4, f5), true = n.ps[0].stores[name], (n.world[0][j]["f"] for j in BAD), cen(n.truth[name][0], Q)
    st["f"] = st["f"] * O(np.arange(5 * DEG) > 0)
    if how == "join":
        again(n, name, 4)
        if not join(n, name, [0, 1, 2], 4, a)[1]:
            return False
        f0 = (f4[0] - n.ps[4].stores[name]["f"][0]) * pow(int(lag([1, 2, 3], 5)[0]), -1, Q)
        return (lag([1, 5, 6], 0).dot(O([f0, f4[0], f5[0]])) - true) % Q == 0
    r, z = project(n, name, [0, 4, 5], a, 0)
    if z is None:
        return False
    rest = weight(r.S, 0) * known(n, 0)[1][:X] * O(np.arange(X) > 0)
    return [c for c in (-1, 0, 1) if max(abs(cen(z + r.p[4].G2.dot(a["t"] + a["mat"].dot((rest - c * O(np.arange(X) == 0)) % Q)), Q))) < 2**28] == [true]


def flag(n):
    """The flag tied comes onto a later link on the disk of party 0."""
    name = first(n, [0, 4, 5])
    learn(n, name), offset(n, name)
    n.ps[0].stores[name]["tied"].add(n.ps[0].stores[name]["lv"][4])
    a = anchor(n, name, [0, 4, 5])
    return a is not None and shows(n, name, a)


def other_store(n):
    """An anchor of a second store is offered for the first one, with the tags that vouched for it."""
    name, a = world(n, (0, 1, 2))
    two = first(n, [1, 2, 3])
    b = anchor(n, two, [1, 2, 3])
    return bool(n.ps[0].take_anchor(name=name, sid=b["sid"], t=b["t"], tags=[(j, b["tags"][j][0]) for j in (1, 2, 3)]))


# Limits. These moves work under all rules.
def ended(n): return {rule for who, _, rule in n.refused if who not in BAD}


def false_point(n, mend):
    """The coordinator adds 1 to one place of the key in the sum that party 3 takes. With mend it sends a sum of projections that passes K3."""
    name, a = world(n, (0, 1, 2))
    no = {i: n.ps[i].join_start(S=[0, 1, 2], n=3, name=name, root=name, anchor=a["id"]) for i in range(4)}
    out = {i: n.ps[i].join_give(nonces=no) for i in range(3)}
    took = n.ps[3].join_take(nonces=no, total=(sum(x[0] for x in out.values()) + O(np.arange(5 * DEG) == 0)) % Q, tags={i: x[1] for i, x in out.items()}, sid=a["sid"], t=a["t"])
    mesh(n, name, [0, 1, 3])
    Session(n, name, [0, 1, 3], a["id"], **(past(a) if mend else {}))
    return took and ended(n) == {"K4" if mend else "K3"} and not marks(n) and not any(p.stores[name]["marks"] for p in n.ps[:4])


def long_noise(n, runs=20):
    """Party 4 puts long noise into an anchor run among 0, 4, 5, at 3/4 of the bound of K3, and both cheaters send no masks.
    It counts the sessions that reach Multiply, among 0, 1, 2 and among 0, 4, 5 with no masks of the cheaters."""
    def up(r, out):
        for j in BAD:
            p = r.p[j]
            if j == 4 and not r.anchor:
                e = O(n.rng.choice([-1, 1], NA * DEG)) * int((1.5 * B1 / (M * S_G**2 * NA * DEG)) ** 0.5)
                p.ph, p.ct = p.ph + e, (p.ct + e) % Q
                out[j]["ct"] = p.ct
            p.y = O([0] * M)
            out[j]["hand"] = {h: p.commit(h, np.concatenate([p.y, p.Y + p.toward(h, 6, "zeta"), p.toward(h, 6, "zeta'")]) % Q if r.anchor else p.y) for h in p.o}
    name, a = first(n, [0, 4, 5]), None
    while a is None:
        a = anchor(n, name, [0, 4, 5], upload=up)
    join(n, name, [0, 4, 5], 1, a), join(n, name, [0, 4, 5], 2, a), mesh(n, name, [0, 1, 2])
    count = lambda S, x, **hook: sum(Session(n, name, S, x["id"], until="multiply", **hook).sent("multiply") is not None for _ in range(runs))
    b = anchor(n, name, [0, 4, 5])
    for i in (1, 2):
        n.ps[i].take_anchor(name=name, sid=b["sid"], t=b["t"], tags=[(j, b["tags"][j][i]) for j in (0, 4, 5)])
    return count([0, 1, 2], a), count([0, 4, 5], a, upload=up), count([0, 1, 2], b), marks(n)


def barred(n, how):
    """The first store has T holders. After one mark, refill or later link among them, an anchor run on their set is refused."""
    S = [0, 1, 4]
    name, a = world(n, S)
    if how == "mark":
        Session(n, name, S, a["id"], early=lambda r, out: out[4].update({0: retag(r.p[4], 0, (out[4][0][0][0], b"no hash"))}))
    if how == "refill":
        again(n, name, 1), join(n, name, [0, 4, 5], 1, a), mesh(n, name, S)
    if how == "link":
        link(n, name, 4, 0)
    n.refused.clear()
    return anchor(n, name, S) is None and ended(n) == {"unmarked" if how == "mark" else "tied links"}


def lost(n):
    """One of T holders loses its store before the first join, and the other two cannot fill it."""
    name = first(n, [0, 1, 2])
    a = anchor(n, name, [0, 1, 2])
    again(n, name, 1)
    return join(n, name, [0, 2], 1, a) == (None, None) and ended(n) == {"join size"}


def cut_link(n):
    """A session passes. Then the last message of a new link is dropped, and the next session of this pair is refused with no mark."""
    name, a = world(n, (0, 1, 2))
    before = signs(n, name, [0, 1, 2], a)
    n.refused.clear()
    link(n, name, 0, 1, last=False)
    Session(n, name, [0, 1, 2], a["id"])
    return before and ended(n) == {"tag on differences"} and not marks(n)


def single(play):
    def run(n):
        n.single = True
        return play(n)
    return run


def first_link(n, how):
    """Party 4 joins and makes its first link toward 0 on a moved share. A session follows on the anchor, or on a new one from a run among 0, 4, 5."""
    name, a = world(n, (0, 1, 5))
    offset(n, name), mesh(n, name, [0, 4, 5])
    flip = {"to start": lambda r, i, m: dict(m, form="late", anchor=a["id"]) if i == 0 else m, "start": lambda r, out: n.ps[0].start(S=r.S, name=name, form="anchor")}
    b = a if how == "session" else anchor(n, name, [0, 4, 5], **(flip if how == "flip" else {}))
    return b is not None and shows(n, name, b)


def cut_single(n):
    """Party 3 joins. The last message of its first link toward 0 is dropped, so 0 holds no end, and both refuse a second link."""
    name, a = world(n, (0, 1, 2))
    join(n, name, [0, 1, 2], 3, a)
    link(n, name, 3, 0, last=False)
    mesh(n, name, [0, 1, 3])
    both = {(who, rule) for who, _, rule in n.refused} == {(0, "count of links"), (3, "count of links")}
    return both and Session(n, name, [0, 1, 3], a["id"]).sent("start", 0) is None and signs(n, name, [1, 2, 3], a)


def signs(n, name, S, a):
    mesh(n, name, S)
    for _ in range(6):  # C7 refuses a zero square
        r = Session(n, name, S, a["id"])
        if r.ok:
            return r.true() and r.check(0, claims(r)) and r.check(1, claims(r)[:1]) and not marks(n)
    return False


def honest(n, what):
    name, a = world(n, (0, 1, 2))
    if what == "anchor":
        return signs(n, name, [0, 1, 2], a)
    if what == "join":
        return join(n, name, [0, 1, 4], 3, a)[1] and signs(n, name, [1, 3, 5], a) and signs(n, name, range(6), a)
    if what == "refill":
        again(n, name, 1)
        return join(n, name, [0, 2, 5], 1, a)[1] and signs(n, name, [0, 1, 2, 4], a)
    if what == "tags":
        n.ps[1].stores[name]["anchors"].clear()
        tags = [(j, n.ps[j].vouch_for(name=name, anchor=a["id"], h=1)) for j in (0, 2, 4)]
        return n.ps[1].take_anchor(name=name, sid=a["sid"], t=a["t"], tags=tags) and signs(n, name, [0, 1, 2], a)
    if what == "relink":
        return link(n, name, 0, 1) and link(n, name, 1, 0) and signs(n, name, [0, 1, 2], a)
    two = first(n, [1, 3, 5])
    b = anchor(n, two, [1, 3, 5])
    return signs(n, two, [1, 3, 5], b) and signs(n, name, [0, 1, 2], a)


TABLE = [
    ("anchor in the test", "an offset in a share on a new link shows the phase", [relinked]),
    ("K3", "the same, with its true projection", [relinked]),
    ("K4", "the same, with a short projection", [lambda n: relinked(n, True)]),
    ("four samples", "two samples have a short image, whose offset shows the phase", [few]),
    ("K3 on shown values", "verdicts at the edge tell the anchor's noise from a decoy", [edge]),
    ("pad on z", "one projection of two shows the anchor's noise modulo 3", [bare_z]),
    ("narrow noise", "the projections of 96 runs tell a wide noise of the anchor from eight decoys", [wide_noise]),
    ("anchor in the task", "projections on two anchors show a relation on their noise", [lambda n: two_anchors(n, "project")]),
    ("anchor in the task, K3", "two anchors in one session mark honest provers", [two_anchors]),
    ("pinned links", "a link that follows toss 2 passes a long shift", [late_link]),
    ("pinned links", "a link that follows the start of an anchor run gives a false anchor", [swapped]),
    ("names of links", "a link that one end lacks marks an honest prover", [half_link]),
    ("one pass of a link", "the last message of a link comes again and takes marks off, so three digits show and a long shift passes", [passed_again]),
    ("a failure ends a link", "tries of one opening read three digits, and a long shift passes", [tried_again]),
    ("one opening", "five openings of one link give the key", [opened_again]),
    ("tied links", "an anchor on a later link holds an offset", [untied]),
    ("anchor vectors", "vectors from a message have a kernel", [kernel]),
    ("pad on anchor samples", "two samples with no pad give a relation on two noises", [anchor_samples]),
    ("anchor K3", "a false anchor passes with its true projection", [lambda n: bent_anchor(n, False)]),
    ("anchor K4", "a false anchor passes with a short projection", [lambda n: bent_anchor(n, True)]),
    ("T tags", "two tags vouch for a false anchor", [lambda n: false_anchor(n, (4, 5))]),
    ("distinct tags", "a repeated tag vouches for a false anchor", [lambda n: false_anchor(n, (4, 4, 5))]),
    ("vouch for a held anchor", "an honest party vouches for a false anchor", [lambda n: false_anchor(n, (1, 4, 5))]),
    ("join point", "a point from a message gives the key", [lambda n: join_at(n, 0), lambda n: join_at(n, 1)]),
    ("join weights", "weights from a message give the key", [join_weighed]),
    ("join size", "a set under T gives the key, or a chosen share to an honest joiner", [join_small, lambda n: join_known(n, [4, 5])]),
    ("join members", "a set that a stranger fills does the same", [join_filled, lambda n: join_known(n, [4, 5, 6])]),
    ("joiner outside", "a helper that joins itself shows its share", [join_inside]),
    ("joiner a member", "a stranger gets a third point", [join_stranger]),
    ("join pad", "a corrupt joiner reads a single share", [join_single]),
    ("join cover", "the coordinator reads the point of an honest joiner", [join_sum]),
    ("pad on sid", "pads that name no run cancel across two joins", [join_crossed]),
    ("cover on sid", "covers that name no run show the difference of two keys", [join_two_stores]),
    ("holder has the anchor", "holders tag a task with a false anchor", [lambda n: join_false_anchor(n, range(4))]),
    ("anchor fits the task", "a joiner takes another anchor than the task names", [lambda n: join_false_anchor(n, [])]),
    ("join tags", "a joiner takes a false anchor and vouches for it, and the phase of a holder shows", [join_vouched]),
    ("join tags", "a joiner takes a false anchor, a further join shows the offset in its share, and its own phase shows", [join_offset]),
    ("join tags, pad on sid, cover on sid", "a share on the weights of two sets lets a projection show the anchor's noise", [join_mixed]),
    ("no store stands, no links after a join", "a second join beside old links marks an honest prover", [overwrite]),
    ("tag on the store, anchor in the test", "a changed word of the own share shows the phase", [fault]),
    ("tag on the store", "a word that changes before the anchor run gives a false anchor", [early_fault]),
    ("tag on the store", "a word that changes after the anchor run marks an honest prover", [fault_marks]),
    ("tag on the store", "the same word and a second anchor run give a false anchor, beside cheaters or honest partners", [lambda n: fault_again(n, [0, 4, 5]), lambda n: fault_again(n, [0, 1, 2])]),
    ("tag on the store", "a word that becomes zero shows a coefficient of the key in a projection or a join", [lambda n: zeroed(n, "project"), lambda n: zeroed(n, "join")]),
    ("tag on the store", "a changed flag lets an anchor run take a later link", [flag]),
    ("a start ends the open run", "a refused start turns a session into an anchor run on a later link", [flipped]),
]
IDLE = [
    ("K2 on the anchor", "the test K2 on the anchor's matrix", [relinked, bare_z]),
    ("anchor tag names the store", "the store in the tag, which the digest of the anchor holds too", [other_store]),
    ("own nonce in a join", "the own nonce in a join, since a repeat sends equal bytes", [replay]),
    ("join tags", "the tags of a join alone, for a share on the weights of two sets, since pads and covers on two names do not cancel", [join_mixed]),
    ("no store stands", "the test that no store stands, alone", [overwrite]),
    ("no links after a join", "the empty list of links, alone", [overwrite]),
    ("tag on the store", "the tag of the store alone, for the phase on a word at a known offset, in sessions on the first anchor", [fault, lambda n: fault(n, True)]),
    ("anchor in the task", "the anchor in the task alone, for a mark, on one sum of projections or on one for each anchor", [two_anchors, lambda n: two_anchors(n, each=True)]),
]
LIMITS = [
    ("a false point of the key in a join ends a session at K3, and nobody is marked", lambda n: false_point(n, False)),
    ("the same ends at K4 on a sum of projections that passes K3, and nobody is marked", lambda n: false_point(n, True)),
    ("one mark among T first holders bars an anchor run", lambda n: barred(n, "mark")),
    ("one refill does the same", lambda n: barred(n, "refill")),
    ("one later link does the same", lambda n: barred(n, "link")),
    ("one loss before the first join cannot be filled", lost),
    ("on single links a dropped last message of a link bars this pair", single(cut_single)),
    ("on many links a dropped last message of a new link stops a pair whose link worked", cut_link),
]


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text))
        bad.extend([text] * (not ok))
    controls(check, TABLE, IDLE, [lambda n, w=w: honest(n, w) for w in ("anchor", "join", "refill", "tags", "relink", "second store")], make=World)
    one = sum(wide_noise(World(i, ["narrow noise"]), 1) for i in range(10))
    check("control: on the same wide noise one run tells all eight decoys in %d of 10" % one, one <= 3)
    check("control: on the same wide noise honest sessions end well", all(honest(World(i, ["narrow noise"]), "anchor") for i in range(3)))
    second = [single(play)(World(i, [rule])) for i in range(2) for rule, play in (("pinned links", late_link), ("pinned links", swapped), ("names of links", half_link))]
    check("control: on single links the count of links bars the plays on pins and names, which need a second link: %d of 6 work" % sum(second), not any(second))
    moves = (("anchor in the test", "session"), ("tied links", "run"), ("a start ends the open run", "flip"))
    gone, kept = (sum(single(lambda n: first_link(n, how))(World(0, [rule] * drop)) for rule, how in moves) for drop in (1, 0))
    check("control: on single links the plays on the anchor in the test, on tied links and on a refused start take the first link of a joined cheater: %d of 3, and %d under the rule" % (gone, kept), (gone, kept) == (3, 0))
    for text, play in LIMITS:
        got = sum(bool(play(World(i))) for i in range(3))
        check("under all rules, %s: %d of 3" % (text, got), got == 3)
    alone, helped, narrow, marked = long_noise(World(0))
    check("under all rules, on an anchor with long noise of a cheater, 20 sessions each reach Multiply: %d among three honest parties, %d with the help of the cheaters, and %d on a narrow anchor" % (alone, helped, narrow),
          alone <= 8 and helped >= 12 and narrow >= 18 and not marked)
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
