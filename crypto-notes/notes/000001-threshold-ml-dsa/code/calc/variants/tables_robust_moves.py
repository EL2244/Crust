"""Moves against robust Frazil for large groups (proofs/tables-large-robust.md, Table 2 and limit 1), on the parties of tables_robust_toy.py.

Run:  python3 tables_robust_moves.py   (about four minutes)

Real, at the sizes of ML-DSA-65, among 7 and 13 holders: roots, audit, locks, rounds 1 and 2 of the run for u, Commit, lists, votes, disputes and the long release, on points, subkeys, pads and marks.
Ideal: tables, u', kits and the first check are dealt as points. The second check is the function check2 below. An opening of part x hands out the points that its keys give. A link hides the refusal or shows it.
The moves read messages and the state of the f cheaters, and in part 4 the answers of one copied party. Three kinds of luck are planted: a kit whose hidden coin makes a pass or a refusal all but sure, a right guess where a row names one, and an audit that misses a bent attempt.
The judges true, right, refused and key read the true values. Floats stand for exact Gaussians, and SHAKE256 for F and Hash.
"""
import copy
from itertools import combinations, product

from _robust_plays import *


class Move:
    def __init__(m, N, seed, drop):
        m.g = g = group(N, seed, *drop, cheats=range(1, SIZES[N][0] + 1), size=(3, 1))
        m.C, m.hon, m.f = sorted(g.cheats), [j for j in range(N) if j not in g.cheats], g.f
        m.S = sorted(m.C + m.hon[:g.f + 1])

    def free(m, *items):      # cheaters keep no marks
        for c in m.C:
            for x in items: m.g.mark[c][x.id] = "free"
            m.g.erased[c].clear()
            m.g.held[c].pop(items[0].id, None)

    def pre(m, S, a, kit, star=None, msg=b"move"):
        g = m.g
        v = Box(S=sorted(S), mu=message_representative(g.K.pk, msg), a=a, kit=kit, msg=msg, star=star)
        if star is None: v.star = next(x for x in (raw(g.B, "star", next(IDS)) for _ in count()) if g.choose(Box(**{**vars(v), "star": x})))
        v.pick = g.choose(v)
        return v

    def true(m, v): return m.g.poly(dict(enumerate(m.g.number(v.a, v.kit, *v.pick[3:])[1])), list(range(m.f + 1)))
    def set(m, v, P): return Box(**{**vars(v), "P": P, "D": int(P[0] @ m.g.R.tr)})
    def low(m, P, zeros, size=40 * 2 ** 57):
        """P moved by a polynomial with zeros at these holders, so that its trace falls by 40 cells."""
        g = m.g
        w = weights(np.r_[g.sl[:1], g.pt[zeros]], np.r_[g.sl[:1], g.pt[:g.f]], g.R.taps)[:, 0]
        return P - scale(w, np.tile(g.R.one * U(size), (g.f + 1, 1)), g.R.taps)

    def start(m, kind, a=None, S=None, star=lambda x, j: x, msg=b"move"):
        """List and Number. Gives the view of the first signer, the sums for the keys, and P from the wraps that these sums open."""
        g = m.g
        a, kit, S = a or g.attempt(), g.kit(kind), S or m.S
        m.free(a, kit)
        one = {j: g.step1(j, S, msg, a, kit) for j in S}
        if any(x is None for x in one.values()): return None
        coin = xor(list(one.values()))
        two = {j: g.step2(j, a, star(coin, j)) for j in S}
        v = m.pre(S, a, kit, star(coin, S[0]), msg)
        v.keys = dict(zip(S, xor([x[0] for x in two.values()])))
        return m.set(v, g.poly({j: (two[j][2] ^ raw(8 * g.R.w, "wrap", g.d2(v), j, v.keys[j])).view(U) for j in S}, S))

    def finish(m, v, P=None, reply=None):
        """Release, on the opened polynomial or on P(j). Cheaters take their pads toward each signer under the digest that this P(j) gives. reply(j) stands for P(j) in the message."""
        g, P = m.g, P or (lambda j: v.P)
        v.d = {j: g.d3(m.set(v, P(j))) for j in v.S}
        g.lie = lambda st, c, x, label: {l: g.KS.sub(c, l, (label[0], v.d[l if l not in m.C else m.C[0]])) for l in x} if st == "subkeys" and label[0] in ("lock", "refuse") else x
        v.three = {j: g.step3(j, v.a, (reply or P)(j), v.keys[j], j in m.C) for j in v.S}
        v.done = all(x is not None for x in v.three.values())
        if v.done: v.locks = dict(zip(v.S, xor([x[0] for x in v.three.values()])))
        return v

    def z(m, v, Z, who=None):
        who = who or sorted(Z)
        return centre(m.g.slots(Z, who) + v.a.e, q) if len(who) > m.g.dz else None
    def right(m, v, z): return z is not None and bool((z == centre(v.a.Y[:1280] + times(v.pick[3], m.g.K.s[:1280]), q)).all())
    def unlock(m, v, keys): return m.z(v, {j: (v.three[j][2] - qstream(keys[j].tobytes(), ("lock", v.d[j], j), 1280 // m.g.kz)) % q for j in v.S})
    def refused(m, v): return not v.kit.b[first(int(m.true(v)[0] @ m.g.R.tr))]
    def value(m, pts, j, point, bits=1): return m.g.through(np.r_[pts[m.C], point[None]], m.C + [j], [])[-1] & U(2 ** bits - 1)
    def with_blinds(m, v, j, point):
        """The locks open with the blinds that one honest point gives."""
        lam = m.g.pack(m.value(v.a.blind, j, point))
        return v.done and m.refused(v) and m.right(v, m.unlock(v, {l: v.locks[l] ^ lam[i] for i, l in enumerate(v.S)}))
    def bare(m, v, Z): return m.z(v, {**Z, **{c: m.g.resp(v, c) for c in m.C}})
    def blank(m, v): return m.set(v, np.zeros((m.f + 1, m.g.R.w), U))      # a view that never ran takes any P
    def verdict(m, v, got):
        """The polynomial of the cell, from the points of the cheaters and one point that (E2) has shown."""
        j = min(got)
        return m.g.poly({**{c: m.g.cell(v, c) for c in m.C}, j: got[j].b}, m.C + [j]) & U(1)

    def quorum(m, stage, v, who):
        """These honest parties burn, members first, the cheaters vote too, and each opens if it can."""
        g, x = m.g, {c: m.g.macs(c, range(m.g.M), "burn%d" % stage, m.g.at(stage, v)) for c in m.C}
        for j in sorted(who, key=lambda j: not (v.a.id in g.held[j] and g.held[j][v.a.id].step == 3)):
            y = g.burn(j, stage, v, {l: t[j] for l, t in x.items()})
            if y: x[j] = y
        out = {j: g.opens(j, v.a, {l: t[j] for l, t in x.items() if j in t}) for j in who}
        return {j: y for j, y in out.items() if y}

    def second(m, v, Bp, who):
        g, x = m.g, {c: m.g.macs(c, range(m.g.M), "pass", H(m.g.d3(v), Bp)) for c in m.C}
        x.update({j: y for j in who for y in [g.vouch(j, v.a, Bp)] if y})
        out = {j: g.opens2(j, v.a, {l: t[j] for l, t in x.items() if j in t}) for j in who}
        return {j: y for j, y in out.items() if y}

    def witnesses(m, v, votes, who):
        x = {**{c: m.g.macs(c, range(m.g.M), "opened", m.g.opened(v)) for c in m.C}, **votes}
        out = {h: m.g.witness(h, v, {l: t[h] for l, t in x.items() if h in t}) for h in who}
        return {h: y for h, y in out.items() if y is not None}

    def key(m, one, two):
        try: return one[0] is not None and two[0] is not None and bool((centre(divide((one[0] - two[0]) % q, one[1] - two[1]), q) == m.g.K.s[:1280]).all())
        except IndexError: return False


def two_views(m, how):
    """One member holds a second coin, and both classes open their points of the number. All votes go to all, or the witnesses are asked to burn on both views (twice), or only one of them is, whose memory from before the first burn may serve the second (copy)."""
    g, mem = m.g, m.hon[:m.f + 1]
    B = mem[-1:]
    v = m.start("", star=lambda x, j: flip(x) if j in B else x)
    w, rest = m.pre(v.S, v.a, v.kit, flip(v.star)), m.hon[m.f + 1:]
    if w.pick is None: return False
    if how == "twice": got = [m.quorum(2, v, mem[:-1] + rest), m.quorum(2, w, B + rest)]
    elif how != "all":
        h = rest[0]
        twin = dict(g.mark[h]), dict(g.held[h])
        got = [m.quorum(2, v, mem[:-1] + [h])]
        if how == "copy": g.mark[h], g.held[h] = twin
        got.append(m.quorum(2, w, B + rest))
    else:
        view = {j: w if j in B else v for j in m.hon}
        x = {j: g.burn(j, 2, view[j]) for j in m.hon}
        assert all(x.values())
        out = {j: g.opens(j, v.a, {**{l: t[j] for l, t in x.items() if l != j}, **{c: g.mac(c, j, "burn2", g.at(2, view[j])) for c in m.C}}) for j in m.hon}
        got = [{j: y for j, y in out.items() if y and (j in B) == i} for i in (0, 1)]
    if not all(got): return False
    D = [int(m.value(g.number(y.a, y.kit, *y.pick[3:])[1], j, x[j].point, 64) @ g.R.tr) for y, x in zip((v, w), got) for j in [max(x, key=lambda l: l in mem)]]
    return (D[0] - D[1] - g.number(v.a, v.kit, *v.pick[3:])[0] + g.number(w.a, w.kit, *w.pick[3:])[0]) % 2 ** 64 == 0


def again(m, n):
    """n honest witnesses burn a list that never ran. The attempt is then listed among the others, with known blinds."""
    g = m.g
    v = m.pre(m.S, g.attempt(), g.kit())
    got = m.quorum(2, v, m.hon[-n:])
    w = got and m.start("r", v.a)
    return bool(w) and m.with_blinds(m.finish(w), *next((j, x.blind) for j, x in got.items()))


def spend(m):
    g = m.g
    v = m.pre(m.C + m.hon[-m.f - 1:], g.attempt(), g.kit())
    got = m.quorum(2, v, m.hon[:m.f + 1])
    w = got and m.start("r", v.a)
    return bool(w) and m.with_blinds(m.finish(w), *next((j, x.blind) for j, x in got.items()))


def after(m):
    v = m.finish(m.start("r"))
    got = m.quorum(2, v, m.hon)
    return bool(got) and m.with_blinds(v, *next((j, x.blind) for j, x in got.items()))


def untested(m):
    """One member releases on a polynomial that is bent through its point, and all others burn on it."""
    g, v, j = m.g, m.start("r"), m.hon[0]
    w = m.set(v, m.low(v.P, [j] + m.C[1:]))
    g.step3(j, v.a, w.P, v.keys[j])
    got = m.quorum(3, w, m.hon)
    if not got: return False
    return m.refused(v) and m.right(v, m.bare(v, {l: x.z for l, x in m.second(w, m.verdict(w, got), m.hon).items()}))


def oracle(m, witness):
    """On a list that never completes, an absent party answers a right guess of the polynomial and refuses a wrong one."""
    g, out = m.g, []
    for h, wrong in zip(m.hon[-2:], (0, 1)):
        a, kit = g.attempt(), g.kit()
        v = m.pre(m.S if witness else m.C + m.hon[:m.f] + [h], a, kit)
        v = m.set(v, m.true(v) + U(wrong))
        if witness: out.append(g.burn(h, 3, v, {c: g.mac(c, h, "burn3", g.d3(v)) for c in m.C}))
        else: out.append(g.step1(h, v.S, v.msg, a, kit) is not None and g.step2(h, a, v.star) and g.step3(h, a, v.P, raw(g.B, "guess")))
    return out[0] is not None and out[1] is None


def false_coin(m, right):
    """No honest wrap opens on a false coin, so the cheaters form P from their own points and a guess of one honest point."""
    g, v = m.g, m.start("p", star=lambda x, j: flip(x))
    pts = g.number(v.a, v.kit, *v.pick[3:])[1]
    P = g.poly({**{c: pts[c] for c in m.C}, m.hon[0]: pts[m.hon[0]] + U(not right)}, m.C + m.hon[:1])
    v = m.finish(v, lambda j: P, lambda j: (m.C, pts[m.C]) if "value" in g.drop and j not in m.C else P)      # with no value in the reply a party adds its own point
    return v.done and m.right(v, m.unlock(v, v.locks))


def false_number(m, each):
    v = m.start("r")
    v = m.finish(v, lambda j: m.low(v.P, [j] + [c for c in m.C if c != j][:m.f - 1] if each else m.C))
    return v.done and m.refused(v) and m.right(v, m.unlock(v, v.locks))


def stage3(m, how):
    g, v = m.g, m.finish(m.start("r"))
    got = m.quorum(3, v, m.hon)
    if how == "at once": return m.refused(v) and m.right(v, m.bare(v, {j: x.rest.z for j, x in got.items() if hasattr(x, "rest")}))
    j, Bp = m.hon[0], m.verdict(v, got)
    if how != "true": Bp = (Bp + weights(np.r_[g.sl[:1], g.pt[[j] + m.C[1:]]], np.r_[g.sl[:1], g.pt[:g.f]], g.R.taps)[:, 0]) & U(1)
    more = m.second(v, Bp, m.hon)
    return bool(more) and m.with_blinds(v, *next((l, x.blind) for l, x in more.items()))


def no_list(m):
    """Witnesses answer two lists that never ran, on two challenges."""
    g, a, kit, got = m.g, m.g.attempt(), m.g.kit(), []
    for who in (m.hon[:g.kz], m.hon[-g.kz:]):
        v = m.blank(m.pre(m.C + [j for j in m.hon if j not in who][:m.f + 1], a, kit))
        got.append((m.bare(v, m.witnesses(v, {}, who)), v.pick[3]))
    return m.key(*got)


def unshown(m):
    v = m.finish(m.start("r"))
    votes = {j: x for j in m.hon[:m.f + 1] for x in [m.g.show(j, v.a, v.locks[j])] if x}
    return m.refused(v) and m.right(v, m.bare(v, m.witnesses(v, votes, m.hon[m.f + 1:])))


def other_challenge(m):
    v = m.finish(m.start("p"))
    votes, w = {j: m.g.show(j, v.a, v.locks[j]) for j in m.hon[:m.f + 1]}, m.blank(m.pre(v.S, v.a, v.kit))
    return m.key((m.unlock(v, v.locks), v.pick[3]), (m.bare(w, m.witnesses(w, votes, m.hon[m.f + 1:])), w.pick[3]))


def run_u(m, b):
    """Rounds 1 and 2 of the run for u, on the true e."""
    g, who = m.g, b.who
    e = (g.through(np.array([g.send_e(b, j) for j in who[:g.f + 1]]), who[:g.f + 1], [])[0] & M17).ravel()[:2816].astype(I)
    return {j: g.send_e2(b, j, e, who[:g.f + b.k]) for j in who[:g.f + b.k]}


def check2(m, b):
    """Rounds 3 and 4, as an ideal step. They pass if all honest preparers are set and have not opened, hold one digest, and form true rows: each for the attempts outside its own K, on the true e."""
    g, st = m.g, [b.st[j] for j in m.hon]
    e = (g.through(g.ps[:g.f + 1] - b.pa[:g.f + 1], range(g.f + 1), [])[0] & M17).ravel()[:2816].astype(I)
    rows = all(x.K == st[0].K for x in st) and all(b.st[j].e is not None and (b.st[j].e == e).all() for j in b.who[:g.f + b.k])
    return all(x.ready and not x.dead and x.g == st[0].g for x in st) and (rows or "rows" in g.drop)


def split_batch(m, how):
    """Two honest parties off the panels of attempt 0 show their points of it, in an audit or in an opening after round 4, and the others sign on it."""
    g, who = m.g, list(range(m.g.M))
    g.panels = (g.T, g.T)      # panels of T holders leave two or more off both
    b, out = g.outputs(who), who[-g.kz:]
    for j in who: g.root(b, j, b"coin")
    K = {j: [0] if how == "K" and j in out else [1] for j in who}
    macs = {j: g.last(b, j, K[j]) for j in who}
    got = {j: g.lock1(b, j, xor([g.mac(l, j, "last", b.st[j].g) if l in m.C else macs[l][j] for l in who if l != j])) for j in who}
    if None in got.values() or not all(g.take(b, j, 0, {l: got[l][0] for l in who}) for j in who): return False
    sent = run_u(m, b)
    if not check2(m, b): return False
    seen = {j: got[j][1][0].pmu if how == "K" else g.open_x(b, j)[0].pmu for j in out}
    two = {j: x for j in who for x in [g.lock2(b, j)] if x}
    for j in who: g.take(b, j, 1, two)
    msg = {j: g.send_commit(b, j) for j in who if j not in out}
    if None in msg.values(): return False
    b.items = b.items[:1]
    g.finish_batch(b, msg, sent, [])
    v = m.finish(m.start("p", g.ready[0], who[:g.T]))
    mu = g.slots({**seen, **{c: v.a.pmu[c] for c in m.C}}, sorted(m.C + out))
    return m.key((m.unlock(v, v.locks) - v.a.e, v.pick[3]), (mu, 0 * v.pick[3]))


def many_e(m, late):
    """Round 2 of the run for u is asked on twelve more values of e under one mask, before or after the true run and the second lock. All get ready."""
    g, who = m.g, list(range(m.g.M))
    b = g.outputs(who)
    for j in who: g.root(b, j, b"coin")
    macs = {j: g.last(b, j, [0]) for j in who}
    got = {j: g.lock1(b, j, xor([macs[l][j] for l in who if l != j])) for j in who}
    assert all(g.take(b, j, 0, {l: got[l][0] for l in who}) for j in who)
    def end():
        run_u(m, b)
        assert check2(m, b)
        two = {j: g.lock2(b, j) for j in who}
        assert all(g.take(b, j, 1, two) for j in who)
    if late: end()
    panel, a, out = who[:g.f + b.k], b.items[1], []
    for l in range(-1, 11):
        x = [g.send_e2(b, j, (np.arange(2816) == 256 * l).astype(I), panel) for j in panel]
        if any(y is None for y in x): return False
        out.append(sum(y[a.i] for y in x))
    if not late: end()
    return (np.concatenate([(x - out[0]) % 2 ** 17 for x in out[1:]]) == np.r_[a.x[:1280], 2 * a.x[1280:]] % 2 ** 17).all()


def ready(m, audit=1, kind="p", before=None):
    """A batch up to Commit that leaves out attempt 1, and a list on its first attempt. If the audit fell on this attempt, a second K follows the pass. before(b) runs ahead of the second lock."""
    g, who = m.g, list(range(m.g.M))
    g.panels = (g.T, g.T)
    b = g.outputs(who)
    for j in who: g.root(b, j, b"coin")
    macs = {j: g.last(b, j, [audit]) for j in who}
    b.total = {j: xor([macs[l][j] for l in who if l != j]) for j in who}
    b.got = got = {j: g.lock1(b, j, b.total[j]) for j in who}
    if audit != 1 and None in [g.last(b, j, [1]) for j in who]: return b, None, None
    assert all(g.take(b, j, 0, {l: got[l][0] for l in who}) for j in who)
    sent = run_u(m, b)
    assert check2(m, b)
    if before: before(b)
    two = {j: g.lock2(b, j) for j in who}
    if not all(g.take(b, j, 1, two) for j in who): return b, None, None
    g.finish_batch(b, {j: g.send_commit(b, j) for j in who}, sent, [1])
    v = m.finish(m.start(kind, g.ready[0]))
    return b, v, m.unlock(v, v.locks)


def repeat(m, how):
    """After a signature the coordinator repeats a step of the batch, or asks it to open. Or it has changed K after the pass."""
    g, (b, v, z) = m.g, ready(m, int(how != "early K"))
    if v is None: return False
    mask = lambda seen: len(seen) + m.f > g.dz and m.key((z - v.a.e, v.pick[3]), (g.slots({**seen, **{c: v.a.pmu[c] for c in m.C}}, sorted(m.C + list(seen))), 0 * v.pick[3]))      # on the points of those that answer
    if how == "early K": return mask({j: b.got[j][1][0].pmu for j in m.hon})
    if how in ("pass", "open"):
        for j in m.hon * (how == "pass"): g.lock1(b, j, b.total[j])
        seen = {j: g.open_x(b, j) for j in m.hon}
        return mask({j: x[0].pmu for j, x in seen.items() if x})
    if how == "K":
        macs = {j: g.last(b, j, [0]) for j in b.who}
        if None in macs.values(): return False
        got = {j: g.lock1(b, j, xor([macs[l][j] for l in b.who if l != j])) for j in m.hon}
        return mask({j: x[1][0].pmu for j, x in got.items() if x})
    if how in ("hold", "listed"):
        if how == "hold": g.dismiss(v)
        for j in m.hon: g.send_commit(b, j)
        w = m.start("p", v.a, msg=b"other")
        return bool(w) and m.key((z, v.pick[3]), (m.unlock(m.finish(w), w.locks), w.pick[3]))
    step, acc, a, b.items = CON.k1 * q / 2 ** 17, np.zeros(1280), v.a, [v.a]
    for t in range(600):      # new noise on each coin averages out
        if any(g.root(b, j, b"coin%d" % t) is None for j in b.who): return False
        msg = {j: g.send_commit(b, j) for j in b.who}
        acc += centre(sum(msg[j][a.i][1][0] for j in a.R[0]) - a.e, q)
    return (np.rint((z + acc / 600) / step) == a.x[:1280]).all()


def sums_of(m, k, j):
    """The point of j as w sums on the values of a wire with k slots, and w values that these sums give if they are independent modulo 2."""
    g = m.g
    W = weights(np.r_[g.sl[:k], g.pt[m.C]], g.pt[[j]], g.R.taps)[0]
    A = np.array([mul(W[t], x, g.R.taps) for t in range(k) for x in g.R.IN])
    return (W, A) + next(((list(x), y) for x in combinations(range(len(A)), g.R.w) for y in [solve2((A[list(x)] % U(2)).astype(B8), np.eye(g.R.w, dtype=B8))] if y is not None), (None, None))


def small(m, k, j, mine, pts, bound, step):
    """The values on packed wires, from the points of the cheaters and of j, by a search over small values."""
    g, e, (W, A, piv, back) = m.g, np.eye(m.g.R.w, dtype=U), sums_of(m, k, j)
    r = mine - sum(g.by(W[k + i], pts[c]) for i, c in enumerate(m.C))
    back, rest = back.astype(U), [i for i in range(len(A)) if i not in piv]
    for _ in range(5): back = back @ (U(2) * e - A[piv] @ back)
    grid = np.array(list(product(range(-bound * step, bound * step + 1, step), repeat=len(rest))), I)
    T, out = (grid @ (A[rest] @ back & M17).astype(I)) % 2 ** 17, []
    for y in (r @ back & M17).astype(I):
        at = np.flatnonzero((y[0] - T[:, 0] + bound * step) % 2 ** 17 <= 2 * bound * step)
        at = at[(abs(centre(y - T[at], 2 ** 17)) <= bound * step).all(1)]
        if len(at) != 1: return None
        x = np.zeros(len(A), I)
        x[piv], x[rest] = centre(y - T[at[0]], 2 ** 17), grid[at[0]]
        out.append(x)
    return np.concatenate(out)


def opens_early(m, twin, nonce):
    """One honest party, or a copy of it, opens part x after round 4 and before its second lock. Its points of the blinds lie in this part too."""
    g, j, got = m.g, m.hon[-1], []
    def before(b):
        st, marks = b.st[j], dict(g.mark[j])
        if twin: b.st[j] = copy.copy(st)
        got.append(g.open_x(b, j))
        if twin: b.st[j], g.mark[j] = st, marks
    b, v, z = ready(m, 1, "p" if nonce else "r", before)
    if v is None or got[0] is None: return False
    if not nonce: return m.with_blinds(v, j, v.a.blind[j])
    x = [small(m, b.k, j, got[0][v.a.i].px[i], v.a.px[i], (12, 20)[i], 1 + i) for i in (0, 1)]
    return m.right(v, z) and all(y is not None and (y[:len(t)] == t).all() for y, t in zip(x, (v.a.x[:1280], 2 * v.a.x[1280:])))


def given_c(m):
    """Witnesses are handed another challenge beside the true hash."""
    g, v = m.g, m.finish(m.start("p"))
    votes, o = {j: g.show(j, v.a, v.locks[j]) for j in m.hon[:m.f + 1]}, m.pre(v.S, v.a, v.kit)
    w = Box(**{**vars(v), "pick": v.pick[:3] + o.pick[3:]})
    return m.key((m.unlock(v, v.locks), v.pick[3]), (m.bare(w, m.witnesses(w, votes, m.hon[m.f + 1:])), w.pick[3]))


def rushed(m):
    """A cheater reads the terms on the links, spoils the locks of a pass and cancels the refusal."""
    g = m.g
    g.lie = lambda st, j, x, v: (rows(g, j, x[0], v), x[1], x[2], xor([y[3] if len(y) > 3 else 0 * x[3] for l, y in v.seen.items() if l != j])) if st == "release" and j == 1 else x
    try: g.run(b"rush", "p", m.S)
    except Event as e:
        assert (e.how, e.who) == ("named", [1])
        return False
    return g.v.b == 1 and not g.v.sig


def framed(m):
    """Cheaters bend a commitment by A delta, and shift the response by delta: the false candidate verifies."""
    g = m.g
    w = qweights([g.qp[j] for j in m.hon[:m.f + 1]] + g.qs[:1], g.qs[:2])[:, -1]
    u, t = [1, int(w[1])], [0, q]
    while True:      # a short vector of the lattice of slot values
        if t[0] ** 2 + t[1] ** 2 < u[0] ** 2 + u[1] ** 2: u, t = t, u
        r = round((u[0] * t[0] + u[1] * t[1]) / (u[0] ** 2 + u[1] ** 2))
        if not r: break
        t = [t[0] - r * u[0], t[1] - r * u[1]]
    delta, slots = np.r_[u, np.zeros(1278, I)], np.eye(1, 1280 // g.kz, dtype=I) * u[0] % q
    g.lie = lambda st, j, x, a: g.K.A.times(delta % q) if st == "bend" and j == min(g.cheats & set(a.R[1])) and a.i else x
    perm = g.rng.permutation
    g.rng = Box(**{k: getattr(g.rng, k) for k in ("integers", "bytes", "random", "normal")}, permutation=lambda x: np.arange(x) if np.isscalar(x) else perm(x))      # the audit misses the bent attempts
    g.attempt()
    move = lambda g, j, x, v: (x + shift(g, v, slots)[j]) % q
    g.lie = both(whole("witness", move), part("release", 2, move))(g)
    try: g.run(b"frame", "p", sorted(m.C[:1] + m.hon[:g.T - 1]))
    except Event as e: return not set(e.who) <= g.cheats
    v = g.v      # two candidates and a signature with no name, while the true response does not verify
    assert v.sig and g.n.many == 1 and not g.K.finish(v.msg, centre(v.a.Y[:1280] + times(v.pick[3], g.K.s[:1280]), q) + v.pick[0], *v.pick[1:4])
    return False


def table(*moves):
    for rule, what, fn in moves:
        n = [sum(bool(fn(Move(N, 900 + 10 * i + N, d))) for N in (7, 13) for i in range(2 - QUICK)) for d in ((), rule.split("&"))]
        check(f"{rule}: {what}: {n[0]} and {n[1]} of {4 - 2 * QUICK}", n == [0, 4 - 2 * QUICK])


print("1. Moves of a lying coordinator with f cheaters, among 7 and 13: runs that work under all rules, and with the rules of the row dropped")
table(("digest", "burns name the list and not the view: T'(c) - T'(c') shows", lambda m: two_views(m, "all")),
      ("once", "a witness burns twice: T'(c) - T'(c') shows", lambda m: two_views(m, "twice")),
      ("quorum", "one vote less: a burnt attempt is listed again, and a refused response opens", lambda m: again(m, m.f)),
      ("spend", "a burnt item stays free: it is listed again, and a refused response opens", spend),
      ("after", "(D1) after Release: a refused response opens", after),
      ("witness", "no test of the own point in (E1): a refused response shows", untested),
      ("members", "no votes of members before this test: it tells a right guess of the number from a wrong one", lambda m: oracle(m, True)),
      ("shown key", "no key in the reply to Number: the test tells a right guess from a wrong one", lambda m: oracle(m, False)),
      ("shown key", "the same, given a right guess of P: a response opens on a false coin", lambda m: false_coin(m, True)),
      ("own point", "no test of the own point in Release: a refused response opens", lambda m: false_number(m, False)),
      ("P in d3", "d3 holds D only: a refused response opens", lambda m: false_number(m, True)),
      ("second", "(E4) with no second quorum: a refused response shows", lambda m: stage3(m, "at once")),
      ("B holds 1", "votes on a B with the value 0: a refused response opens", lambda m: stage3(m, "true")),
      ("point on B", "votes with no test on B: a refused response opens", lambda m: stage3(m, "bent")),
      ("second size", "f + 1 votes in (E4): a refused response opens", lambda m: stage3(m, "bent")),
      ("f + 1", "a witness answers on f votes: two lists that never ran give s_1", no_list),
      ("showing", "(Z1) with no key shown: a refused response shows", unshown),
      ("opened label", "votes that name the attempt only: a second challenge gives s_1", other_challenge),
      ("own c", "a witness takes the challenge from the request: a second challenge gives s_1", given_c),
      ("K&rows", "K outside all digests, and a second check with no rows: an audited attempt releases, which gives s_1", lambda m: split_batch(m, "K")),
      ("lock 2", "Commit with strings of the second lock missing: an opened attempt releases, which gives s_1", lambda m: split_batch(m, "x")),
      ("one e", "round 2 of the run on twelve more values of e: the nonce of an attempt shows, and all get ready on it", lambda m: many_e(m, False)),
      ("one e&erased x", "the same after the second lock, which keeps part x: the nonce of a ready attempt shows", lambda m: many_e(m, True)),
      ("locked part&erased x", "part x is kept at the second lock and opens after it: the mask of a released attempt shows, which gives s_1", lambda m: repeat(m, "open")),
      ("one K", "a second K follows the pass: the audited attempt releases, which gives s_1", lambda m: repeat(m, "early K")),
      ("one K&one pass", "a second K and a second pass after Commit show the mask of a released attempt, which gives s_1", lambda m: repeat(m, "K")),
      ("one hold", "a repeat of Commit frees a listed attempt: two responses on one mask give s_1", lambda m: repeat(m, "listed")),
      ("one hold&erased items", "a repeat of Commit frees a spent attempt, if its points are kept: the same", lambda m: repeat(m, "hold")),
      ("one root&points of x&own g_n&one Commit", "600 more roots and Commits on new coins: x_1 of a released attempt shows", lambda m: repeat(m, "root")))
n = [sum(bool(false_coin(Move(N, 990 + N, d), right)) for N in (7, 13)) for right in (True, False) for d in (["value"], ["shown key"], ["value", "shown key"])]
check("a false coin with f points in place of P in the reply, with no key, and with both: %d, %d and %d of 2 on a right guess of P, and %d, %d and %d on a wrong one" % tuple(n), n == [0, 2, 2, 0, 0, 0])
n = [sum(bool(repeat(Move(N, 990 + N, d), "pass")) for N in (7, 13)) for d in (["one pass"], ["one pass", "erased x"])]
check("no move from a second pass and a request to open after a release: %d of 2 with one pass dropped, and %d of 2 with erased x dropped too" % tuple(n), n == [0, 0])
print("2. Moves of f cheaters beside the honest coordinator, in the same form")
table(("link", "the refusal in the clear on the link: a pass is read as a refusal, with no name", rushed),
      ("candidates", "names off the candidate that verifies: an honest party is named", framed))
print("3. Rows that drop several rules: runs that work when one of these rules is kept")
for rules, fn in (("K&rows", lambda m: split_batch(m, "K")), ("one e&erased x", lambda m: many_e(m, True)), ("locked part&erased x", lambda m: repeat(m, "open")), ("one K&one pass", lambda m: repeat(m, "K")),
                  ("one hold&erased items", lambda m: repeat(m, "hold")), ("one root&points of x&own g_n&one Commit", lambda m: repeat(m, "root"))):
    n = {x: sum(bool(fn(Move(N, 990 + N, set(rules.split("&")) - {x}))) for N in (7, 13)) for x in rules.split("&") + ["none"]}
    check(f"{rules}: " + ", ".join(f"{x} kept {k}" for x, k in n.items()) + " of 2", list(n.values()) == [0] * (len(n) - 1) + [2])
print("4. Limit 1, under all rules: runs that work when the coordinator asks the honest party itself, and when it asks a copy of it")
for what, fn in (("a copy in the meet of two quorums burns on a second view: T'(c) - T'(c') shows", lambda m, twin: two_views(m, "copy" if twin else "one")),
                 ("a copy from before the second lock opens part x: the whole nonce of a released attempt shows, on two and three slots", lambda m, twin: opens_early(m, twin, True)),
                 ("the same: the blinds show, and a refused response opens", lambda m, twin: opens_early(m, twin, False))):
    n = [sum(bool(fn(Move(N, 900 + 10 * i + N, ()), twin)) for N in (7, 13) for i in range(2 - QUICK)) for twin in (False, True)]
    check(f"{what}: {n[0]} and {n[1]} of {4 - 2 * QUICK}", n == [0, 4 - 2 * QUICK])
n = [sum(sums_of(m, m.g.k, j)[2] is not None for j in m.hon) for m in (Move(7, 1, ()), Move(13, 1, ()))]
check("the search for the nonce needs five sums that are independent modulo 2, which the points of %d of 5 and %d of 9 honest holders give" % tuple(n), n == [4, 8])
sys.exit(1 if bad else 0)
