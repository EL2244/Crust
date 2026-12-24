"""Row A10 on a dealt key with a committee, for adaptive_graupel_inputs.py: steps 1 to 6 of a resharing as messages, with all tags, in a ring of degree 16 with 40 lists."""
from _adaptive_graupel_more import *

LISTS, NEW = 40, [129, 130, 131]
def values(k, n, *a): b = flow(16 * n, "prf", k, a); return [int.from_bytes(b[16 * t:16 * t + 16], "little") % QH for t in range(n)]
def lagrange(j, x, at): return functools.reduce(lambda u, m: u * (x - m) * pow(j - m, -1, QH) % QH, [m for m in at if m != j], 1)
def tag(k, rid, name, a, b, view): return flow(32, "echo", k, rid, min(a, b), max(a, b), name, a, view)
def pair_key(sa, sb, a, b, tid, ca, cb): return xor(flow(32, "pair", sa, a, b, tid, sorted((ca, cb))), flow(32, "pair", sb, b, a, tid, sorted((ca, cb))))
def weights(rid, listed): return [[x - 128 for x in flow(3 * DEG, "weights", rid, listed, k)] for k in range(LISTS)]
def centred(x): return x - QH if x > QH // 2 else x


class Mover(Party):
    def __init__(s, w, i, task, eks, dk, table, rec): super().__init__(w, i); s.i, s.task, s.eks, s.dk, s.table, s.rec = i, task, eks, dk, table, rec
    def peers(s): return [m for m in s.task["S"] + NEW if m != s.i and max(m, s.i) > 128]

    def holds(s, ok):
        if not ok:
            raise Refused("base")

    @step()
    def one(s):
        s.tid, s.nonce, s.out = H("task", s.task), s.fresh(64), {m: s.net.encaps(s.eks[m], s.fresh()) for m in s.peers()}
        return dict(nonce=s.nonce, cts={m: c for m, (c, _) in s.out.items()})

    @step("nonces", "cts")
    def two(s, nonces, cts):
        s.holds(nonces[s.i] == s.nonce)
        s.rid, s.k = H("rid", s.tid, nonces), {m: pair_key(s.out[m][1], s.net.decaps(s.dk, cts[m]), s.i, m, s.tid, s.out[m][0], cts[m]) for m in s.peers()}
        s.k |= {m: s.rec["pairs"][m] for m in s.task["S"] if s.rec and m != s.i}
        return {m: tag(s.k[m], s.rid, "joined", s.i, m, s.rid) for m in s.task["S"] if m != s.i}

    @step("tags")
    def three(s, tags):
        s.holds(all(tags.get(m) == tag(s.k[m], s.rid, "joined", m, s.i, s.rid) for m in s.k))
        g = s.net.rng
        at0 = [x * lagrange(s.i, 0, s.task["S"]) % QH for x in s.rec["share"]] + [int(round(g.normal(0, 2.0**40))) % QH for _ in range(LISTS)]
        slope = [int(g.integers(QH)) for _ in at0]
        return {i: dict(tag=tag(s.k[i], s.rid, "dealt", s.i, i, s.rid), point=[(a + b * (i - 128) + p) % QH for a, b, p in zip(at0, slope, values(s.k[i], DEG + LISTS, "pad", s.rid))]) for i in NEW}

    @step("got")
    def four(s, got):
        s.holds(all(got[j]["tag"] == tag(s.k[j], s.rid, "dealt", j, s.i, s.rid) for j in s.task["S"]))
        total = [sum(c) % QH for c in zip(*[[x - p for x, p in zip(got[j]["point"], values(s.k[j], DEG + LISTS, "pad", s.rid))] for j in s.task["S"]])]
        s.share, s.blinds, s.mine = total[:DEG], total[DEG:], s.fresh(64)
        return s.mine

    @step("listed")
    def five(s, listed):
        s.holds(listed[s.i] == s.mine)
        s.listed, s.view = listed, H("view", s.rid, listed)
        return {m: tag(s.k[m], s.rid, "weights", s.i, m, s.view) for m in NEW if m != s.i}

    @step("tags")
    def six(s, tags):
        s.holds(all(tags.get(m) == tag(s.k[m], s.rid, "weights", m, s.i, s.view) for m in NEW if m != s.i))
        rows = [(a + b) % QH for c0, c1 in s.table for a, b in zip(c0, ring(c1, s.share))]
        return [(dot(wt, rows) + b) % QH for wt, b in zip(weights(s.rid, s.listed), s.blinds)]


def solve(A, y, p):
    R = [[x % p for x in a] + [b % p] for a, b in zip(A, y)]
    for c in range(len(A[0])):
        at = next((i for i in range(c, len(R)) if R[i][c]), None)
        if at is None:
            return None
        R[c], R[at] = R[at], R[c]
        R[c] = [x * pow(R[c][c], -1, p) % p for x in R[c]]
        R = [r if i == c or not r[c] else [(x - r[c] * z) % p for x, z in zip(r, R[c])] for i, r in enumerate(R)]
    return [R[i][-1] for i in range(len(A[0]))]


def links(T, reads, w):
    """Among 25, a read shows the ML-KEM key of place 2, and T - 1 reads show keys of the dealer's link. In three runs the coordinator plays 2 toward the new parties and deals zeros.
    The value of a list at 0 is then -4/437 times a short sum, plus a blind and known values. A run gives 40 equations on the 48 errors of this ring. With no read it gives True if all lists end short at 0."""
    g, (a, h), draw = w.rng, (2, 21), lambda: [int(w.rng.integers(QH)) for _ in range(DEG)]
    F = [23] + [j for j in range(1, 26) if j not in (a, h, 23)][:T - 2]
    S, ok, co, table = sorted([a, h] + F[1:]), [int(g.integers(-1, 2)) % QH for _ in range(DEG)], [draw() for _ in range(T - 1)], []
    for c1 in (draw(), draw(), draw()):
        table.append(([(int(round(g.normal(0, 4.53))) - y) % QH for y in ring(c1, ok)], c1))
    pk, kem = {(i, j): g.bytes(32) for i in range(1, 26) for j in range(i + 1, 26)}, {i: w.pair("kem") for i in range(1, 26)}
    rec = {i: dict(share=[(x + sum(c[k] * pow(i, d + 1, QH) for d, c in enumerate(co))) % QH for k, x in enumerate(ok)], pairs={j: pk[min(i, j), max(i, j)] for j in range(1, 26) if j != i}) for i in range(1, 26)}
    one_count, held, eqs, ys, short = Party(w, "count").keeps("a fallen number loses its key"), {}, [], [], True
    for j in F[::-1] if reads else ():      # the count admits a read of a link while fewer than T keys are lost
        if len(held) + 1 + one_count < T:
            held[j] = rec[j]["share"]
        else:
            w.refused.append(("count", "read", "a fallen number loses its key"))
    for run in range(3):
        keys = kem | {i: w.pair("kem") for i in NEW}
        task, eks = dict(S=S, run=run), {i: keys[i][1] for i in S + NEW}
        p = {m: Mover(w, m, task, eks, keys[m][0], table, rec.get(m)) for m in S + NEW}
        o = {m: x.one() for m, x in p.items()}
        nonces, tid, fake = {m: o[m]["nonce"] for m in p}, H("task", task), {i: w.encaps(eks[i], g.bytes(32)) for i in NEW if reads}
        rid, t2 = H("rid", tid, nonces), {m: x.two(nonces=nonces, cts={y: fake[m][0] if y == a and m in fake else o[y]["cts"][m] for y in x.peers()}) for m, x in p.items()}
        sent = {j: p[j].three(tags={m: t2[m][j] for m in p if m != j}) for j in S}
        if reads:
            k = {i: pair_key(fake[i][1], w.decaps(kem[a][0], o[i]["cts"][a]), a, i, tid, fake[i][0], o[i]["cts"][a]) for i in NEW}
            sent[a] = {i: dict(tag=tag(k[i], rid, "dealt", a, i, rid), point=values(k[i], DEG + LISTS, "pad", rid)) for i in NEW}
        listed = {i: p[i].four(got={j: sent[j][i] for j in S}) for i in NEW}
        t5 = {i: p[i].five(listed=listed) for i in NEW}
        ls = {i: p[i].six(tags={m: t5[m][i] for m in NEW if m != i}) for i in NEW}
        at0, la = [(2 * x - y) % QH for x, y in zip(ls[129], ls[130])], lagrange(a, 0, S)
        short &= all(abs(centred(x)) < 2**46 for x in at0)
        c, known = (1 - la * lagrange(0, a, [0] + F)) % QH, [-la * sum(lagrange(j, a, [0] + F) * x[n] for j, x in held.items()) % QH for n in range(DEG)]
        c0, r1 = [x for t in table for x in t[0]], [x for t in table for x in ring(t[1], known)]
        eqs += weights(rid, listed)
        ys += [centred(437 * (y - (1 - c) * dot(wt, c0) - dot(wt, r1)) % QH) for wt, y in zip(eqs[-LISTS:], at0)]
    if not reads:
        return short
    e19, e23 = (solve(eqs, [y * pow(-4, -1, q) for y in ys], q) for q in (19, 23))
    e = e19 and e23 and [next(x for x in range(-218, 219) if x % 19 == u and x % 23 == v) for u, v in zip(e19, e23)]
    return bool(e) and solve(turned(table[0][1]), [x - y for x, y in zip(e[:DEG], table[0][0])], QH) == ok
