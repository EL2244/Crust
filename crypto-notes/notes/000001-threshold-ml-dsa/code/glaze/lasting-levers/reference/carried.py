"""Section 4 of specs/glaze-lasting-levers.md: the session. Each party also runs its tests on the honest messages."""
import os
import sys
from functools import cache

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path += [os.path.join(HERE, "..", "..", x, "reference") for x in ("lasting-samples", "lasting", "joined")]
import ring
import sessions
from channel import summed
from ring import V
from sessions import *

# number of the class: cut, bits of an entry of z, beta_z
MORE = {1: (59, 74, 65 << 141), 2: (60, 76, 143 << 144), 3: (60, 77, 161 << 146), 4: (59, 74, 173 << 140), 5: (60, 76, 3 << 150), 6: (60, 77, 27 << 149)}


def cubic(beta, x):
    """The product modulo X^3 - X - 4."""
    c = [sum(beta[a] * x[e - a] for a in range(3) if 0 <= e - a < 3) for e in range(5)]
    return obj([c[0] + 4 * c[3], c[1] + c[3] + 4 * c[4], c[2] + c[4]]) % Q


class Plan:
    """What the task fixes, and the counts of bits that follow for s members."""

    def __init__(t, number, samples, products, last, groups, s):
        t.number, t.samples, t.products, t.last, t.groups, t.s, t.hashed = number, samples, products, last, groups, s, number > 3
        (t.cap, t.m, _, (t.nz, t.g), t.y, t.pm), (t.cut, t.zb, t.beta) = ring.CLASSES[number], MORE[number]
        t.sb, t.qb, t.cb, t.yb, t.h = 132 - t.cut, (s - 1).bit_length(), bt(s) - 43, s.bit_length(), 8 + 10 * groups
        assert N * samples <= t.cap and 2 * len(products) <= 5 * samples

    def own(t, count, r): return list(range(r, count, t.s))

    def sums(t, sent):
        """The common bytes on the samples of all members, and the quotients by rank."""
        su, at = sum(unpack(x, t.sb, N * t.samples) for x in sent), N * t.last
        qu = (su >> t.sb).reshape(-1, N)
        return pack(su[:at] % 2**t.sb, t.sb) + pack(su[at:], t.sb + t.qb), [pack(qu[t.own(t.last, r)], t.qb) for r in range(t.s)]

    def carries(t, sent):
        """The slots of Q cy by product, and the carries by rank."""
        C = sum(unpack(x, t.cb, N * len(t.products)) for x in sent)
        cy = ((2 * C + t.s + 2**t.cb) >> t.cb + 1).reshape(-1, N)
        return slots(Q * cy % P).reshape(-1, N), [pack(cy[t.own(len(t.products), r)], t.yb) for r in range(t.s)]


class Classed(Vectors):
    def __init__(v, name, number, sid, count, rank):
        v.a, v.rank = np.array([draw(V("vector", name, bytes([number]), sid, le(j, 2)), N * rank, Q).reshape(N, rank).T for j in range(count)]), rank


@cache
def tested_matrix(number, seed, n):
    G = ring.matrix(number, seed, n).astype(np.int64)
    assert ring.k2(number, G.dot(G.T).astype(object))
    return G


class Session(sessions.Session):
    reach, classed = 2**111, cache(Classed)

    def __init__(p, memory, members, plan, sid, secret):
        p.plan = plan
        super().__init__(memory, members, None, plan.groups, sid, secret)
        p.h = plan.h

    def vectors(p): return Session.classed(p.m.name, p.plan.number, p.sid, p.plan.samples, p.m.form.rank)
    def places(p, j, h): return list(range(p.plan.m)) + [p.plan.m + p.h * [x for x in p.S if x != j].index(h) + x for x in range(p.h)]

    def upload(p, dg):
        """The samples, the listed samples of y and the framed messages by partner."""
        t, zero = p.plan, lambda name, count: dict(zip(p.S, p.pairs.zero("glaze-levers/" + name, p.s * count, p.sid).reshape(p.s, -1)))
        p.ax = p.lam[p.i] * p.a.times(p.hat[:p.keyed]) % Q
        nz = np.concatenate([p.d.chain("nz", j, t.nz, N) for j in range(t.samples)])
        sa = (p.ax + nz + p.pairs.zero("glaze-lasting/sample", p.n, p.sid)) % Q
        p.ph, p.y = nz - (sa % 2**t.cut - 2 ** (t.cut - 1)), p.d.chain("y", 0, t.y, t.m)
        Y = [near(p.d.chain("g", g, t.g, 5), 0) for g in range(t.groups)]
        p.first, p.second, p.zeta = zero("early-first", 3), zero("early-second", 3), {h: x.reshape(-1, 2, 5) for h, x in zero("toward", 10 * t.groups).items()}
        own = lambda places, w, k: samples.commit(Q, p.bracket(p.i, places, p.m.os), w % Q, p.d.chain("er", k, samples.ERROR, len(places)))
        top, rs = own(range(t.m), p.y, 0)
        listed, p.val, p.tags, out = pack(top, 148), {}, {}, {}
        for h in p.o:
            fresh = np.concatenate([p.first[h], p.second[h], p.d.mod("cm", h, 2, Q)] + [x for g in range(t.groups) for x in (Y[g] + p.zeta[h][g, 0], p.zeta[h][g, 1])])
            places = p.places(p.i, h)
            more, rest = own(places[t.m:], fresh, 1 + h)
            dithers = np.array([p.d.chain("dt", 20 * h + c, samples.DITHER, len(places)) for c in range(20)])
            counters, p.tags[h] = samples.tagged(Q, p.bracket(p.i, places, p.toward[h].long) + dithers, np.append(rs, rest))
            p.val[h] = np.append(p.y, fresh) % Q
            m = p.hand(h, 1, S("upload", dg, listed).read(64), pack(more, 148) + samples.unary(counters))
            out[h] = le(len(m), 2) + m
        return pack(sa >> t.cut, t.sb), listed, out

    def uploaded(p, dg, sums, quotients, listed, framed):
        """listed and framed go by sender."""
        t, own, at = p.plan, p.plan.own(p.plan.last, p.place), 32 * p.plan.sb * p.plan.last
        su, qu = np.append(unpack(sums[:at], t.sb, N * t.last), unpack(sums[at:], t.sb + t.qb, p.n - N * t.last)), unpack(quotients, t.qb, N * len(own))
        assert max(su) < p.s << t.sb and max(qu, default=0) < p.s
        p.ph.reshape(-1, N)[own] -= 10239 * qu.reshape(-1, N)
        p.slots, p.ct = slots(p.ph), (su * 2**t.cut + p.s * 2 ** (t.cut - 1)) % Q
        p.rest, p.keys, size = (p.ct - p.ax - p.ph) % Q, {}, (37 * p.h + 1) // 2
        for j in p.o:
            m = p.handed(j, 1, S("upload", dg, listed[j]).read(64), framed[j][2:])
            counters = [len(x) for x in format(num(m[size:]), "b").zfill(8 * len(m[size:]))[::-1].split("0")[:20 * -(-(t.m + p.h) // 28)]]
            assert samples.unary(counters) == m[size:]
            top = np.append(unpack(listed[j], 148, t.m), unpack(m[:size], 148, p.h))
            p.keys[j] = samples.keyed(Q, p.on[j].digits, p.bracket(j, p.places(j, p.i), p.on[j].long), top, counters)

    def project(p, seed):
        p.G = tested_matrix(p.plan.number, seed, p.n)
        p.z = p.y + p.G.dot(p.ph)
        return pack(p.z + 2 ** (p.plan.zb - 1), p.plan.zb)

    def projected(p, sent):
        """The common part of the reply, after K3."""
        each = [unpack(m, p.plan.zb, p.plan.m) for m in sent]
        p.Z = sum(each) - p.s * 2 ** (p.plan.zb - 1)
        assert (p.Z - p.z).dot(p.Z - p.z) <= (p.s - 1) * p.plan.beta
        return summed(each, p.plan.zb)

    def early(p, ts, dg):
        """The messages of step 5 by partner."""
        m, s = p.plan.m, cshake("glaze-levers/early", dg)
        p.chi, p.eta = draw(s, 3 * m, Q).reshape(3, m), draw(s, 3, Q)
        p.lanes = draw(cshake("glaze-levers/early-columns", ts), 2 * (m + p.h), Q).reshape(2, -1)
        p.lanes[:, m + 6:m + 8] = np.eye(2, dtype=int)
        p.g = p.chi.dot(p.G) % Q
        p.W, out = -np.array([p.a.adjoint(x) for x in p.g]), {}
        for h in p.o:
            first = pack(np.append((p.masked(p.val[h]) - p.g.dot(p.ax)) % Q, p.lanes.dot(p.val[h]) % Q), 132)
            out[h] = p.hand(h, 5, dg, first + p.sums(dg, p.i, h, first, p.over(p.i, p.tags[h], p.toward[h])))
        return out

    def masked(p, x): return p.chi.dot(x[:p.plan.m]) + x[p.plan.m:p.plan.m + 3] + cubic(p.eta, x[p.plan.m + 3:p.plan.m + 6])
    def over(p, j, table, end): return np.append(table.dot(p.lanes.T).reshape(-1), p.masked(join(table)) + p.lam[j] * p.W.dot(end.joined)) % Q

    def tested(p, dg, sent):
        """The digit tests and K4 on the messages by sender."""
        total = 0
        for j in p.o:
            m, end = p.handed(j, 5, dg, sent[j]), p.on[j]
            x = unpack(m[:83], 132, 5)
            less = np.append(np.outer(end.digits, x[3:]).reshape(-1), join(end.digits) * x[:3])
            assert m[83:] == p.sums(dg, j, p.i, m[:83], (p.over(j, p.keys[j], end) - less) % Q)
            total += x[:3]
        assert not any((total + p.first[p.i] + cubic(p.eta, p.second[p.i]) - p.chi.dot(p.Z - p.z) + p.g.dot(p.rest)) % Q)

    def multiply(p, dg):
        """The top bits of all products."""
        ct, ph, ax = (values(x.reshape(-1, N) % Q) for x in (p.ct, p.ph, p.ax))
        quad, own, X, ps = ring.products(p.a.a, p.hat[p.keyed:], p.plan.products).reshape(-1, N), p.slots.reshape(-1, N), [], []
        for e, (a, b) in enumerate(p.plan.products):
            pm = p.d.chain("pm", e, p.plan.pm, N)
            x = coefficients((p.lam[p.i] * quad[e] - ct[a] * ax[b] - ct[b] * ax[a] - ph[a] * ph[b] + ct[a] * ct[b] * (p.place == 0)) % Q)
            X.append((x + pm + p.pairs.zero("glaze-levers/product", N, le(e, 2), dg)) % Q)
            ps.append(slots((X[e] - pm) % P) + own[a] * own[b])
        p.ps = np.array(ps) % P
        return pack((np.array(X) << p.plan.cb) // Q, p.plan.cb)

    def multiplied(p, carries):
        own = p.plan.own(len(p.plan.products), p.place)
        cy = unpack(carries, p.plan.yb, N * len(own))
        assert max(cy, default=0) <= p.s
        p.ps[own] = (p.ps[own] - slots(Q * cy % P).reshape(-1, N)) % P

    def lifted(p, x):
        at = p.plan.m + 8 + 10 * p.group
        return x[at:at + 5] + times(p.beta, x[at + 5:at + 10])
