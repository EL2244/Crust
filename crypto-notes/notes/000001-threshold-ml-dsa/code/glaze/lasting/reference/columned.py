"""Section 6 of specs/glaze-lasting.md on the bytes of its messages: the session on rows and Check, at one party."""
import os
import sys
from types import SimpleNamespace as Named

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(HERE + "/../../lasting-samples/reference")
import sessions
from sessions import *
from columns import EXTEND, TOTAL, Deal, children, complete, encode, hash_sums, sums


def dealt(rank, depth, t, keys, seed):
    """The stores of the dealer of the tests by party. keys holds the N keys of each party."""
    d = Deal(rank, depth, t, len(keys), bytes(32), seed)
    end = lambda j, h: Named(**d.of[j, h], fields=d.sid + bytes([j, h, 0]))
    others = lambda i: [j for j in range(d.n) if j != i]
    return [Named(member=Named(party=i, keys=keys[i]), form=Named(rank=rank, depth=depth, bytes=bytes([255, rank, depth])), name=d.name, share=d.share[i], rows=d.rows[i],
                  proves={h: end(i, h) for h in others(i)}, verifies={j: end(j, i) for j in others(i)}) for i in range(d.n)]


def held(end, c, depth):
    """The leaves of tree c that follow from the path, with None at the digit."""
    level = [None]
    for l in range(1, depth + 1):
        level = children(end.fields, c, l - 1, level)
        level[(end.digits[c] >> depth - l) ^ 1] = end.paths[depth * c + l - 1]
    return level


class Session(sessions.Session):
    def __init__(p, memory, members, opened, groups, sid, secret, lanes):
        super().__init__(memory, members, opened, groups, sid, secret)
        p.l, p.rho = lanes, -(-(48 + 2 * lanes * groups) // 12)
        p.count = p.rho + 1 + 2 * groups

    def label(p, j, h): return "session-leaf", p.m.name + p.sid + bytes([j, h])

    def upload(p, dg):
        p.ax = p.lam[p.i] * p.a.times(p.hat[:p.keyed]) % Q
        sent, p.y = p.sampled(p.pairs.zero("glaze-lasting/sample", p.n, p.sid)), p.d.chain("y", 0, CHAINS["y"], 48)
        p.Y = [near(p.d.chain("g", g, CHAINS["g"], p.l), 0) for g in range(p.groups)]
        pads = dict(zip(p.S, p.pairs.zero("glaze-lasting/toward", p.s * (1 + 2 * p.l * p.groups), p.sid).reshape(p.s, -1)))
        p.pe, p.zeta = {h: x[0] for h, x in pads.items()}, {h: x[1:].reshape(p.groups, 2, p.l) for h, x in pads.items()}
        p.val, p.tags, out = {}, {}, {}
        for h in p.o:
            u, p.tags[h] = (np.array(x).T for x in zip(*[sums(p.label(p.i, h), c, p.m.form.depth, v, p.count) for c, v in enumerate(p.toward[h].leaves)]))
            fresh = np.concatenate([p.y] + [x for g in range(p.groups) for x in (p.Y[g] + p.zeta[h][g, 0], p.zeta[h][g, 1])])
            new = np.vstack([encode(fresh), complete(u[p.rho, :22], p.pe[h])])
            p.val[h], gaps = np.vstack([new, u[p.rho + 1:]]), (new - u[:p.rho + 1]) % Q
            out[h] = p.hand(h, 1, dg, pack(np.append(gaps[:p.rho], gaps[p.rho, 22:]), 132))
        return sent, b"", out

    def uploaded(p, dg, total, listed, handed):
        assert max(total) < p.s * 2**75
        p.ct = p.read(total)
        p.rest, p.keys = (p.ct - p.ax - p.ph) % Q, {}
        for j in p.o:
            gaps, end = unpack(p.handed(j, 1, dg, handed[j]), 132, 31 * p.rho + 9), p.on[j]
            p.keys[j] = np.array([sums(p.label(j, p.i), c, p.m.form.depth, held(end, c, p.m.form.depth), p.count, end.digits[c]) for c in range(31)]).T
            p.keys[j][:p.rho + 1] += end.digits * np.insert(gaps, [31 * p.rho] * 22, 0).reshape(-1, 31)

    def early(p, total, dg):
        p.chi = draw(cshake("glaze-lasting/early", toss(p.sid, 2, total, 0, 0).read(64)), 48, Q)
        p.g = p.chi.dot(p.G) % Q
        p.W, p.Wy = encode(-p.a.adjoint(p.g)), encode(p.chi)
        one = lambda h: pack(p.first(p.i, p.m.rows, p.val[h])[:23], 132) + hash_sums(dg, p.i, h, [p.first(p.i, p.toward[h].tags, p.tags[h])])
        return {h: p.hand(h, 5, dg, one(h)) for h in p.o}

    def first(p, j, lasting, fresh): return (p.lam[j] * (p.W * lasting).sum(0) + (p.Wy * fresh[:4]).sum(0) + fresh[p.rho]) % Q

    def tested(p, dg, sent):
        total, p.fifth = 0, (dg, sent)
        for j in p.o:
            m, end = p.handed(j, 5, dg, sent[j]), p.on[j]
            R = unpack(m[:-64], 132, 23)
            assert m[-64:] == hash_sums(dg, j, p.i, [(end.digits * EXTEND.dot(R) - p.first(j, end.keys, p.keys[j])) % Q])
            total += TOTAL.dot(R)
        assert (total + p.pe[p.i] - p.chi.dot(p.Z - p.z) + p.g.dot(p.rest)) % Q == 0

    def times(p, x):
        """beta times x modulo X^l - X - 4."""
        out = list(np.convolve(p.beta, x))
        for e in range(2 * p.l - 2, p.l - 1, -1):
            out[e - p.l + 1] += out[e]
            out[e - p.l] += 4 * out[e]
        return obj(out[:p.l]) % Q

    def check(p, group, claims, vw):
        p.cx = H("check", vw, bytes([group]), b"".join(le(len(t), 2) + b"".join(le(x, 2) + le(f, 6) for x, f in t) + le(v, 6) for t, v in claims)).read(64)
        s = cshake("glaze-lasting/lanes", p.cx)
        chi, p.w, p.group = draw(s, p.l * len(claims), P).reshape(p.l, -1), np.zeros((p.l, p.n), object), group
        for column, (terms, _) in zip(chi.T, claims):
            for slot, factor in terms:
                p.w[:, slot] += column * factor
        p.t, p.beta, p.phi = chi.dot(obj(v for _, v in claims)) % P, draw(s, p.l, Q), np.array([phi(x % P) for x in p.w])
        at, unit, p.cover = 48 + 2 * p.l * group, np.eye(p.l, dtype=int).astype(object), p.rho + 1 + 2 * group
        p.Wl = [encode(-p.a.adjoint(x % Q)) for x in p.phi]
        p.Wf = [encode(np.concatenate([obj([0] * at), unit[l], obj(p.times(e)[l] for e in unit), obj([0] * (12 * p.rho - at - 2 * p.l))])) for l in range(p.l)]
        out = {}
        for h in p.o:
            omega = (p.Y[group] + p.zeta[h][group, 0] + p.times(p.zeta[h][group, 1]) - p.phi.dot(p.ax)) % Q
            covers = np.array([complete(p.val[h][p.cover + e, :22], 0) for e in (0, 1)])
            first = np.append(omega, ((covers - p.val[h][p.cover:p.cover + 2]) % Q)[:, 22:])
            xi = p.second(p.i, h, first)
            R, tags = (covers + xi.dot(p.over(p.i, p.m.rows, p.val[h]))) % Q, (p.tags[h][p.cover:p.cover + 2] + xi.dot(p.over(p.i, p.toward[h].tags, p.tags[h]))) % Q
            out[h] = p.hand(h, 12, p.cx, pack(np.append(first, R[:, :22]), 132) + hash_sums(p.cx, p.i, h, tags))
        return out

    def second(p, j, h, first): return draw(H("second", p.cx, bytes([j, h]), pack(first, 132)), 2 * p.l, Q).reshape(2, p.l)
    def over(p, j, lasting, fresh): return np.array([p.lam[j] * (a * lasting).sum(0) + (b * fresh[:p.rho]).sum(0) for a, b in zip(p.Wl, p.Wf)]) % Q

    def accept(p, sent):
        p.twelfth = p.cx, sent
        lw = p.zeta[p.i][p.group, 0] + p.times(p.zeta[p.i][p.group, 1]) + p.phi.dot(p.rest)
        for j in p.o:
            m, end = p.handed(j, 12, p.cx, sent[j]), p.on[j]
            x = unpack(m[:-64], 132, p.l + 62)
            first, R = x[:p.l + 18], x[p.l + 18:].reshape(2, 22)
            xi, gaps = p.second(j, p.i, first), np.hstack([np.zeros((2, 22), object), first[p.l:].reshape(2, 9)])
            keys = p.keys[j][p.cover:p.cover + 2] + end.digits * gaps + xi.dot(p.over(j, end.keys, p.keys[j]))
            assert m[-64:] == hash_sums(p.cx, j, p.i, [(end.digits * complete(R[e], xi[e].dot(first[:p.l])) - keys[e]) % Q for e in (0, 1)])
            lw = lw + first[:p.l]
        lw = cen(lw, Q)
        assert max(abs(lw)) <= len(p.o) * 2**114 and not any((lw + p.w.dot(p.slots) - p.t) % P)
