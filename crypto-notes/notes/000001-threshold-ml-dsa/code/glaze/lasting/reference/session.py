"""Section 6: the session and Check. Each party also runs its tests on the honest messages."""
import json

from columns import *

n, GROUPS, OPENED = 512, 2, np.arange(512) % 3 == 0


class Party:
    def __init__(p, deal, i, S, lanes, sid, secret):
        p.deal, p.i, p.S, p.l, p.sid, p.o, p.place = deal, i, S, lanes, sid, [j for j in S if j != i], S.index(i)
        p.key, p.d, p.lam = {j: H("pair", deal.pair(i, j)).read(32) for j in p.o}, Draws(secret, sid), dict(zip(S, basis([j + 1 for j in S], 0)))
        p.rho, p.a, p.hat = -(-(48 + 2 * lanes * GROUPS) // 12), Vectors(deal.name, sid, n // N, deal.rank), values(deal.share[i])

    def zero(p, label, count, *parts): return sum((1 if p.i < j else -1) * draw(K(p.key[j], "glaze-lasting/" + label, min(p.i, j), max(p.i, j), *parts), count, Q) for j in p.o) % Q
    def hand(p, h, step, context, m): return m + K(p.key[h], "glaze-lasting/tag", p.i, h, bytes([step]), context, m).read(32)
    def label(p, j, h): return "session-leaf", p.deal.name + p.sid + bytes([j, h])
    def each(p, name, chain): return np.concatenate([p.d.chain(name, j, CHAINS[chain], N) for j in range(n // N)])

    def upload(p, dg):
        p.ax, nz = p.lam[p.i] * coefficients(p.a.inner(p.hat[:N * p.deal.rank])) % Q, p.each("nz", "nz")
        sa = (p.ax + nz + p.zero("sample", n, p.sid)) % Q
        p.ph, p.y = nz - (sa % 2**57 - 2**56), p.d.chain("y", 0, CHAINS["y"], 48)
        p.slots, p.Y = slots(p.ph), [near(p.d.chain("g", g, CHAINS["g"], p.l), 0) for g in range(GROUPS)]
        pads = dict(zip(p.S, p.zero("toward", len(p.S) * (1 + 2 * p.l * GROUPS), p.sid).reshape(len(p.S), -1)))
        p.pe, p.zeta = {h: x[0] for h, x in pads.items()}, {h: x[1:].reshape(GROUPS, 2, p.l) for h, x in pads.items()}
        p.val, p.tags, p.sent, out = {}, {}, {}, b""
        for h in p.o:
            u, tags = (np.array(x).T for x in zip(*[sums(p.label(p.i, h), c, p.deal.depth, v, p.rho + 1 + 2 * GROUPS) for c, v in enumerate(p.deal.of[p.i, h]["leaves"])]))
            new = np.vstack([encode(np.concatenate([p.y] + [x for g in range(GROUPS) for x in (p.Y[g] + p.zeta[h][g, 0], p.zeta[h][g, 1])])), complete(u[p.rho, :22], p.pe[h])])
            p.sent[h], p.val[h], p.tags[h] = (new - u[:p.rho + 1]) % Q, np.vstack([new, u[p.rho + 1:]]), tags
            out += p.hand(h, 1, dg, pack(list(p.sent[h][:p.rho].flat) + list(p.sent[h][p.rho, 22:]), 132))
        return sa >> 57, out

    def uploaded(p, total, parties):
        p.ct = (total * 2**57 + len(p.S) * 2**56) % Q
        p.rest, p.keys = (p.ct - p.ax - p.ph) % Q, {}
        for j in p.o:
            v = p.deal.of[j, p.i]
            held = [[None if x == e else y for x, y in enumerate(leaves)] for leaves, e in zip(v["leaves"], v["digits"])]
            p.keys[j] = np.array([sums(p.label(j, p.i), c, p.deal.depth, x, p.rho + 1 + 2 * GROUPS, v["digits"][c]) for c, x in enumerate(held)]).T
            p.keys[j][:p.rho + 1] += v["digits"] * parties[j].sent[p.i]

    def early(p, G, chi, dg):
        p.g = chi.dot(G) % Q
        p.W, p.Wy, p.R, out = encode(-p.a.adjoint(p.g)), encode(chi), {}, b""
        for h in p.o:
            over = lambda lasting, fresh: (p.lam[p.i] * (p.W * lasting).sum(0) + (p.Wy * fresh[:4]).sum(0) + fresh[p.rho]) % Q
            p.R[h] = over(p.deal.rows[p.i], p.val[h])[:23], hash_sums(dg, p.i, h, [over(p.deal.of[p.i, h]["tags"], p.tags[h])])
            out += p.hand(h, 5, dg, pack(p.R[h][0], 132) + p.R[h][1])
        return out

    def multiply(p, parties, chi, z, dg):
        for j in p.o:
            (R, sent), v = parties[j].R[p.i], p.deal.of[j, p.i]
            keys = p.lam[j] * (p.W * v["keys"]).sum(0) + (p.Wy * p.keys[j][:4]).sum(0) + p.keys[j][p.rho]
            assert sent == hash_sums(dg, j, p.i, [(v["digits"] * EXTEND.dot(R) - keys) % Q])
        assert (sum(TOTAL.dot(parties[j].R[p.i][0]) for j in p.o) + p.pe[p.i] - chi.dot(z - p.z) + p.g.dot(p.rest)) % Q == 0
        hw, ct, ph = np.concatenate([p.d.mod("hm", j, N, P) for j in range(n // N)]) * ~OPENED, values(p.ct), values(p.ph % Q)
        x = coefficients((p.lam[p.i] * p.a.quadratic(p.hat[N * p.deal.rank:]) - 2 * ct * values(p.ax) - ph * ph + ct * ct * (p.place == 0)) % Q)
        p.squares = -N * hw % P
        return top_bits((x + near(p.each("pm", "pm"), from_slots(p.slots**2 % P) + unslot(hw)) + p.zero("product", n, dg)) % Q, bt(len(p.S)))

    def times(p, beta, x):
        out = [0] * (2 * p.l - 1)
        for a in range(p.l):
            for b in range(p.l):
                out[a + b] += beta[a] * x[b]
        for e in range(2 * p.l - 2, p.l - 1, -1):
            out[e - p.l + 1] += out[e]
            out[e - p.l] += 4 * out[e]
        return obj(out[:p.l]) % Q

    def check(p, group, claims, cx):
        s = cshake("glaze-lasting/lanes", cx)
        chi, p.w = draw(s, p.l * len(claims), P).reshape(p.l, -1), np.zeros((p.l, n), object)
        for column, (terms, _) in zip(chi.T, claims):
            for slot, factor in terms:
                p.w[:, slot] += column * factor
        p.t, p.beta, p.phi = chi.dot(obj(v for _, v in claims)) % P, draw(s, p.l, Q), np.array([phi(x % P) for x in p.w])
        p.Wl, unit, at, p.cover = [encode(-p.a.adjoint(x % Q)) for x in p.phi], np.eye(p.l, dtype=int).astype(object), 48 + 2 * p.l * group, p.rho + 1 + 2 * group
        p.Wf = [encode(np.concatenate([obj([0] * at), unit[l], obj(p.times(p.beta, e)[l] for e in unit), obj([0] * (12 * p.rho - at - 2 * p.l))])) for l in range(p.l)]
        p.m, out = {}, b""
        for h in p.o:
            omega = (p.Y[group] + p.zeta[h][group, 0] + p.times(p.beta, p.zeta[h][group, 1]) - p.phi.dot(p.ax)) % Q
            covers = np.array([complete(p.val[h][p.cover + e, :22], 0) for e in (0, 1)])
            first = np.concatenate([omega, ((covers - p.val[h][p.cover:p.cover + 2]) % Q)[:, 22:].reshape(-1)])
            xi = p.second(cx, p.i, h, first)
            R = (covers + xi.dot(p.over(p.i, p.deal.rows[p.i], p.val[h]))) % Q
            tags = (p.tags[h][p.cover:p.cover + 2] + xi.dot(p.over(p.i, p.deal.of[p.i, h]["tags"], p.tags[h]))) % Q
            p.m[h] = first, R[:, :22], hash_sums(cx, p.i, h, tags)
            out += p.hand(h, 12, cx, pack(list(first) + list(R[:, :22].flat), 132) + p.m[h][2])
        return out

    def second(p, cx, j, h, first): return draw(H("second", cx, bytes([j, h]), pack(first, 132)), 2 * p.l, Q).reshape(2, p.l)
    def over(p, j, lasting, fresh): return np.array([p.lam[j] * (a * lasting).sum(0) + (b * fresh[:p.rho]).sum(0) for a, b in zip(p.Wl, p.Wf)]) % Q

    def accept(p, parties, group, cx):
        lw = p.zeta[p.i][group, 0] + p.times(p.beta, p.zeta[p.i][group, 1]) + p.phi.dot(p.rest)
        for j in p.o:
            (first, R, sent), v = parties[j].m[p.i], p.deal.of[j, p.i]
            xi, gaps = p.second(cx, j, p.i, first), np.hstack([np.zeros((2, 22), object), first[p.l:].reshape(2, 9)])
            keys = p.keys[j][p.cover:p.cover + 2] + v["digits"] * gaps + xi.dot(p.over(j, v["keys"], p.keys[j]))
            assert sent == hash_sums(cx, j, p.i, [(v["digits"] * complete(R[e], xi[e].dot(first[:p.l])) - keys[e]) % Q for e in (0, 1)])
            lw = lw + first[:p.l]
        lw = cen(lw, Q)
        assert max(abs(lw)) <= len(p.o) * 2**114 and not any((lw + p.w.dot(p.slots) - p.t) % P)


def lines(given):
    deal = Deal(2, 3, 3, 5, b"\1" * 32, b"\2" * 32)
    for lanes in (5, 3):
        head = f"lanes {lanes}, "
        yield from ((x, v) for x, v in given.items() if x.startswith(head + "given"))
        S, get = json.loads(given[head + "given set"]), lambda x: bytes.fromhex(given[head + "given " + x])
        sid, dg, s = get("sid"), lambda r: get(f"digest after round {r}"), len(S)
        by = {j: Party(deal, j, S, lanes, sid, get(f"bytes of party {j}")) for j in S}
        all, row = list(by.values()), lambda parts: digest(b"".join(parts))
        samples, handed = zip(*[p.upload(dg(0)) for p in all])
        yield head + "samples", row(pack(x, 75) for x in samples)
        yield head + "differences", row(handed)
        G = matrix(sid, get("total of toss 1"), n)
        for p in all:
            p.uploaded(sum(samples), by)
            p.z = p.y + G.dot(p.ph)
        z = sum(p.z for p in all)
        assert k2(G) and min((s - 1) * 36 * 2**140 - (z - p.z).dot(z - p.z) for p in all) >= 0
        yield head + "z", row(pack(p.z + 2**72, 73) for p in all)
        chi = draw(cshake("glaze-lasting/early", toss(sid, 2, get("total of toss 2"), 0, 0).read(64)), 48, Q)
        yield head + "early test", row([p.early(G, chi, dg(4)) for p in all])
        sent = [p.multiply(by, chi, z, dg(4)) for p in all]
        yield head + "products", row(pack(x, bt(s)) for x in sent)
        back, a = decode(sum(sent) % 2 ** bt(s), bt(s)), sum(p.slots for p in all) % P
        for p in all:
            p.squares = (p.squares + back * (~OPENED & (np.arange(n) % s == p.place))) % P
        assert not any((back * OPENED + sum(p.squares for p in all) - a * a) % P)
        yield head + "shares of slots", row(pack(p.slots, 44) for p in all)
        yield head + "opened squares", digest(pack(back[OPENED], 44))
        yield head + "shares of squares", row(pack(p.squares, 44) for p in all)
        terms = [[((7 * i + 101 * j) % n, (i * j - 5) % P) for j in range(1 + i % 4)] for i in range(6)]
        claims = [(t, sum(f * a[x] for x, f in t) % P) for t in terms]
        cx = H("check", dg(6), bytes([1]), b"".join(le(len(t), 2) + b"".join(le(x, 2) + le(f, 6) for x, f in t) + le(v, 6) for t, v in claims)).read(64)
        yield head + "cx", cx.hex()
        yield head + "check", row([p.check(1, claims, cx) for p in all])
        for p in all:
            p.accept(by, 1, cx)
