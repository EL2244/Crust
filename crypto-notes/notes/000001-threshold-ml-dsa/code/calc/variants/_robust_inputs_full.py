"""The full size for tables_robust_inputs.py: the rings, noise, Pick and stock verifier of tables_robust_toy.py behind the calls of the small model.

Tables, u', kits and both checks are ideal and dealt as points. The run for u up to e_u, roots, the audit, Commit and all steps after the message run on points.
"""
from itertools import combinations

import numpy as np

import _robust_plays as T
from _inputs_kit import flow, plain

U, I, q, M17 = T.U, T.I, T.q, T.M17
MASK = dict(K=U(1), B=U(1), N=U(2 ** 64 - 1), R=M17)
raw = lambda n, *a: np.frombuffer(flow(n, *a), np.uint8)


class Full:
    def __init__(A, net, N, count):
        A.net, A.g, A.made, A.picks, A.one = net, T.group(N, int(net.rng.integers(99)), size=(count, 1)), {}, {}, [np.zeros(1, I)]
        A.N, A.f, A.T, A.kz, A.dz, A.R = N, A.g.f, A.g.T, A.g.kz, A.g.dz, A.g.R

    def enc(A, x): return x
    def same(A, x, y): return plain(x) == plain(y)
    def flat(A, x): return x
    def zero(A, x): return not any(y.any() for y in x)
    def size(A, x, n): return isinstance(x, list) and len(x) == n
    def add(A, ring, xs): return [np.bitwise_xor.reduce(np.array(t)) if ring in "KS" else sum(t) % (q if ring == "Z" else 2 ** 17) for t in zip(*xs)]
    def low(A, who): return [j - 1 for j in who]

    def at(A, ring, pts, x):
        g, who = A.g, list(pts)
        if ring == "C":
            return A.one
        if ring == "Z":
            w = T.qweights(who, [x])[0]
            return [(w[:, None] * np.array(t) % q).sum(0) % q for t in zip(*pts.values())]
        spot = lambda j: g.pt[j - 1] if j else g.sl[0]
        w = T.weights(np.array([spot(j) for j in who]), spot(x)[None], A.R.taps)
        return [(T.apply(w, np.ascontiguousarray(t).reshape(len(who), -1, A.R.w), A.R.taps)[0] & MASK[ring]).reshape(t[0].shape) for t in zip(*pts.values())]

    def value(A, ring, pts): return [x.ravel()[:2816].astype(I) for x in A.at(ring, pts, 0)] if ring == "R" else A.at(ring, pts, 0)
    def fits(A, ring, pts, deg):
        who = list(pts)
        return all(A.same(A.at(ring, {l: pts[l] for l in who[:deg + 1]}, j), pts[j]) for j in who[deg + 1:])

    def sets(A, ring, pts, deg, need):
        out = [list(pts)] * A.fits(ring, pts, deg)
        for who in combinations(pts, deg + 1) if not out else ():
            if not any(set(who) <= set(x) for x in out):
                at = [j for j in pts if j in who or A.same(A.at(ring, {l: pts[l] for l in who}, j), pts[j])]
                out += [at] * (len(at) >= need)
        return [x for x in out if len(x) >= need]

    def keygen(A): return A.g.K.pk, {j + 1: dict(s=[A.g.ps[j]], gam=[A.g.pgam[j]], turns=[t[j] for t in A.g.turn]) for j in range(A.N)}
    def turn(A, b, i): return b["L"]

    def box(A, b):
        """The ideal outputs of a batch."""
        if b["rid"] not in A.made:
            if b["kind"] == "kits":
                A.g.kits = []
                A.g.make_kits()
            A.made[b["rid"]] = A.g.kits if b["kind"] == "kits" else A.g.outputs(A.low(b["L"]))
        return A.made[b["rid"]]

    def deal(A, p, b): return {}
    def slices(A, b, lists): return dict.fromkeys(b["L"], {})
    def places(A, b): return 0

    def take(A, p, b, slices):
        x, j = A.box(b), p.j - 1
        b["w"] = {("mus", 0): A.one, ("mu2", 0): A.one}
        if b["kind"] == "kits":
            b["kits"] = [dict(lane=k.lane, rho=k.prho[j], cover=k.b1[j], cells=k.cells[j]) for k in x]
        else:
            b["w"]["a", 0] = [x.pa[j]]
            b["own points"] = [dict(x=[a.px[0][j], a.px[1][j]], mu=[a.pmu[j]], r=a.pr[j], u=a.pu[j], coin=[a.coin.pts[j]], blind=list(a.blind[j]), short=[a.short[j]]) for a in x.items]

    def mulist(A, p, b): return [sum((x["mu"][0] * (raw(4 * len(x["mu"][0]), b["g"], a).view(np.uint32) % q) % q).sum() for a, x in enumerate(b["own points"])) % q + np.zeros(1, I)]
    def blind(A, p, b): return A.one
    def bare(A, b, a): return {k: b["own points"][a][k] for k in ("x", "mu")}
    def members(A, b, a): return [j + 1 for j in A.box(b).items[a].R[1]]
    def commit(A, j, b, a, pts, seed, term): return A.g.commit(A.box(b), A.box(b).items[a], j - 1, b["gn"], seed, {l - 1: k for l, k in term.items()}, pts["x"], pts["mu"][0])[0] if term else []
    def diff(A, p, b): return [(p.key(b)["s"][0] - b["w"]["a", 0][0]) & M17]

    def round2(A, p, b, who):
        g, j, low, out = A.g, p.j - 1, A.low(who), []
        for a in b["live"]:
            x = b["own points"][a]
            pad = sum((1 if p.j < l else -1) * raw(1024, b["sub"]["x"][l], "e_u", b["g"], a).view(np.uint32).astype(I) for l in who if l != p.j)
            out.append((T.star17(np.r_[g.shares(j, low, x["x"][0], b["kap"], 1280), g.shares(j, low, x["x"][1], b["kap"], 1536)], b["e"][0]) - g.shares(j, low, x["r"], b["kap"], 256, False) + pad) % 2 ** 17)
        return out

    def round3(A, p, b, g, rows): return A.one
    def attempt(A, b, a, eu): return dict(b["own points"][a], u=(b["own points"][a]["u"] + A.g.fill(eu, A.R.w)) & M17, x=None, r=None)
    def kit(A, b, a): return b["kits"][a]

    def commitment(A, b, a, sent):
        g, R = A.g, A.box(b).items[a].R
        e, J = sum(sent[j + 1][0] for j in R[0]) % q, sum(sent[j + 1][-1] for j in R[1])
        return e, T.rd(((q * (2 * (J % 2 ** g.r) + len(R[1])) + 2 ** g.r >> g.r + 1) + g.K.A.times(e)) % q)

    # ---- after the message
    def mu(A, pk, msg): return T.message_representative(pk, msg)
    def star(A, x): return len(x) == 1 and x[0].shape == (A.g.B,) and (A.g.pack(A.g.unpack(x[0])) == x[0]).all()

    def pick(A, pk, mu, w, star, d1):
        at = flow(64, "shift", star, d1)
        if at not in A.picks:
            A.picks[at] = x = A.g.K.pick(mu, w, at)
            A.picks[x and x[2]] = x
        return A.picks[at] and (A.picks[at][2], A.picks[at][0].tobytes())

    def c(A, ct):
        c = T.sample_in_ball(ct)
        full = np.correlate(c, c, "full")[255:]
        return c, np.r_[full[:1], 2 * (full[1:128] - full[:128:-1])]

    def key(A, own, *label): return [A.g.pack(A.g.unpack(raw(A.g.B, own, label)))]
    def wrap(A, ring, x, key, *label, sign=1):
        s = raw(8 * len(x[0]), key, label).view(U)
        return [x[0] ^ s] if ring == "N" else [(x[0] + sign * (s % U(q)).astype(I)) % q]

    def number(A, att, kit, key, c):
        R, g = A.R, A.g
        fu, fg = (g.fill(c[0] % 2 ** 17, R.w) @ g.dual) * U(2 ** 47), R.one[None] * (c[1].astype(U) * U(T.G64))[:, None]
        return [T.scale(fu, att["u"], R.taps).sum(0) + T.scale(fg, key["gam"][0], R.taps).sum(0) + T.mul(R.theta[kit["lane"]], kit["rho"], R.taps) + kit["cover"]]

    def response(A, att, turns, c):
        z = 0
        for e in np.flatnonzero(c[0]):
            y = np.roll(turns[e % A.kz].reshape(5, -1), e // A.kz, 1)
            y[:, :e // A.kz] *= -1
            z = z + c[0][e] * y.ravel()
        return [(att["mu"][0] + z) % q]

    def trace(A, P): return int(P[0][0] @ A.R.tr)
    def cell(A, kit, P): return [kit["cells"][T.first(A.trace(P))]]
    def bit(A, b): return [A.g.plain(b)]
    def W(A, S, j): return A.g.over(A.low(S), True, True)[0, S.index(j)]
    def pads(A, sub, n, *label): return A.g.pack(np.array([A.g.unpack(x) for x in np.bitwise_xor.reduce([raw(n * A.g.B, k, label) for k in sub.values()]).reshape(n, -1)]))
    def m1(A, j, S, coin, sub, *label): return [A.g.pack(A.g.by(A.W(S, j), coin[0])) ^ A.pads(sub, 1, *label)[0]]
    def gap(A, coin, star): return 0, coin[0] + A.g.unpack(star[0])
    def miss(A, b): return 1, b[0] + A.g.plain(1)

    def sums(A, j, S, blind, gap, key, sub, *label):
        g, w = A.g, A.W(S, j)
        t = g.by(T.mul(w, gap[1], A.R.taps), np.array(blind)) if gap[0] else np.array([A.R.dot(x[None], g.by(w, gap[1])[None], 1) for x in blind])
        t = g.pack(t) ^ A.pads(sub, len(S), *label)
        return [[x ^ key[0] if l == j else x] for l, x in zip(S, t)]

    def refusal(A, j, S, short, b, sub, *label): return [(A.g.pack(A.g.by(T.mul(A.W(S, j), b[0], A.R.taps), short[0])) ^ A.pads(sub, 1, *label)[0])[:16]]
    def link(A, x, key, d, sign=1): return [x[0] ^ raw(16, key, "link", d)]
    def poly(A, ring, S, pts): return [A.at(ring, dict(list(pts.items())[:A.f + 1]), x) for x in [0] + list(S)[:A.f]]
    def on(A, ring, S, P, j): return A.at(ring, dict(zip([0] + list(S), P)), j)
    def rows(A, ring, P): return all(len(x) == 1 and x[0].shape == (A.R.w,) for x in P)

    def finish(A, pk, msg, mu, w, e, pick, Z):
        x, who = A.picks[pick[0]], sorted(Z)
        return A.g.K.finish(msg, T.centre(A.g.slots({j - 1: Z[j][0] for j in who}, A.low(who)) + e, q) + x[0], *x[1:4])
