"""Frazil for large groups with a coin of two halves (proofs/seed-engine-large-adaptive.md, option (Q2): the rows of Table 4 on B11, C1 to C6 and the pads of C9, and the moves on keepers and on bodies in section 7), at full size under a stock verifier.

Run:  python3 code/calc/variants/large_pair_coin_inputs.py   (about five minutes)

Five of seven holders sign, and two may fall. List, Number and Release run on messages, with pads, keys, wraps, MACs, locks, bodies and marks, and the tests of
proofs/frazil-large.md stay in each run. Ideal parts: pair keys are dealt, and so are the points of the key, of attempts with their Commit, of kits and of coins.
Floats stand for exact Gaussians, and SHAKE256 for F and Hash. A chain has three positions and sends all bodies in one round. Points lie in GF(32), so K has 260 bits,
and an element takes 33 bytes, four bits of which are spare. The coordinator reads messages and the history of fallen parties, which go on with the honest code
but skip the tests on coin and number. It may start new lists, each on a new approval. Only the judges read dealt values.
Each play of TABLE fails under all rules and works with the rules of its row dropped, and no play of IDLE works.
"""
from pathlib import Path

from _moulin_tables import *

exec((Path(__file__).resolve().parent / "tables_large_toy.py").read_text().split("\ndef sign(")[0])
from _inputs_kit import Net, Party, Refused, controls, step      # noqa: E402

RINGS, M, f, T, tally = {(5, 3): Ring(5, 3)}, 7, 2, 5, dict(lists=0, signed=0, odd=0)
LISTS = 8      # a move that ends in a signature may start this many lists, since an attempt passes about three times in five
picks = {}


class Role(Party):
    """What each role forms from public values. g serves for the arithmetic of rings only."""

    def __init__(s, net, name, g, kid, pub): super().__init__(net, name); s.g, s.kid, s.pub = g, kid, pub
    def on(s, rule): s.net.met.add(rule); return rule not in s.net.drop
    def times(s, x, y): return s.g.R.dot(x[None], y[None], 1)
    def d1(s, S, mu, coin, pos): return H("list", s.kid, S, mu, coin, len(pos), *[H(a, w, k) for a, w, k in pos])

    def chi(s, d1, star):
        read = [d1 * s.on("chi reads d1"), star[0].tobytes() * s.on("chi reads the first half"), star[1].tobytes() * s.on("chi reads the second half")]
        x = s.g.unpack(raw(s.g.B, *(["mix"] + read if s.on("label of chi") else ["shift", np.frombuffer(read[1] + read[2], B8), read[0], 0])))
        if not s.on("chi on all of K"): x[1:] = 0
        return x

    def pick(s, d1, star, mu, w, i):
        seed = H("shift", star if s.on("shift reads both") else star[0], d1, i)
        if (seed, mu) not in picks:
            p, b = s.pub.pick(mu, w, seed), np.frombuffer(hashlib.shake_256(seed).digest(2000), B8)
            picks[seed, mu] = p and p + (p[0] - ((b[b < 252][:1280] % 9).astype(I) - 4),)      # the last entry is the offset, which is the public part of z less the shift
            assert p is None or abs(picks[seed, mu][5]).sum() == 2
        return picks[seed, mu]

    def macs_of(s, S): return S if s.on("MACs of all signers") else S[:f + 1]
    def d2(s, d1, star, ps): return H("number", d1, star if s.on("d2 reads both") else star[0], *[p[2] for p in ps], *[p[5] for p in ps])


class Signer(Role):
    def __init__(s, net, j, g, kid, pub, key, chain):
        super().__init__(net, j, g, kid, pub); s.j, s.key, s.chain, s.items, s.lists, s.ok, s.past = j, key, chain, {}, {}, set(), {}

    def approve(s, S, msg): s.ok.add((tuple(S), msg))
    def hold(s, kind, name, item): s.items[name] = dict(item, kind=kind)
    def cut(s, x): return x if s.on("pads on all of K") else x * (np.arange(len(x)) % s.g.B < 32)      # without the rule a pad has 32 bytes for each element
    def pads(s, S, n, *label): return s.cut(xor([stream(s.key["pair"][l], label + (s.kid, min(s.j, l), max(s.j, l)), n) for l in S if l != s.j]))
    def own(s, use, d, i): return stream(s.key["own"], ("key", use, s.kid, d, i, s.j), s.g.B)
    def mac(s, j, v, d, pts): return raw(32, s.key["pair"][j if v == s.j else v], "number", s.kid, d, j, v, pts)

    def terms(s, st, use, i, values):
        out, last = s.g.pack(values) ^ s.pads(st["S"], s.g.B * T, use, st["d"], i).reshape(T, s.g.B), st["S"][f]
        if use != "wrap" and not s.on("pads with the last keeper"): out ^= s.pads(st["S"] if s.j == last else [last], s.g.B * T, use, st["d"], i).reshape(T, s.g.B)
        out[st["S"].index(s.j)] ^= s.own(use, st["d"], i)
        return out

    def open(s, name, at):
        st = s.lists.pop(name, None)      # a refusal closes the list
        if st is None or st["at"] != at: raise Refused("order")
        return st

    @step("S", "msg", "pos", "coin", "half?")
    def list(s, S, msg, pos, coin, half=None):
        names, kinds = [x for p in pos for x in p] + [coin] * s.chain, ["attempt", "kit"] * len(pos) + ["coin"] * s.chain
        if not (S == sorted(set(S)) and len(S) == T and s.j in S and (tuple(S), msg) in s.ok and 1 <= len(pos) <= (3 if s.chain else 1) and (s.chain or coin == pos[0][0])): raise Refused("request")
        if len(set(names)) < len(names) or any(s.items.get(x, {}).get("kind") != k for x, k in zip(names, kinds)): raise Refused("items")
        got = {x: s.items.pop(x) for x in names}; s.ok.discard((tuple(S), msg))
        pts, mu = got[coin]["coin"].copy(), message_representative(s.key["pk"], msg)
        if not s.on("both halves in one item") and half in s.lists: pts[1] = s.lists[half]["coin"][1]      # without the rule the request names where the second half lies, and no mark covers it
        st = dict(S=S, mu=mu, pos=[(got[a], got[k]) for a, k in pos], coin=pts, L=s.g.over(S, True, True)[0, S.index(s.j)], at=1, d1=s.d1(S, mu, coin, [(a, got[a]["w"], k) for a, k in pos]))
        s.lists[coin] = s.past[coin] = st      # a fall shows the whole history
        return np.array([s.g.pack(s.g.by(st["L"], pts[h])) ^ s.pads(S, s.g.B, "list", st["d1"], h * s.on("half in the label of a pad")) for h in range(2)])

    def point(s, a, kit, c, w):
        """Its points of z + varpi and of the bundles of mu + c s_1."""
        R, g, z = s.g.R, s.g, 0
        fu = np.array([sum(R.theta[b] * U(int(v) % 2 ** 64) for b, v in enumerate(x)) * U(2 ** 47) for x in np.pad(c, (0, -256 % g.L)).reshape(-1, g.L)])
        for e in np.flatnonzero(c):
            y = np.roll(s.key["turn"][e % g.kz].reshape(5, -1), e // g.kz, 1); y[:, :e // g.kz] *= -1; z = z + c[e] * y.ravel()
        return scale(fu, a["u"], R.taps).sum(0) + scale(R.one[None] * (w.astype(U) * U(G64))[:, None], s.key["gam"], R.taps).sum(0) + mul(R.theta[kit["lane"]], kit["rho"], R.taps) + kit["z"], (a["mu"] + z) % q

    @step("name", "star")
    def number(s, name, star):
        st, g = s.open(name, 1), s.g
        if not (isinstance(star, np.ndarray) and star.dtype == B8 and star.shape == (2, g.B)): raise Refused("fields")
        s.need(one_form_in_bytes=all((g.pack(g.unpack(x)) == x).all() for x in star))
        ps = [s.pick(st["d1"], star, st["mu"], a["w"], i) for i, (a, _) in enumerate(st["pos"])]
        if any(p is None for p in ps): raise Refused("none")
        gap = [(st["coin"][h] + g.unpack(star[h])) & U(1) for h in range(2)]
        wire_ = g.by(st["L"], gap[0] * U(s.on("first half in the wire")) + s.times(s.chi(st["d1"], star), gap[1]) * U(s.on("second half in the wire")))
        st["d"], both = s.d2(st["d1"], star, ps), [s.point(a, k, *p[3:5]) for (a, k), p in zip(st["pos"], ps)]
        st["pts"], st["Z"], xi = np.array([x for x, _ in both]), [z for _, z in both], s.own("wrap", s.d2(st["d1"], star, ps), 0)
        body = np.r_[st["pts"].view(B8).ravel(), np.array([s.mac(s.j, v, st["d"], st["pts"]) if v != s.j else np.zeros(32, B8) for v in st["S"][:f + 1]]).ravel()]
        st["ch"], st["at"], s.lists[name] = raw(64, "chain", st["d"], s.j, xi), 2, st
        return dict(terms=s.terms(st, "wrap", 0, np.array([s.times(x, wire_ & U(1)) for x in st["pos"][0][0]["blind"]])), wrap=body ^ raw(len(body), "wrap", st["d"], s.j, xi))

    @step("name", "D", "pts", "macs")
    def release(s, name, D, pts, macs):
        st, g, j, out = s.open(name, 2), s.g, s.j, []
        S = st["S"]
        if len(D) != len(st["pos"]) or not all(isinstance(x, int) and 0 <= x < 2 ** 64 for x in D): raise Refused("fields")
        if j in S[:f + s.on("f + 1 keepers")] and not s.corrupt:
            who = [l for l in S[:f + 1] if l != j]; rest = S[f + 1:]
            got = g.through(np.r_[pts, st["pts"][None]], who + [j], rest); full = {**dict(zip(who, pts)), **dict(zip(rest, got))}
            if not ((xor([s.mac(l, j, st["d"], full[l]) for l in s.macs_of(S) if l != j]) == macs).all() and [int(x) for x in got[-1] @ g.R.tr] == D): raise Refused("true")
        st["d"], st["plain"] = H("release", st["d"], D), []
        for i, (a, kit) in enumerate(st["pos"]):
            b = kit["cells"][first(D[i])]
            z = (st["Z"][i] + qstream(s.own("lock", st["d"], i).tobytes(), ("lock", st["d"], i, j), 1280 // g.kz)) % q
            body = np.r_[s.terms(st, "lock", i, g.by(mul(st["L"], b + g.plain(1), g.R.taps), a["blind"])).ravel(), z.astype(np.int32).view(B8)]
            if s.chain:
                body = np.r_[body, s.terms(st, "next", i, g.by(mul(st["L"], b, g.R.taps), a["blind"])).ravel()]; st["plain"].append(body)
                body, st["ch"] = body ^ raw(len(body), "body", st["d"], i, j, st["ch"]), raw(64, "next", st["ch"], s.own("next", st["d"], i))
            out.append(body)
        return out


class World(Role):
    """The dealt parts, and a coordinator that reads messages and what falls show."""

    def __init__(s, net, chain=0):
        g = Group(M, f, T, 5, 3, 2, 4, 5, 12, int(net.rng.integers(2 ** 31)), key=1)
        super().__init__(net, "coordinator", g, net.rng.bytes(32), g.K); s.chain, s.true, s.seen, s.down = chain, {}, {}, set()
        s.p = [Signer(net, j, g, s.kid, g.K, dict(pk=g.K.pk, gam=g.pgam[j], turn=[t[j] for t in g.turn], own=g.pair[j, j], pair={l: g.pair[j, l] for l in range(M) if l != j}), bool(chain)) for j in range(M)]

    def halves(s, name):
        x = s.g.whole(2)
        if not s.on("two wires"): x[:, 1] = x[:, 0]
        s.true[name] = s.g.pack(s.g.through(x[:f + 1], range(f + 1), [])[0] & U(1))      # for the judges
        return x

    def items(s):
        pos = []
        for _ in range(max(s.chain, 1)):
            a, k = s.g.attempt(), s.g.kit(); c = None if s.chain else s.halves(a.name)
            for j, p in enumerate(s.p):
                p.hold("attempt", a.name, dict(mu=a.pmu[j], u=a.pu[j], blind=a.blind[j][range(T) if s.on("a blind for each owner") else [0] * T], w=a.w, **({} if s.chain else dict(coin=c[j]))))
                p.hold("kit", k.name, dict(rho=k.prho[j], z=k.b1[j], cells=k.cells[j], lane=k.lane))
            s.seen[a.name] = a.w, a.e; pos.append((a.name, k.name)); s.true[a.name, k.name] = a.Y[:1280], k.b      # nonce and verdict bits, for the judges
        if not s.chain: return pos, pos[0][0]
        coin = s.net.rng.bytes(16); c = s.halves(coin)
        for j, p in enumerate(s.p): p.hold("coin", coin, dict(coin=c[j]))
        return pos, coin

    def fall(s, *who):
        s.down |= set(who); assert len(s.down) <= f
        for j in who: s.p[j].corrupt = True
        return [s.p[j] for j in who]

    def start(s, who=None, S=None, **more):
        """List, at all signers or at the first few."""
        S, msg = S or sorted(s.net.rng.permutation(M)[:T].tolist()), s.net.rng.bytes(8)
        pos, coin = s.items(); mu = message_representative(s.pub.pk, msg)
        for j in S: s.p[j].approve(S, msg)
        x = Box(S=S, msg=msg, mu=mu, pos=pos, coin=coin, d1=s.d1(S, mu, coin, [(a, s.seen[a][0], k) for a, k in pos]), opened=None, later=None, shown=0)
        x.sent = {j: s.p[j].list(S=S, msg=msg, pos=pos, coin=coin, **more) for j in (S if who is None else S[:who])}
        x.star = xor(list(x.sent.values())) if who is None and all(v is not None for v in x.sent.values()) else None
        return x

    def picked(s, x, star): return [s.pick(x.d1, star, x.mu, s.seen[a][0], i) for i, (a, _) in enumerate(x.pos)]

    def cell(s, x, start, v):
        """The first f keepers have fallen. Gives a number for a cell from start down at which each blind drops out of the sum of the terms of the last two signers, if the verdict bit is v,
        with the factor of each point of a fallen keeper on a blind in this sum."""
        g, down, taps = s.g, x.S[:f], s.g.R.taps; W, L = weights(np.r_[g.pt[down], g.sl[:1]], g.pt[x.S[f + 1:]], taps), g.over(x.S, True, True)[0, f + 1:]
        for c in np.arange(start, start - 60, -1) % 128:
            at = apply(W, np.array([s.p[j].past[x.coin]["pos"][0][1]["cells"][c] for j in down] + [g.plain(v)])[:, None], taps)[:, 0]
            by = [sum(mul(mul(u, y + g.plain(1), taps), row[m], taps) for u, y, row in zip(L, at, W)) & U(1) for m in range(f + 1)]
            if not by[f].any(): return (int(c) * 2 ** 57 - UP) % 2 ** 64, by
        return None, None

    def pry(s, x, body, d, by):
        """Keys of locks at the first position, from the sum of the terms of the last two signers, less the pads and the points of the fallen keepers."""
        g, S = s.g, x.S; t = xor([body[j][:g.B * T] for j in S[f + 1:]] + [s.p[c].pads(S[f + 1:], g.B * T, "lock", d, 0) for c in S[:f]]).reshape(T, g.B)
        known = lambda r: g.pack(sum(g.by(u, s.p[c].past[x.coin]["pos"][0][0]["blind"][r]) for u, c in zip(by, S[:f])))
        return {**{c: s.p[c].own("lock", d, 0) for c in S[:f]}, **{S[r]: t[r] ^ known(r) for r in range(f + 1, T)}}

    def finish(s, x, stars=None, fall=(), less=0, how=None, behind=()):
        """Number and Release, on numbers lowered by this much. The parties in fall fall after Number, and those in behind after a pass. Gives the signature, or None.
        how: 'bend' moves the points of the fallen keepers to the false number, and a bit is the guess for a try at the locks with no term of the last keeper."""
        g, S, n, w, size = s.g, x.S, len(x.pos), s.g.R.w, s.g.B * T
        stars = stars or [x.star] * T; ps = s.picked(x, stars[0])
        sent = {j: s.p[j].number(name=x.coin, star=y) for j, y in zip(S, stars)}
        if None in sent.values(): return None
        s.fall(*fall)
        d, xi = s.d2(x.d1, stars[0], ps), dict(zip(S, xor([v["terms"] for v in sent.values()])))
        seen = {j: sent[j]["wrap"] ^ raw(len(sent[j]["wrap"]), "wrap", d, j, xi[j]) for j in S}
        pts, macs = {j: seen[j][:8 * n * w].view(U).reshape(n, w) for j in S}, {j: seen[j][8 * n * w:].reshape(f + 1, 32) for j in S}
        x.D = [int(v) for v in g.through(np.array([pts[j] for j in S[:f + 1]]), S[:f + 1], [])[0] @ g.R.tr]; D = [(v - less) % 2 ** 64 for v in x.D]
        if how in (0, 1):
            D[0], by = s.cell(x, first(D[0]), how)
            if by is None: return None
        for c, u in zip(S[:f] * (how == "bend"), weights(np.r_[g.sl[:1], g.pt[[S[f]]]], g.pt[S[:f]], g.R.taps)[:, 0]):      # a line that is zero at the last keeper
            pts[c] = pts[c] + np.array([mul(u, g.R.one * U((v - t) % 2 ** 64), g.R.taps) for v, t in zip(D, x.D)]); macs[c][f] = s.p[c].mac(c, S[f], d, pts[c])
        hand = lambda r, v: dict(pts=np.array([pts[l] for l in S[:f + 1] if l != v]), macs=xor([macs[l][r] for l in s.macs_of(S) if l != v])) if r <= f else dict(pts=None, macs=None)
        bodies = {v: s.p[v].release(name=x.coin, D=D, **hand(r, v)) for r, v in enumerate(S)}
        live = [j for j in S if bodies[j] is not None]
        if len(live) < T and how not in (0, 1): return None
        ch, d, sig = {j: raw(64, "chain", d, j, xi[j]) for j in S}, H("release", d, D), None
        for i, ((a, _), (y, w1, ct, c, *_)) in enumerate(zip(x.pos, ps)):
            body = {j: bodies[j][i] ^ (raw(len(bodies[j][i]), "body", d, i, j, ch[j]) if s.chain else 0) for j in live}
            if x.opened and i == x.opened[0] + 1: x.shown = [j for j in S if (body[j] == s.p[j].past[x.coin]["plain"][i]).all()]      # for the judge
            lock = dict(zip(S, xor([v[:size] for v in body.values()]).reshape(T, g.B))) if len(live) == T else s.pry(x, body, d, by)
            Z = np.array([(body[j][size:size + 5120 // g.kz].view(np.int32) - qstream(lock[j].tobytes(), ("lock", d, i, j), 1280 // g.kz)) % q for j in live])
            z = centre((g.over(live, False)[:g.kz] @ Z % q).T.ravel() + s.seen[a][1], q)
            if abs(z).max() >= 2 ** 21: z = None
            if z is not None and x.opened: x.later = i, z, c; return sig
            if z is not None: x.opened, sig = (i, z, c), s.pub.finish(x.msg, z + y, w1, ct, c)
            if z is not None and not behind or len(live) < T or not s.chain: return sig
            nxt = dict(zip(S, xor([v[-size:] for v in body.values()]).reshape(T, g.B)))
            if z is not None:      # behind a pass each sum is a key plus a blind, and a fallen owner gives its key and so its blind
                own = {p.j: p.own("next", d, i) for p in s.fall(*behind)}; blind = nxt[behind[0]] ^ own[behind[0]]
                nxt = {j: own.get(j, k ^ blind) for j, k in nxt.items()}
            ch = {j: raw(64, "next", ch[j], k) for j, k in nxt.items()}
        return sig


def honest(chain, total, falls):
    def run(n):
        w, done = World(n, chain), 0
        while done < total:
            x = w.start(); tally["odd"] += x.star is None or not (x.star == w.true[x.coin]).all()
            sig = w.finish(x, fall=[j for j in x.S[1:3] if falls and done == 1 and len(w.down) < f and j not in w.down][:f - len(w.down)])
            tally["lists"] += 1; tally["signed"] += bool(sig); tally["odd"] += sig is False; done += bool(sig)
        return not tally["odd"]
    return run


# ---- the coordinator sees the coin, names another one whose challenge hash has five zero bits, and gets a signature on it
def invert(w, x):
    out, n = x, w.g.R.n * w.g.R.w
    for _ in range(n - 2): out = w.times(w.times(out, out), x)
    return w.times(out, out)


def names(w, x, how):
    """One false coin. Elements are drawn in their one form, but for the move on spare bits."""
    g, (k1, k2) = w.g, x.star
    draw = lambda: g.unpack(np.frombuffer(w.net.rng.bytes(g.B), B8)); add = lambda k, e: k ^ g.pack(e)
    if how == "first": return np.array([add(k1, draw()), k2])
    if how == "second": return np.array([k1, add(k2, draw())])
    if how == "bits": return x.star ^ np.pad(w.net.rng.integers(1, 16, (2, 1)).astype(B8), ((0, 0), (g.B - 1, 0)))
    e = draw()
    if how == "after second": return np.array([add(k1, w.times(w.chi(x.d1, np.array([k1, add(k2, e)])), e)), add(k2, e)])
    if how == "after first": return np.array([add(k1, e), add(k2, w.times(invert(w, w.chi(x.d1, np.array([add(k1, e), k2]))), e))])
    aim = draw(); aim[1:] = 0
    for _ in range(600):      # a guess of chi in the field of points
        e = draw(); star = np.array([add(k1, w.times(aim, e)), add(k2, e)])
        if (w.chi(x.d1, star) == aim).all(): break
    return star


def chosen(how, chain=0, keepers=0, guess=None):
    """After Number this many keepers fall. guess: the bit for a try at the locks with no term of the last keeper."""
    def run(n):
        w, S = World(n, chain), None
        for _ in range(LISTS):
            x = w.start(S=S); S = x.S if keepers else None
            for _ in range(200):
                star = names(w, x, how); ps = w.picked(x, star)
                if all(p is not None for p in ps) and ps[0][2][0] % 32 == 0: break
            sig = w.finish(x, [star] * T, x.S[:keepers], how=guess)
            if sig and sig[:48] == ps[0][2] and sig[0] % 32 == 0 and (star != w.true[x.coin]).any(): return True
        return False
    return run


def split(chain=0):
    """Two signers get another second half."""
    def run(n):
        w = World(n, chain)
        for _ in range(LISTS):
            x = w.start()
            if w.finish(x, [x.star] * 3 + [names(w, x, "second")] * 2): return True
        return False
    return run


def own_point(chain=0):
    """The sum and two falls give each point of the second half, and each signer gets its own point as this half."""
    def run(n):
        w, S = World(n, chain), None
        for _ in range(LISTS):
            x = w.start(S=S); g, S, who = w.g, x.S, x.S[1:3]
            known = [g.unpack(x.star[1])] + [p.lists[x.coin]["coin"][1] for p in w.fall(*who)]
            stars = [np.array([x.star[0], g.pack(sum(g.by(u, v) for u, v in zip(row, known)) & U(1))]) for row in weights(np.r_[g.sl[:1], g.pt[who]], g.pt[S], g.R.taps)]
            if w.finish(x, stars) and all((y[1] != w.true[x.coin][1]).any() for y in stars) and len({y.tobytes() for y in stars}) == T: return True
        return False
    return run


def lowered(chain=0, how=None):
    """Two keepers fall, and the coordinator reports numbers that are 40 cells too low, or 10 to 70 on a guess. The move works if a response opens that the true number refuses."""
    def run(n):
        w, S = World(n, chain), None
        for _ in range(2 * LISTS):
            x = w.start(S=S); S = x.S; w.finish(x, fall=S[:f], less=(10 if how == 1 else 40) * 2 ** 57, how=how)
            if x.opened:
                i, z, c = x.opened; Y, b = w.true[x.pos[i]]
                if not b[first(x.D[i])] and (z == centre(Y + times(c, w.g.K.s[:1280]), q)).all(): return True
        return False
    return run


def behind(n):
    """After a pass in a chain two owners fall, and the coordinator tries the blind of one of them on the sums of the others. The move works if a response behind the pass opens."""
    w, S, n.shown = World(n, 3), None, set()
    for _ in range(LISTS):
        x = w.start(S=S); S = x.S; w.finish(x, behind=S[3:])
        if x.shown: n.shown.add(tuple(S.index(j) for j in x.shown))
        if x.later:
            i, z, c = x.later
            if (z == centre(w.true[x.pos[i]][0] + times(c, w.g.K.s[:1280]), q)).all(): return True
    return False


# ---- a part of the coin is known while two honest signers have not sent List
def early(how, chain=0):
    """The sum of both halves: zero, or the value through the points of two fallen parties and the sum of both terms of one message."""
    def run(n):
        w = World(n, chain); x = w.start(who=1); g, h, guess = w.g, x.S[0], 0
        if how == "pads":
            pts = [(p.items[x.coin]["coin"][0] + p.items[x.coin]["coin"][1]) & U(1) for p in w.fall(*x.S[1:3])]
            mine = g.by(inv(g.over(x.S, True, True)[0, 0], g.R.taps), g.unpack(x.sent[h][0] ^ x.sent[h][1])) & U(1)
            guess = g.pack(g.through(np.array(pts + [mine]), x.S[1:3] + [h], [])[0] & U(1))
        return (guess == w.true[x.coin][0] ^ w.true[x.coin][1]).all()
    return run


def bare(chain=0):
    """The last four bits of one message, less the part that the points of two fallen parties give, are four bits of a known multiple of the last coordinate of the first half."""
    def run(n):
        for _ in range(10):
            w = World(n, chain); x = w.start(who=1); g, h, who = w.g, x.S[0], x.S[1:3]
            a, L = weights(np.r_[g.sl[:1], g.pt[who]], g.pt[[h]], g.R.taps)[0], g.over(x.S, True, True)[0, 0]
            known = sum(g.by(mul(L, u, g.R.taps), p.items[x.coin]["coin"][0]) for u, p in zip(a[1:], w.fall(*who)))
            pads = xor([p.pads([h], g.B, "list", x.d1, 0) for p in w.fall(*who)])
            if (x.sent[h][0] ^ pads ^ g.pack(known))[-1] >> 4 != g.pack(g.by(mul(L, a[0], g.R.taps), g.unpack(w.true[x.coin][0])))[-1] >> 4: return False
        return True
    return run


def reused(chain=0):
    """A second list names the second half of a coin that has opened in a list which is still open, and it ends in a signature."""
    def run(n):
        w = World(n, chain)
        for _ in range(LISTS):
            x = w.start(); y = w.start(S=x.S, half=x.coin)
            if (y.star[1] == x.star[1]).all() and w.finish(y): return True
        return False
    return run


ALL = [chosen(h) for h in ("first", "second", "after first", "after second", "guess")] + [split(), split(3), own_point(), own_point(3), early("pads")]
SUM, PICKED = "their sum is known before the list closes", "a signature on a string that the coordinator has picked for five zero bits in the challenge hash"
TABLE = [("two wires", "B11, one wire for both halves: " + SUM, [early("zero"), early("zero", 3)]),
         ("both halves in one item", "B11, C1, a second half from another list: a list signs on a half that has opened before", [reused(), reused(3)]),
         ("half in the label of a pad", "C2, one pad for both halves: " + SUM, [early("pads"), early("pads", 3)]),
         ("pads on all of K", "C9, pads of 32 bytes: one message shows four bits of the coin, in ten lists of ten", [bare(), bare(3)]),
         ("one form in bytes", "C3, no test of the spare bits: " + PICKED, [chosen("bits"), chosen("bits", 3)]),
         ("shift reads both, d2 reads both", "C4, the first half only in the shift and in d_2: a signature on five unlike false second halves", [own_point(), own_point(3)]),
         ("chi reads the first half", "C5, chi without the first half: " + PICKED, [chosen("after second"), chosen("after second", 3)]),
         ("chi reads the second half", "C5, chi without the second half: " + PICKED, [chosen("after first"), chosen("after first", 3)]),
         ("chi on all of K", "C5, chi in the field of points: " + PICKED, [chosen("guess"), chosen("guess", 3)]),
         ("first half in the wire", "C6, a wire without the first half: " + PICKED, [chosen("first"), chosen("first", 3)]),
         ("second half in the wire", "C6, a wire without the second half: " + PICKED, [chosen("second"), chosen("second", 3)]),
         ("f + 1 keepers", "C9, f keepers, who fall after a false coin, with one attempt: " + PICKED, [chosen("first", 0, f), chosen("second", 0, f)]),
         ("f + 1 keepers", "C9, f keepers, who fall at a false number: a response opens that the true number refuses", [lowered(), lowered(3)]),
         ("pads with the last keeper", "C9, no pads with the last keeper in Release, which refuses after a false coin and f falls, with one attempt: " + PICKED, [chosen("first", 0, f, 0), chosen("second", 0, f, 1)]),
         ("pads with the last keeper", "C9, the same at a false number: a response opens that the true number refuses", [lowered(0, 1), lowered(3, 1)]),
         ("MACs of all signers", "C9, MACs of keepers only, f of whom fall and move their points to a false number: a response opens that the true number refuses", [lowered(0, "bend"), lowered(3, "bend")]),
         ("a blind for each owner", "C9, one blind for all owners, two of whom fall after a pass in a chain: a response behind the pass opens", [behind] * 2)]
IDLE = [("shift reads both", "both halves in the shift", ALL), ("d2 reads both", "both halves in d_2", ALL),
        ("chi reads d1", "d_1 in chi", ALL), ("label of chi", "the label of chi", ALL),
        ("f + 1 keepers", "the last keeper, on a false coin in a chain", [chosen("first", 3, f), chosen("second", 3, f)]),
        ("pads with the last keeper", "the pads with the last keeper, on a false coin in a chain or behind a pass", [chosen("first", 3, f, 0), chosen("second", 3, f, 1), behind])]
controls(check, TABLE, IDLE, [honest(0, 8, 0), honest(0, 8, 1), honest(3, 6, 0), honest(3, 6, 1)])
n = Net(7); won = behind(n)
check("under all rules two owners fall after a pass, and the bodies of the next position that open are those at the ranks %s of 0 to 4" % sorted(n.shown), not won and n.shown == {(3, 4)})
print("honest runs: %(lists)d lists, %(signed)d signatures that the verifier accepts, %(odd)d faults" % tally)
print("%d rows with %d plays, %d idle rows with %d plays; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(len(x[2]) for x in IDLE), len(bad)))
sys.exit(1 if bad else 0)
