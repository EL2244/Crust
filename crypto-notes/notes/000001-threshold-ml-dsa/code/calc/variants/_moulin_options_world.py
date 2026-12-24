"""The coordinator for moulin_options_faults_inputs.py. It reads messages, the state of corrupt parties, and the labels and hashes of public values, which it could form for each build."""
import itertools

from _moulin_options_party import *

OLD = dict(name="a" * 64)
MOD = dict(out=P, outQ=Q, rP=P, rQ=Q, v=P, b=P, cs=P, cw=Q)


class World(Net):
    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.engines, W.C, W.public, W.releases, W.now, W.count, W.picks, W.rush = {}, {}, {}, {}, 0, 0, {}, ("out", "outQ", "rP", "rQ", "y", "v")

    def builds(W, rule):
        W.met.add(rule)
        return rule not in W.drop

    def pick(W, mu, w14):
        key = mu, w14.tobytes()
        if key not in W.picks:
            W.picks[key] = pick(mu, w14, KEY.offsets)
        return W.picks[key]

    def engine(W, bid, S, f, n):
        if bid not in W.engines:
            W.engines[bid] = Engine(W, S, f, n)
        return W.engines[bid]

    def start(W, N, f, bad, options, three=False, builds={}):
        who, g = tuple(range(1, N + 1)), np.random.default_rng(W.rng.integers(2**62))
        pts = dict(s=deal(g, KEY.s % P, f, who, P), gam=deal(g, GAMMA, f, who, P), s1=deal(g, KEY.s[:1280] % Q, f, who, Q))
        sig = {j: W.pair("sig") for j in who}
        W.vk = {j: x[1] for j, x in sig.items()}
        pair = {(i, j): W.rng.bytes(32) for i in who for j in who if i < j}
        W.p = {j: Holder(W, j, j in bad, {k: v[j] for k, v in pts.items()} | dict(f=f, sk=sig[j][0], release=OLD["name"], pair={l: pair[min(j, l), max(j, l)] for l in who if l != j}), set(options), three, builds.get(j, OLD))
               for j in who}
        W.f, W.who, W.bad, W.options, W.three = f, who, bad, set(options), three
        return W

    def each(W, what, S, msg):
        out = {j: getattr(W.p[j], what)(**msg(j)) for j in S}
        return None if None in out.values() else out

    def relay(W, what, bid, got, m=P, lie=None, more=lambda j: {}):
        """An echo. Rushing cheaters put their entries on the polynomial through the honest ones, and tag for each receiver on its own label."""
        S = W.C[bid]["S"]
        x = {j: dict(got[j]["x"]) for j in S}
        good = [j for j in S if j not in W.bad]
        for c in set(W.bad) & set(S):
            x[c].update({k: at({j: x[j][k] for j in good[:W.f + 1]}, c, MOD.get(k, m)) for k in x[c] if k in W.rush})
        out = {}
        for j in S:
            y = lie(what, {l: dict(v) for l, v in x.items()}, j) if lie else x
            bare = () if W.builds("under the tags") else ("cs", "cw")
            mark = lambda c: tag(W.p[c].store["pair"][j], W.public[j]["label"], c, j, W.public[j]["th"], {k: v for k, v in y[c].items() if k not in bare})
            out[j] = getattr(W.p[j], what)(bid=bid, x=y, tags={l: mark(l) if l in W.bad else got[l]["tags"][j] for l in S if l != j}, **more(j))
        W.C[bid]["x"] = x
        return None if None in out.values() else out

    def hand(W, what, bid, got, m, more=lambda j: {}):
        """The first round of OpenLong. Cheaters that rush on it put their vectors on the polynomial through the honest ones."""
        S = W.C[bid]["S"]
        vec, fit = {l: got[l]["vec"] for l in S}, [c for c in W.bad if c in S and "vec" in W.rush]
        vec |= {c: at(some({l: x for l, x in vec.items() if l not in W.bad}, W.f), c, m) for c in fit}
        mark = lambda c, j: tag(W.p[c].store["pair"][j], W.public[j]["label"], c, j, W.public[j]["th"], symbols(vec[c], j, W.f, m))
        return W.each(what, S, lambda j: dict(bid=bid, pieces={l: symbols(vec[l], j, W.f, m) for l in S if l != j}, tags={l: mark(l, j) if l in fit else got[l]["tags"][j] for l in S if l != j}, **more(j)))

    def prepare(W, K=4, S=None, names={}, shift=None, late=None):
        """A batch. shift changes dealt messages on the way, and late(coin, pieces) does so for those that are held back until the coin is listed."""
        bid, S = b"batch %d" % len(W.C), S or W.who[:2 * W.f + 1]
        C = W.C[bid] = dict(S=S, free=set(range(K)))
        got = W.each("task", S, lambda j: dict(bid=bid, name=names.get(j, first(W.options, W.three, OLD["name"])), S=S, K=K))
        got = got and W.each("listed", S, lambda j: dict(bid=bid, nonces={l: x["nonce"] for l, x in got.items()}))
        if not got:
            return None
        kinds = [k for k, *_ in W.p[S[0]].deals()]
        C["pieces"] = pieces = {j: {k: {i: x["pieces"][k][j].copy() for i, x in got.items() if j in x["pieces"].get(k, {})} for k in kinds} for j in S}
        shift and shift(pieces)
        got = W.each("dealt", S, lambda j: dict(bid=bid, pieces={k: v for k, v in pieces[j].items() if not late or k[:3] == "out"}))
        if not got:
            return None
        C["e"] = W.engine(bid, S, W.f, K)
        late and late(C["e"].coin, pieces)
        got = W.relay("weigh", bid, got, more=lambda j: dict(pieces=pieces[j]) if late else {})
        got = got and W.relay("gate", bid, got)
        C["gate"] = C["x"]
        got = C["entry"] = got and W.relay("enter", bid, got)
        got = got and W.hand("load", bid, got, P)
        got = got and W.relay("loaded", bid, got)
        if got:
            C["st"] = coefficients({j: v["y"] for j, v in C["x"].items()}, W.f, P, 2816)
        return got and bid

    def tags_for(W, i, got, round_):
        """The view tags for i: as they were sent, and for a cheater on the hash that i holds."""
        mine = lambda c: flow(32, "tag key", W.p[c].store["pair"][i], c, i) if "keys that never open" in W.drop else W.p[c].store["pair"][i]
        return {l: view(W, mine(l), l, i, W.public[i]["th"], round_, W.public[i]["h"]) if l in W.bad else x.get("view", {}).get(i) for l, x in got.items() if l != i and l in got[i]["view"]}

    def open(W, i, msg, tags):
        if "clear" in msg:
            return msg["clear"]
        if None in tags.values():
            return None
        x = lock(W, msg["body"], W.public[i]["th"], i, tags)
        return x[zeros(W):] if not any(x[:zeros(W)]) else None

    def phase(W, bid, I, kind=6, lie=None, early=None, who=None, stop=0, bits=None):
        """One phase. The record holds what the coordinator has read."""
        C, S = W.C[bid], W.C[bid]["S"]
        W.count += 1
        C["free"] -= set(I)
        m = b"\0\3ctxblock %d" % W.count
        [p.approvals.append(m) for p in W.p.values()]
        R = dict(e=C["e"], m=m, I=I, bid=bid, S=S, z={}, b={}, v=None)
        chosen = lambda w: {a: x for a, y in zip(I, w.reshape(-1, 1536)) for x in [W.pick(KEY.mu(m), rd((y + C["e"].wpub[a]) % Q))] if x}
        got = W.each("request", S, lambda j: dict(bid=bid, I=I, m=m, kind=kind))
        if got and kind == 3:
            w = sum(x["x"] for x in got.values()) % Q
            R["c"], got = chosen(w), W.each("short_two", S, lambda j: dict(bid=bid, w=w))
            v = sum(x["x"] for x in got.values()) % P
            got = R["c"] and W.each("short_three", S, lambda j: dict(bid=bid, v=v))
            R["sum"] = sum(x["x"] for x in got.values()) % P % Q if got else None
            return R
        got = got and W.relay("one", bid, got)
        if not got:
            return R
        R["vec"] = {j: x["vec"] for j, x in got.items()}
        w = W.seen = at(some(R["vec"], W.f), 0, Q)
        told = {j: early(w, j, chosen) if early else w for j in S}
        got = W.hand("two", bid, got, Q, lambda j: dict(early=told[j]) if 11 in W.options else {})
        got = got and W.relay("three_", bid, got, Q)
        if not got or "none" in got[S[0]]:
            return R
        read = coefficients({j: v["y"] for j, v in C["x"].items()}, W.f, Q, len(w))
        R["c"] = chosen(told[S[0]] if 11 in W.options and "one pick" not in W.drop else read)
        R["sent"], more = {j: x["x"]["v"] for j, x in got.items()}, (lambda j: dict(who=who)) if who is not None else (lambda j: {})
        got = W.relay("four", bid, got, lie=lie, more=more)
        if not got:
            return R
        R["v"], R["five"], n = at(some({j: x["v"] for j, x in C["x"].items()}, W.f), 0, P), got, len(R["c"])
        handed = {i: W.tags_for(i, got, 5) if "view" in x else {} for i, x in got.items()}
        R["handed"], R["th"] = handed, W.public[S[0]]["th"]
        inner = {i: W.open(i, x, handed[i]) for i, x in got.items()}
        R["b"] = {i: np.frombuffer(x[:8 * n], np.int64).copy() for i, x in inner.items() if x}
        if None in inner.values() or stop == 5:
            return R
        tags = {i: got[i].get("tags") or {l: x[8 * n + 32 * k:8 * n + 32 * k + 32] for k, l in enumerate(l for l in S if l != i)} for i, x in inner.items()}
        if bits:
            R["b"] = bits(R["b"])
            tags |= {c: {l: tag(W.p[c].store["pair"][l], "acc", c, l, W.public[l]["th"], dict(b=R["b"][c])) for l in S if l != c} for c in W.bad if c in S}
        total = lambda j: dict(total=functools.reduce(xor, handed[j].values(), bytes(width(W)))) if "view" in got[j] else {}
        got = {j: x for j in S for x in [W.relay_one(bid, R["b"], tags, j, total(j) | more(j))] if x and "none" not in x and "complaint" not in x}
        R["six"] = got
        for i, x in got.items():
            y = W.open(i, x, W.tags_for(i, {l: got.get(l, {}) for l in S} | {i: x}, 6) if "view" in x else {})
            R["z"].update({i: np.frombuffer(y, np.int64).reshape(-1, 1280).copy()} if y else {})
        return R

    def relay_one(W, bid, b, tags, j, more):
        return W.p[j].five(bid=bid, x={l: dict(b=v) for l, v in b.items()}, tags={l: tags[l][j] for l in b if l != j}, **more)

    def assemble(W, R):
        """Assemble, for each attempt with b = 1."""
        b, out = at(some(R["b"], W.f), 0, P), []
        for k, (a, c) in enumerate((a, c) for (a, c), y in zip(R["c"].items(), b) if y == 1):
            z = at(some({j: x[k] for j, x in R["z"].items()}, W.f), 0, Q)
            out.append(KEY.encode((z + R["e"].pub[a, :1280] + Offsets.vector(c[0])) % Q, *c[1:4]))
        return out

    def judge(W, R, got, round_, blame=None):
        """An honest coordinator, by item 5 of the sealed layer and step 1 of Note. It gives the parties that it names. Cheaters that are handed tags complain of blame."""
        named, pairs = set(), set()
        for i, x in got.items():
            tags = {l: y["view"][i] for l, y in got.items() if l != i}
            y = W.open(i, x, tags)
            if y is None and round_ == 5:
                said = dict(complaint=blame) if blame and i in W.bad else W.p[i].back(bid=R["bid"], handed=tags)           # no answer is silence, and a complaint is a pair
                named |= {i} if said and said["complaint"] not in tags else set()
                pairs |= {frozenset((i, said["complaint"]))} if said else set()
            elif y is None:
                named |= set() if any(h != flow(64, "expected", W.public[i]["th"], l, i, tags[l]) for l, h in x.get("hashes", {}).items()) else {i}
            else:
                v = np.frombuffer(y[:8 * len(R["c"])] if round_ == 5 else y, np.int64)
                named |= set() if values(v.copy(), v.shape, P if round_ == 5 else Q) else {i}
        return named | {i for i in got if sum(i in x for x in pairs) > W.f}

    def decode(W, pts):
        """Algorithm 11 on one list: the parties off a polynomial that meets 2f + 1 shares."""
        for T in itertools.combinations(pts, W.f + 1):
            on = [j for j in pts if np.array_equal(at({l: pts[l] for l in T}, j, Q), pts[j])]
            if len(on) >= 2 * W.f + 1:
                return set(pts) - set(on)
        return set()
