"""A party of the seedless form. It makes the tests of Tables A to C of proofs/stateless-dealing.md on the engine of the signer on checked seeds, whose tags, lists and cookies it takes over."""
import _seeded_lead as base
from _dealing_circuit import *
from _seeded_party import ALL, CAP, F, N, Holder, Lacks, cycle, good, name, windows

FIX = dict(mask=F + 1, zero=2 * F, bit=F, bzero=2 * F)


@functools.lru_cache(2)
def vectors(label, n): return vals(b"G", n, label)      # the answers of G at the labels of one attempt


def zeta(p, k, label, place=True, plant=()):
    """The inner products of the answers of G with the key k, or with a share of it."""
    g = vectors(label, (5 if p.full else 2) * len(k)).reshape(-1, len(k))
    g = g if place else g[:1].repeat(len(g), 0)
    return back((g * k % Q).reshape(5, p.rank, 256).sum(1) % Q) if p.full else g @ k % Q * ~np.isin([0, 1], plant)


class Dealer(Holder):
    @step("link", "pub", "share", "k", "pairs", "seed")
    def take(s, link, pub, share, k, pairs, seed):
        s.must((link, pub["parties"], pub["form"]) == s.want and set(pairs) == set(ALL) - {s.j})
        kid = name(link, pub)
        s.must(kid not in s.disk)
        rec = dict(pub, s1=share, k=k, pairs=pairs, kid=kid, ck=s.fresh(), seed=s.form("seed dealt", s.form("seed apart", seed, pairs[s.j % N + 1]), s.fresh()))
        s.disk[kid] = (rec, G(s.form("digest seed", rec, {**rec, "seed": 0})))
        return kid

    def fixers(s, c, i, kind): return cycle(i + 1, FIX[kind])
    def takers(s, c, i, kind): return tuple(j for j in ALL if j != i and j not in s.fixers(c, i, kind))
    def draw(s, c, i, j, V, kind, n): return vals(c["pairs"][i if j == s.j else j], n, "stream", V, i, j, s.form("bit role", kind, "bit") if kind == "bzero" else kind)
    def leaf(s, V, i, j, x): return G("entry", V, i, j, {k: y for k, y in x.items() if k != "bzero" or s.form("entry Z", True)})

    def lists(s, c, st):
        told = s.form("dealers", {}, c["say"].get("lists", {}))
        return [tuple(told.get(int(x)) or cycle(x % N + 1, F + 1)) for x in st["op"][1]]

    def width(s, st): return s.form("residue bits", 23, 24)

    def when(s, st, head=False):
        """The history that values and streams of a dealing read, or its header and challenges. An early slot reads that of the start."""
        early = st["op"][0] == "bits" and st["op"][2]
        return st["V0"] + bytes([st["r"]]) if early is True or early and not head else st["V"]

    def sizes(s, c, st, i):
        """What dealer i deals in this round: kind, length and the history of its streams."""
        op, e, V = st["op"], s.net.p.e, st["V"]
        old = st["V0"] + bytes([st["r"]])
        if op[0] == "check":
            return dict(zero=(2 * e, V))
        if op[0] == "mul":
            return dict(mask=(-(-len(op[1]) // (N - F)) + e, s.form("masks late", V, old)))
        V = s.when(st)
        return dict(bit=(s.width(st) * sum(i in L for L in s.lists(c, st)), V), mask=(e, V), bzero=(e, V))

    def values(s, c, st, V):
        """The values at 0 of the bits that this party deals."""
        own = np.array([x for x, L in zip(st["op"][1], s.lists(c, st)) if s.j in L], np.int64)
        raw = np.frombuffer(hashlib.shake_256(repr((c["seed"], "slot", s.form("value V", V))).encode()).digest(8 * (1 + max(st["op"][1]))), "<u8")
        v = (raw % s.form("below q", Q, 2 ** 23)).astype(np.int64)[s.form("value place", own, 0 * own)]
        v = np.where(np.isin(own, s.net.high), Q - 1 - v % 64, v) if len(own) and st["r"] > 2 and not s.corrupt else v
        return cat([v[:, None] >> np.arange(23) & 1, v[:, None] % Q], 1)[:, :s.width(st)].ravel()

    def deal(s, c, st, kind, n, V):
        pts = {j: s.draw(c, s.j, j, V, kind, n) for j in s.fixers(c, s.j, kind)}
        true = s.values(c, st, V) if kind == "bit" else zeros(n)
        at0 = s.lie.get((st["r"], kind, 0), lambda v: v)(true) % Q      # a corrupt dealer changes its values, or shifts points
        pts = {0: at0, **pts} if kind != "mask" else pts
        off = s.lie.get((st["r"], kind), lambda j: 0)
        corr = {j: (at(pts, j) + off(j) - s.draw(c, s.j, j, V, kind, n)) % Q for j in s.takers(c, s.j, kind)}
        return dict(corr=corr, own=(at(pts, s.j) + off(s.j)) % Q)

    def go(s, c, st, sent):
        """Feeds a result to the circuit and takes its next need."""
        box = st.pop("gen", None)
        if box is None or box[1] != len(st["res"]):
            box = [rounded(s, c, st), 0]
            for x in (None,) + st["res"][1:]:
                box[0].send(x)
            box[1] = len(st["res"])
        old, box[1] = box[0], -1
        st["op"], st["res"] = old.send(sent), st["res"] + (sent,)
        st["gen"], op = [old, len(st["res"])], st["op"]
        st["plan"] = [("end",)] if op[0] == "end" else [("use",)] if op[0] == "E" or op[0] == "mul" and not len(op[1]) else [("deal",), ("use",)]
        return st

    def start(s, c, a):
        V = G("V", s.form("V ver", c["ver"]), c["kid"], c["mu"], a)
        st = dict(V=V, V0=V, r=0, phase=[], res=())
        st["zeta"] = zeta(s.net.p, c["k"], c["label"], s.form("zeta place", True, False), s.net.zero if a == 0 else ())
        gen = rounded(s, c, st)
        st["op"], st["res"] = gen.send(None), (None,)
        return dict(st, gen=[gen, 1], plan=[("deal",), ("use",)])

    def out(s, c, st):
        if "out" in st and not c["say"] and not s.lie:
            return st["out"]
        op, o, p = st["op"], {}, s.net.p
        if st["plan"][0] == ("deal",):
            o["own"] = d = {kind: s.deal(c, st, kind, *x) for kind, x in s.sizes(c, st, s.j).items()}
            o["corr"] = {j: {k: x["corr"][j] for k, x in d.items() if j in x["corr"]} for j in ALL if any(j in x["corr"] for x in d.values())}
            o["leaves"] = [s.leaf(s.when(st, True), s.j, j, x) for j, x in o["corr"].items()]
            o["H"] = G("root", o["leaves"])
        elif op[0] == "mul":
            o["v"] = v = cat([(op[1] - st["mask"]) % Q if len(op[1]) else op[1], op[2]])
            wide, o["parts"], L = len(op[1]), [], len(st["res"])
            for g, idx in windows(L, wide, 2 * F + 1) + [(g, i + wide) for g, i in windows(L, len(op[2]), F + 1)]:
                if s.j in g and len(idx):
                    x = v[idx] * lag(g, 0)[g.index(s.j)] % Q
                    for i in set(g) - {s.j}:
                        x = x + vals(c["pairs"][i], len(idx), "pad", st["V"], st["r"], g, int(idx[0])) * (1 if s.j < i else -1)
                    o["parts"].append((idx, x % Q))
            if wide:
                o["T"] = st["T"]
        elif op[0] == "check":
            o["C"] = np.append(st["W"], (comb(st["gamma"], cat(st["phase"])) + st["Z"]) % Q)
        else:
            o["E" if op[0] == "E" else "T"] = op[1] if op[0] == "E" else st["T"]
        for k in set(o) & set("HTCE"):
            o[k] = dict(body=o[k], tags=s.tags(c, k, st, o[k]))
        if not c["say"] and not s.lie:
            st["out"] = o
        return o

    def absorb(s, c, st, back, free, newest, defer):
        op, mine, p, new, e = st["op"], s.out(c, st), s.net.p, {k: v for k, v in st.items() if k != "out"}, s.net.p.e
        new.update(r=st["r"] + 1, plan=st["plan"][1:])
        s.must(set(back) == {"lists"} | ({"corr"} if "H" in mine else {"values"} if "v" in mine else set()) and set(back["lists"]) == set(mine) & set("HTCE"))
        late, L = [], {k: s.listed(c, st, k, x, mine[k]["body"], free) for k, x in back["lists"].items()}
        seen, sent = s.seen(back), None
        s.must(all(type(i) is int and i in ALL for i in back.get("corr", ())))
        if "H" in L:
            pts = {}
            for i, body in L["H"].items():
                size, (leaves, k, y) = s.sizes(c, st, i), back["corr"].get(i, ([], 0, {}))
                due, to = [q for q in size if i != s.j and s.j in s.takers(c, i, q)], sorted({j for q in size for j in s.takers(c, i, q)})
                s.must(set(y) == set(due) and all(good(x, size[q][0]) and (not len(x) or x.min() >= 0 and x.max() < Q) for q, x in y.items()))
                s.must(not due or (k, len(leaves)) == (to.index(s.j), len(to)) and G("root", leaves) == body and leaves[k] == s.leaf(s.when(st, True), i, s.j, y))
                pts[i] = {q: (mine["own"][q]["own"] if i == s.j else s.draw(c, i, s.j, V, q, n) + y.get(q, 0) + s.lie.get((st["r"], q, "from", i), 0)) % Q for q, (n, V) in size.items()}
            k_, heads, V = lambda *a: vals(G(*a), e), sorted(L["H"].items()), s.when(st, True)
            joint = lambda theta, f: sum(kmul(theta[i - 1], f(i, x) % Q) for i, x in pts.items()) % Q
            theta, own = powers(k_("theta", V, heads), N), lambda i: k_("gamma", V, i, L["H"][i])
            new["pts"], new["coins"] = pts, (theta, {i: own(i) for i in pts})
            if op[0] == "check":
                new["W"], new["Z"] = joint(theta, lambda i, x: kmul(own(i), x["zero"][:e]) + x["zero"][e:]), sum(x["zero"][:e] for x in pts.values()) % Q
                new["gamma"] = k_("check", V)
            elif op[0] == "mul":
                new["T"] = joint(theta, lambda i, x: comb(own(i), x["mask"][:-e]) + x["mask"][-e:])
                new["mask"] = np.stack([mix([pow(i, g, Q) for i in pts], [x["mask"][:-e] for x in pts.values()]) for g in range(N - F)], 1).ravel()[:len(op[1])]
            else:
                new["T"] = joint(theta, lambda i, x: comb(own(i), x["bit"]) + x["mask"])
                w, used = s.width(st), {i: 0 for i in ALL}
                B = zeros(len(op[1]), F + 1, w)
                for n, lst in enumerate(s.lists(c, st)):
                    for k, i in enumerate(lst):
                        B[n, k], used[i] = pts[i]["bit"][w * used[i]:w * used[i] + w], used[i] + 1
                new["B"] = (B[..., :23], B[..., 23].sum(1) % Q if w == 24 else number(B).sum(1) % Q)
            if op[0] == "bits":
                th, gam = powers(k_("theta U", V, s.form("U theta", heads)), N), {i: k_("gamma U", s.form("U own gamma", V, seen), i, s.form("U gamma header", L["H"][i])) for i in pts}
                sq = lambda x: (x * x - x).reshape(-1, w)[:, :23].ravel() % Q
                from0 = lambda g, v: comb(g, v[1:]) + np.eye(e, dtype=np.int64)[0] * v[:1].sum()
                new["T"] = np.append(new["T"], joint(th, lambda i, x: s.form("U from one", comb, from0)(gam[i], sq(x["bit"])) + s.form("U mask", x["bzero"], 0)))
                new["coins U"] = (th, gam)
        elif op[0] == "mul":
            v, m = back["values"], len(op[1])
            s.must(good(v, len(mine["v"])))
            s.need(range=v.min() >= 0 and v.max() < Q)
            new["phase"], sent = st["phase"] + [(mine["v"] - v) % Q], ((st["mask"] + v[:m]) % Q if m else v[:0], v[m:])
            late += [("T_fits", lambda: fits(L["T"], F))] * bool(m)
        elif op[0] == "check":
            if s.form("check %d" % op[1], True):      # the values of a check that is left out wait for the next one
                new["phase"] = []
                late += [("Q_fits", lambda: all(fits({i: x[e * h:e * h + e] for i, x in L["C"].items()}, 2 * F, True) for h in (0, 1)))]
        elif op[0] == "E":
            late, sent = [("E_fits", lambda: fits(L["E"], F))], at(dict(list(L["E"].items())[:F + 1]), 0)
        else:
            U, sent = {i: x[e:] for i, x in L["T"].items()}, st["B"]
            late += [("T_bits", lambda: fits({i: x[:e] for i, x in L["T"].items()}, F))]
            late += [("U_fits", lambda: fits(U, 2 * F)), ("U_zero", lambda: not at(U if "U fits" in s.net.drop else dict(list(U.items())[:2 * F + 1]), 0).any())]
        if not free:
            s.need(**dict(late))
        new["V"] = G("V", st["V"], seen)
        return new if new["plan"] else s.go(c, new, sent)

    @step("kid", "ctx", "msg", "a", "start", "rounds", "cookie", "rejections", "say?")
    def ask(s, kid, ctx, msg, a, start, rounds, cookie, rejections, say={}):
        s.must(kid in s.disk and type(a) is int and 0 <= a < CAP and (kid, ctx, msg) in s.yes and len(ctx) <= 255)
        rec, digest = s.disk[kid]
        s.must(G(s.form("digest seed", rec, {**rec, "seed": 0})) == digest)
        c = s.names(rec, say, ctx, msg, a)
        try:
            return s.answer(c, rec, ctx, msg, a, s.replay(c, a, start, rounds, cookie), rejections)
        except Lacks:
            return dict(lacks=True)

    def answer(s, c, rec, ctx, msg, a, st, rejections):
        if st["plan"][0] != ("end",):
            return dict({k: x for k, x in s.out(c, st).items() if k not in ("v", "own")}, cookie=s.cookie(c, a, st["r"], st["V"], "passed"))
        if s.failed(c, st):
            return dict(rejected=s.cookie(c, a, st["r"], st["V"], "rejected"))
        s.must(all(s.rejected(s.names(rec, {}, ctx, msg, b), b, rejections.get(b)) for b in range(a)))
        return dict(m=st["op"][1]["give"])

    def names(s, rec, say, ctx, msg, a):
        c = dict(rec, say=say, ver=G("ver", s.code, rec["form"]), move=s.code[1] or 0, mu=s.net.p.mu(s.net.p.pk(rec["rho"], rec["t"]), ctx, msg))
        return dict(c, label=G("label", *[s.form("zeta " + k, v) for k, v in (("ver", c["ver"]), ("kid", c["kid"]), ("mu", c["mu"]), ("attempt", a))]))

    def failed(s, c, st): return not st["op"][1]["ok"]
