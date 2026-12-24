"""Holders for large_forms_inputs.py. Each step takes one message and makes the tests of Tables A and C in proofs/seed-engine-large-forms.md.
A corrupt holder runs the same code and skips the tests under need() and keeps(). It still refuses a request that names what it does not hold, a reply to no batch or to a round other than the current or the previous one, and wrong names of fields or values. It takes a slice at any time on each wire that has a draft, and applies the lies that a play gives it.
"""
import copy
from functools import reduce

from _forms_program import *
from _inputs_kit import H, Party, Refused, step, xor

RULES, E = {}, RINGS["E"]
vals = lambda r, dom, x: G(r).values(x) if dom == "lanes" else G(r).slots(x)[..., :RINGS[r].w] if dom == "equal" else G(r).slots(x)
emb = lambda r, dom, v: v @ G(r).inn % RINGS[r].mod if dom == "lanes" else np.tile(v, K) % RINGS[r].mod if dom == "equal" else v % RINGS[r].mod
In = lambda r, v: mm(np.atleast_2d(v) % RINGS[r].mod @ G(r).inn % RINGS[r].mod, G(r).through(K, ()), RINGS[r].mod).reshape(-1, M, RINGS[r].w)
over = lru_cache(None)(lambda r, panel: RINGS[r].lagrange(G(r).p[list(panel)], G(r).a))
good = lambda x, shape, mod: isinstance(x, np.ndarray) and x.shape == tuple(shape) and x.min(initial=0) >= 0 and x.max(initial=0) < mod
total = lambda xs: reduce(xor, xs, bytes(32))


class Ctx:
    """What a program may read of the record. A copy in the request serves only if the rule that forms the value is dropped."""

    def __init__(s, mem, body, forms, keeps): s.mem, s.body, s.forms, s.keeps = mem, body, forms, keeps
    def rec(s, x): return s.mem["wires"][s.body["wires"][x]]
    def ring(s, x): return s.rec(x)["ring"]
    def dom(s, x): return s.rec(x)["dom"] if s.keeps("shape from the record") else s.body.get("dom", {}).get(x, s.rec(x)["dom"])
    def pos(s, a): return s.mem["addr"][a]["pos"] if s.keeps("position from the record") else s.body.get("pos", {}).get(a, s.mem["addr"][a]["pos"])
    def named(s, x): return {s.pos(a) for a in s.body["addrs"] if s.mem["addr"][a]["key"] == s.body["wires"][x]}


def mixed(pr, part):
    """Drafts or corrections of each pool, from those of all dealers."""
    out = {}
    for (r, kind), n in pr.pools.items():
        w, xs = RINGS[r].w, [part(("pool", r, kind), p) for p in range(M)]
        out[r, kind] = np.concatenate([mm(G(r).mix(), np.concatenate([x[t:t + w].reshape(w, -1) for x in xs]), RINGS[r].mod) for t in range(0, len(xs[0]), w)]).reshape((-1,) + xs[0].shape[1:])
    return out


@lru_cache(4096)
def basis(r, n, g):
    B, R = BIG[r], RINGS[r]
    nodes, z = B.up(np.array([R.at(m) for m in range(n)])), B.rnd((), "fold", r, g)
    top = [reduce(B.lm, [B.sub(z, nodes[m]) for m in range(n) if m != t]) for t in range(n)]
    return B.lm(np.array(top), low(r, n))


@lru_cache(None)
def low(r, n):
    B, R = BIG[r], RINGS[r]
    nodes = B.up(np.array([R.at(m) for m in range(n)]))
    return B.inv(np.array([reduce(B.lm, [B.sub(nodes[t], nodes[m]) for m in range(n) if m != t]) for t in range(n)]))


eq = lambda u: reduce(lambda t, a: np.stack([KK.lm(t, KK.add(a, KK.one)), KK.lm(t, a)], 1).reshape(-1, 9), u, KK.one[None])
MEMO = {}


def leaves(pr, rid, view, p, own_chi):
    """The factors w^eta + 1 and the places of the leaves of dealer p, and the root w^y. All are public."""
    key = H("leaves", rid, p, own_chi, view["coin", 0], view["coin", 1], [view["e", p, r] for r in pr.dealers[p]["rings"]])
    if key not in MEMO:
        eta, where, y, V = [], [], 0, G("E").V
        for r in pr.dealers[p]["rings"]:
            m, w, t, kb = SUMS[r]
            chi = chis(rid, view, r, own_chi)
            for i, tie in enumerate(pr.ties):
                for _, bits in [x for x in tie["numbers"] if x[0] == p and tie["ring"] == r]:
                    for v in range(V):
                        a = sum(c * int(l) for c, l in zip(chi, lam(rid, view, i, r)[:, v]))
                        eta += [(a << u) % ORDER for u in range(len(bits))]; where += [(x, 0, v) for x in bits]
            for x, n, c in ((("N", p, r), w, 1), (("k", p, r), kb, m)):
                eta += [-chi[u // n] * c * (1 << u % n) % ORDER for u in range(t * n)]; where += [(x, u // V, u % V) for u in range(t * n)]
            y += sum(c * (int(a) - m) for c, a in zip(chi, view["e", p, r]))
        MEMO[key] = KK.add(gpow(eta), KK.one), where, gpow([y % ORDER])[0]
    return MEMO[key]


chis = lambda rid, view, r, own: [int.from_bytes(H("coin", rid, 1, view["coin", 1], r if own else "", u)[:16], "little") % ORDER for u in range(SUMS[r][2])]
lam = lambda rid, view, i, r: RINGS[r].rnd((SUMS[r][2], G("E").V), "coin", rid, 0, view["coin", 0], i) % SUMS[r][0]


def walk(depth, root, g, p, part):
    """The steps of a tree. part(at, k, i, u, s) gives the listed pair. Gives the rows A B = c, the last claim and its point."""
    c, cc, u, h, at, rows = [], root, [], g, 0, []
    for k in range(depth):
        pt = []
        for i in range(k + 1):
            e = part(at, k, i, u, pt); h = H("link", g, p, at, h, e); z = KK.rnd((), "tree coin", h)
            a, b = (2 * (at // K), at % K), (2 * (at // K) + 1, at % K); at += 1
            if i < k:
                f1, f2 = KK.add(u[i], z), KK.add(u[i], KK.lm(z, z)); pt.append(z)
                c += [(f1, *a), (f2, *b)]; cc = KK.add(cc, KK.add(KK.lm(f1, e[0]), KK.lm(f2, e[1])))
            else:
                rows.append(((a, b), [(e[1], *a), (e[0], *b)] + c, KK.add(KK.lm(e[0], e[1]), cc)))
                f1 = KK.add(z, KK.one); c, cc, u = [(f1, *a), (z, *b)], KK.add(KK.lm(f1, e[0]), KK.lm(z, e[1])), pt + [z]
    return rows, c, cc, u


class Holder(Party):
    def __init__(s, net, j, keys, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.key, s.store, s.lie, s.peek = j, keys, dict(profiles={}, lasting={}), {}, None
        s.mem = dict(salt=None, batches={}, wires={}, addr={})

    def on(s, rule):
        """A rule that shapes messages or rows. Corrupt parties follow it too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def do(s, name, b, x): return s.lie[name](s, b, x) if name in s.lie else x

    def restart(s, copy_=None): s.mem = dict(salt=None, batches={}, wires={}, addr={}) if s.keeps("restart") or copy_ is None else copy.deepcopy(copy_)

    @step("kid")
    def salt(s, kid):
        s.mem["salt"] = kid, s.fresh(64)
        return s.mem["salt"][1]

    @step("kid", "salts", "body")
    def request(s, kid, salts, body):
        mem, forms = s.mem, s.store["profiles"][kid]
        if body["rule"] not in forms["rules"] or any(x not in mem["wires"] for x in body["wires"].values()) or any(a not in mem["addr"] or mem["addr"][a]["key"] not in body["wires"].values() for a in body["addrs"]):
            raise Refused("held")
        s.need(salt=len(salts) == M and mem["salt"] == (kid, salts[s.j]), same_key=all(mem["wires"][x]["kid"] == kid for x in body["wires"].values()),
               an_address_of_each=set(body["wires"].values()) <= {mem["addr"][a]["key"] for a in body["addrs"]},
               address_once=len(set(body["addrs"])) == len(body["addrs"]), free=all(mem["addr"][a]["state"] == "free" for a in body["addrs"]))
        ctx = Ctx(mem, body, forms["forms"], s.keeps if not s.corrupt else s.on)
        pr = RULES[body["rule"]](ctx, **body["args"]).finish(s.on)
        table_b(s, pr, ctx)
        rid, mem["salt"] = H("name", kid, salts, body), None
        for a in body["addrs"]:
            mem["addr"][a]["state"] = rid if s.keeps("lock") else "free"
        b = mem["batches"][rid] = dict(pr=pr, rid=rid, kid=kid, body=body, g=rid, at=0, pt={}, own={}, full={}, corr={}, view={}, priv={}, rows={r: [] for r in RINGS}, wrows=[], sent={}, st={})
        for x, w in pr.w.items():
            if w["how"] in ("carried", "lasting"):
                rec = mem["wires"][body["wires"][x]] if w["how"] == "carried" else s.store["lasting"][kid, x]
                b["pt"][x], b["own"][x] = rec["pt"], rec.get("own")
        own, lists, draft = s.fresh(), {}, {}
        for label, r, kind, p, n in pr.deals:
            (S, piv, who, left), R = system(r, kind, p), RINGS[r]
            flow = lambda l: R.rnd((n, int((who == l).sum())), s.key[l if l != s.j else p] if (l, p) != (s.j, s.j) else own, "deal", rid, p, r, label)
            if p != s.j:
                draft[label, p] = flow(s.j).reshape(n, -1, R.w)
                continue
            st = np.zeros((n, len(who)), np.int64)
            for l in range(M): st[:, who == l] = flow(l)
            true = mm(st[:, piv], S, R.mod); st[:, who == p] = true[:, who == p]
            lists[label], draft[label, p] = (st - true)[:, left] % R.mod, true[:, who == p].reshape(n, -1, R.w)
            if label in pr.w:
                b["full"][label], b["corr"][label] = true.reshape(n, M, R.w), ((st - true) % R.mod).reshape(n, M, R.w)
                b["own"][label] = vals(r, pr.w[label]["dom"], b["full"][label])
        b["pool"], b["draft"] = mixed(pr, lambda label, p: draft[label, p]), {x: draft[x, w["owner"]][:, 0] for x, w in pr.w.items() if (x, w["owner"]) in draft}
        for x, w in pr.w.items():
            if "at" in w: b["draft"][x] = b["pool"][w["at"][:2]][w["at"][2]:w["at"][2] + w["n"], 0]
            if w["how"] in ("late", "returned"): b["draft"][x] = b["draft"][w["mask"]] if w["how"] == "late" else np.zeros((1, 1), np.int64)
            if w["owner"] == s.j and w["how"] in ("owned", "chosen"):
                add = np.zeros((w["n"], K * RINGS[w["ring"]].w), np.int64)
                if w["how"] == "chosen":
                    b["own"][x] = np.atleast_2d(s.do(x, b, w["fn"](s.env(b, w["reads"]))))
                    add = lists["slots", x] = (emb(w["ring"], w["dom"], b["own"][x]) - G(w["ring"]).slots(b["full"][x])) % RINGS[w["ring"]].mod
                s.mine(b, x, x, add)
        return dict(macs=s.macs(b, "join"), lists=lists)

    def mine(s, b, x, mask, add):
        """The owner forms the polynomial of its wire."""
        w = b["pr"].w[x]; g = G(w["ring"])
        b["full"][x] = (b["full"][mask] + g.poly(add, b["corr"][mask][:, list(w["turn"])].reshape(w["n"], -1), False, w["turn"])) % g.R.mod
        b["pt"][x] = b["full"][x][:, s.j]

    def env(s, b, reads): return {x: b["view"][x[1]] if x[0] == "view" else b["priv"][x[1]] if x[0] == "priv" else b["own"][x] for x in reads}
    def coef(s, b, c, r): return c if c is None else ((c[2] + c[3] * np.ravel(b["view"][c[1]])[:G(r).V]) if isinstance(c, tuple) else np.asarray(c)) % RINGS[r].mod

    def pt(s, b, x):
        w = b["pr"].w[x]
        return sum(c * s.pt(b, y) for c, y in w["parts"]) % RINGS[w["ring"]].mod if w["how"] == "sum" else np.ones((1, 1), np.int64) if w["how"] == "one" else b["pt"][x]

    def words(s, b, use, j, v):
        hows = {"echo 1": ("owned", "chosen") if s.on("words of the first echo") else (), "echo 2": ("late",) if s.on("words of the second echo") else ()}.get(use, ())
        xs = [x for x, w in b["pr"].w.items() if w["owner"] == j and w["how"] in hows]
        return [b["pt"][x] if v == s.j else s.peek(v, b["rid"], x) if s.corrupt else b["full"][x][:, v] for x in xs]

    def mac(s, b, use, j, v, more): return H(s.key[j if v == s.j else v], "mac", use, b["g"], j, v, s.words(b, use, j, v), more)
    def macs(s, b, use, more=None): return {v: s.mac(b, use, s.j, v, more) for v in range(M) if v != s.j}
    def summed(s, b, use, x, more=lambda j: None): return x == total(s.mac(b, use, j, s.j, more(j)) for j in range(M) if j != s.j)
    def pads(s, b, r, shape, name, panel=range(M)): return sum((1 if s.j < l else -1) * RINGS[r].rnd(shape, s.key[l], "pad", b["at"], b["g"], r, name) for l in panel if l != s.j) % RINGS[r].mod

    def term(s, b, pl):
        """The message at a kept or open place."""
        r, j = pl["ring"], s.j; R, g = RINGS[r], G(r)
        pro = lambda x, y: s.pt(b, x)[0] if y is None else R.mul(s.pt(b, x)[0], s.pt(b, y)[0])
        if pl["panel"] is None:
            form = sum(pro(x, y) if c is None else R.mul(In(r, s.coef(b, c, r))[0, j], pro(x, y)) for c, x, y in pl["terms"])
            at = pl.get("at") or b["pr"].w[pl["name"]]["at"]
            return (form - b["pool"][at[:2]][at[2], -1]) % R.mod
        L = over(r, tuple(pl["panel"]))[:, list(pl["panel"]).index(j)]
        read = lambda c, z: np.einsum("vsw,sw->v", pick(r, 1 if c is None else c), R.mul(L, z[None]))
        out = sum(read(s.coef(b, c, r), pro(x, y)) for c, x, y in pl["terms"]) - (read(None, b["draft"][pl["name"]][0]) if pl["kind"] == "keep" else 0)
        return (out + s.pads(b, r, (g.V,), pl["name"], pl["panel"])) % R.mod

    def send(s, b, rnd):
        pr, out = b["pr"], dict(macs=s.macs(b, "echo 1") if rnd == 2 else None, terms={}, pub={}, late={})
        for pl in [x for x in pr.places if x["rnd"] == rnd]:
            x = pl["name"]
            if pl["kind"] in ("keep", "open") and (pl["panel"] is None or s.j in pl["panel"]):
                out["terms"][x] = s.term(b, pl)
            elif pl.get("owner") == s.j:
                v = np.atleast_2d(s.do(x, b, pl["fn"](s.env(b, pl["reads"]))))
                if pl["kind"] == "note":
                    out["pub"][x] = v[0]
                    continue
                w = pr.w[x]; b["own"][x], e = v, (v - b["own"][w["mask"]]) % RINGS[w["ring"]].mod
                out["pub" if pl["kind"] == "list" else "late"][x] = e
                if pl["kind"] == "late":
                    s.mine(b, x, w["mask"], emb(w["ring"], w["dom"], e))
                    if s.on("note of a late list"): out["pub"]["late note", s.j, rnd] = np.frombuffer(s.fresh(), np.uint8).astype(np.int64)
        if pr.ties: s.link(b, rnd - pr.r1, out)
        b["sent"] = out["pub"]
        return out

    def link(s, b, i, out):
        pr, V, d = b["pr"], G("E").V, b["pr"].dealers.get(s.j)
        panel = tuple(pr.opt.get("coin panel", range(M)))
        if i in (1, 3) and s.j in panel:
            out["terms"]["coin", i // 2] = KK.add(KK.sl(over("E", panel)[0, panel.index(s.j)], KK.pack(b["pt"]["coin", i // 2])), KK.pack(s.pads(b, "E", (9, 8), "coin", panel)))
        for r in d["rings"] if d and i == 2 else ():
            m, w, t, kb = SUMS[r]
            Z = [sum(int(l[v]) * int(b["own"][x][0, v]) << u for n, tie in enumerate(pr.ties) if tie["ring"] == r for l in [lam(b["rid"], b["view"], n, r)[a]] for p, bits in tie["numbers"] if p == s.j
                     for u, x in enumerate(bits) for v in range(V)) for a in range(t)]
            N = [sum(int(x) << u for u, x in enumerate(b["own"]["N", s.j, r].ravel()[a * w:(a + 1) * w])) for a in range(t)]
            e = s.do(("e", r), b, [(z - int(n)) % m for z, n in zip(Z, b["own"]["nu", s.j, r].ravel())])
            k = s.do(("k", r), b, [((z - a - n) // m + 1) % (1 << kb) for z, a, n in zip(Z, e, N)])
            b["own"]["k", s.j, r] = np.resize(np.r_[[x >> u & 1 for x in k for u in range(kb)], np.zeros(-t * kb % V, np.int64)], (-(-t * kb // V), V))
            out["pub"]["e", s.j, r], out["pub"]["k", s.j, r] = [int(a) for a in e], (b["own"]["k", s.j, r] - b["own"]["mask", "k", s.j, r]) % 2
        if d and i == 4:
            coef, where, root = leaves(pr, b["rid"], b["view"], s.j, s.on("an exponent for each sum"))
            beta = np.array([b["own"][x][n, v] for x, n, v in where], np.uint8)
            layers = [np.r_[KK.add(coef * beta[:, None], KK.one), np.tile(KK.one, ((1 << d["depth"]) - len(beta), 1))]]
            for _ in range(d["depth"]): layers.insert(0, KK.lm(layers[0][0::2], layers[0][1::2]))
            mask, sent, AB = KK.pack(b["own"]["tree", s.j].reshape(-1, 9, K, 8)), [], []
            def part(at, k, i, u, pt):
                if i == 0: AB[:] = layers[k + 1][0::2], layers[k + 1][1::2]
                else: AB[:] = [KK.add(X[:len(X) // 2], KK.lm(pt[-1], KK.add(X[:len(X) // 2], X[len(X) // 2:]))) for X in AB]
                A, B = AB
                if i < k:
                    n, w = len(A) // 2, eq(u[i + 1:]); dA, dB = KK.add(A[:n], A[n:]), KK.add(B[:n], B[n:])
                    A, B = [KK.sum(KK.lm(w, KK.add(KK.lm(A[:n], dB), KK.lm(dA, B[:n]))))], [KK.sum(KK.lm(w, KK.lm(dA, dB)))]
                sent.append(KK.sub(np.array([A[0], B[0]]), mask[[2 * (at // K), 2 * (at // K) + 1], :, at % K]))
                return sent[-1]
            walk(d["depth"], root, b["g"], s.j, part)
            out["pub"]["tree", s.j] = np.array(sent)

    # ---- replies
    @step("rid")
    def timeout(s, rid):
        b = s.mem["batches"].pop(rid, None)
        for a in b["body"]["addrs"] if b else ():
            if s.mem["addr"][a]["state"] in (rid, "free"):
                s.mem["addr"][a]["state"] = "dropped" if s.keeps("drop at fail") else "free"

    @step("rid", "at", "sum", "pub", "slices", "priv")
    def reply(s, rid, at, sum, pub, slices, priv):
        b = s.mem["batches"].get(rid)
        if b is None:
            raise Refused("held")
        try:
            if at == b["at"] - 1 and not s.keeps("one reply") and "before" in b:
                b = s.mem["batches"][rid] = b["before"]
            if at != b["at"]:
                raise Refused("one reply")
            if not s.keeps("one reply"):
                b["before"] = dict(copy.deepcopy({k: v for k, v in b.items() if k not in ("before", "pr")}), pr=b["pr"])
            return s.take(b, b["pr"].phases[at], sum, pub, slices, priv)
        except Refused:
            s.timeout(rid=rid)
            raise

    def take(s, b, ph, mac, pub, slices, priv):
        pr, rnd = b["pr"], 1 if ph == "deal" else ph
        if ph in ("deal", 2, "echo"):
            use = {"deal": "join", 2: "echo 1", "echo": "echo 2"}[ph]
            s.need(**{"sum_of_" + use.replace(" ", "_"): lambda: s.summed(b, use, mac)})
        due = {x for x in pr.sliced(rnd) if s.j not in pr.w[x]["turn"] and pr.w[x]["owner"] != s.j}
        mine = {x for x in slices if pr.w[x]["owner"] == s.j}
        s.need(own_slice=not mine, slices_in_their_round=set(slices) - mine == due and mine <= set(pr.sliced(rnd)),
               form_of_slices=all(good(v, b["draft"][x].shape, RINGS[pr.w[x]["ring"]].mod) for x, v in slices.items()))
        for x in pr.sliced(rnd):
            if pr.w[x]["owner"] != s.j: b["pt"][x] = b["draft"][x]
        for x, v in slices.items():
            b["pt"][x] = (b["draft"][x] + np.resize(v, b["draft"][x].shape)) % RINGS[pr.w[x]["ring"]].mod
        if isinstance(rnd, int):
            s.program(b, rnd, pub, priv)
        else:
            s.need(fields=not priv)
        if ph == "notes":
            s.need(note_of_the_check=len(pub["notes"]) == M and pub["notes"][s.j] == b["sent"])
        if ph in ("form", "last"):
            deg, own = D if ph == "form" else f, b["sent"]
            seen = {r: mm(pub["pts"][r].reshape(len(x), -1), G(r).through(0, tuple(range(deg + 1))), RINGS[r].mod).reshape(len(x), M, -1) for r, x in own.items()}
            s.need(**{"own_point_at_" + ph: all((seen[r][:, s.j] == own[r]).all() for r in own), "MACs_at_" + ph: lambda: s.summed(b, ph, mac, lambda j: [seen[r][:, j] for r in own])})
        if ph == "last":
            s.need(last_sum=not any(BIG[r].add(BIG[r].pack(G(r).slots(seen[r])[:, :RINGS[r].w]), b["view"]["blind"][r]).any() for r in seen))
            return s.passed(b)
        b["g"], b["at"] = H("chain", b["at"], b["g"], pub), b["at"] + 1
        if not isinstance(rnd, int):
            b["view"][ph] = pub
        nxt = pr.phases[b["at"]]
        return s.send(b, nxt) if isinstance(nxt, int) else s.check(b, ph, nxt)

    def program(s, b, rnd, pub, priv):
        pr, now, i = b["pr"], [x for x in b["pr"].places if x["rnd"] == rnd], rnd - b["pr"].r1 if b["pr"].ties else 0
        want = {pl["name"]: (lambda v, pl=pl: good(v, (G(pl["ring"]).V,), RINGS[pl["ring"]].mod)) for pl in now if pl["kind"] == "open" and (pl["to"] == "all" or not s.on("c is private"))}
        want.update({pl["name"]: (lambda v, w=pr.w[pl["name"]]: good(v, (w["n"], 1 if w["dom"] == "equal" else G(w["ring"]).V), RINGS[w["ring"]].mod)) for pl in now if pl["kind"] == "list"})
        want.update({pl["name"]: (lambda v: True) for pl in now if pl["kind"] in ("note", "choice")})
        want.update({("late note", pl["owner"], rnd): (lambda v: good(v, (32,), 256)) for pl in now if pl["kind"] == "late" and s.on("note of a late list")})
        want.update({("coin", i // 2): lambda v: good(v, (9,), 256) for _ in range(i in (1, 3))})
        for p, d in pr.dealers.items():
            want.update({(x, p, r): (lambda v, x=x, p=p, r=r: len(v) == SUMS[r][2] if x == "e" else good(v, (pr.w[x, p, r]["n"], 8), 2)) for r in d["rings"] for x in "ek" if i == 2})
            want.update({("tree", p): lambda v, d=d: good(v, (d["depth"] * (d["depth"] + 1) // 2, 2, 9), 256) for _ in range(i == 4)})
        mine = {pl["name"]: [v for v, to in enumerate(pl["to"]) if to == s.j] for pl in now if pl["kind"] == "open" and pl["to"] != "all" and s.j in pl["to"]}
        if set(pub) != set(want) or set(priv) != set(mine):
            raise Refused("fields")
        same = lambda note: all(np.array_equal(pub[x], v) for x, v in b["sent"].items() if (isinstance(x, tuple) and x[0] == "late note") == note)
        s.need(form_of_replies=all(want[x](v) for x, v in pub.items()), own_lists=same(False), own_note=same(True),
               form_of_a_choice=all(good(pub[pl["name"]], (pl["n"],), 2) for pl in now if pl["kind"] == "choice"),
               range_of_e=all(0 <= a < SUMS[x[2]][0] for x, v in pub.items() if isinstance(x, tuple) and x[0] == "e" for a in v),
               form_under_c=all(good(priv[pl["name"]], (len(mine[pl["name"]]),), RINGS[pl["ring"]].mod) for pl in now if pl["name"] in mine))
        b["view"].update(pub); b["priv"].update(priv)
        for x, w in pr.w.items():
            if w["how"] == "listed" and w["rnd"] == rnd: b["pt"][x] = (b["pt"][w["mask"]] + In(w["ring"], np.tile(pub[x], K) if w["dom"] == "equal" else pub[x])[:, s.j]) % RINGS[w["ring"]].mod
        if i == 4: b["link"] = b["g"]

    def rows(s, b):
        """All rows, on the points that the party holds when the notes have come."""
        pr, rows, wrows, view = b["pr"], {r: [] for r in RINGS}, [], b["view"]
        terms = lambda x: [(s.pt(b, u)[0], v if v is None else s.pt(b, v)[0], pick(x["ring"], 1 if c is None else s.coef(b, c, x["ring"]))) for c, u, v in x["terms"]]
        const = lambda x, less=0: (np.zeros(G(x["ring"]).V, np.int64) + s.coef(b, x["const"], x["ring"]) - less) % RINGS[x["ring"]].mod
        for pl in pr.places:
            if pl["kind"] == "keep" and s.on("rows of kept places"): rows[pl["ring"]].append((terms(pl) + [(b["pt"][pl["name"]][0], None, pick(pl["ring"], -1))], const(pl)))
            if pl["kind"] == "open" and pl["to"] == "all" and s.on("rows of open places"): rows[pl["ring"]].append((terms(pl), const(pl, view[pl["name"]])))
        for cl in pr.claims:
            if s.on("rows of claims"): rows[cl["ring"]].append((terms(cl), const(cl)))
        for x, w in pr.w.items():
            U = off(w["ring"], w["dom"], w["single"])
            if x in pr.sliced(w["rnd"]) and len(U) and (w["how"] != "late" or s.on("domain of a late input")): rows[w["ring"]] += [([(y, None, U)], np.zeros(len(U), np.int64)) for y in b["pt"][x]]
        for r in {t["ring"] for t in pr.ties}:
            (m, _, t, _), row = SUMS[r], []
            c = np.array([sum(view["e", p, r][u] for p, d in pr.dealers.items() if r in d["rings"]) % m for u in range(t)])
            row += [(b["pt"]["nu", p, r][u // K], None, np.eye(t * K, dtype=np.int64)[u * K + u % K].reshape(t, K, 1)) for p, d in pr.dealers.items() if r in d["rings"] for u in range(t)]
            for n, tie in enumerate(pr.ties):
                if tie["ring"] == r:
                    l = lam(b["rid"], view, n, r); c = (c - l @ (np.zeros(8, np.int64) + s.coef(b, tie["const"], r)) % m) % m
                    row += [(s.pt(b, x)[0], None, (-l[:, lane::4] * (1 if cf is None else s.coef(b, cf, r)) % m)[..., None]) for lane, side in tie["side"].items() for cf, x in side]
            if s.on("row of the ties"): rows[r].append((row, c))
        wrows += [([], [(KK.one, KK.pack(b["pt"]["coin", i]), 0)], [], view["coin", i]) for i in range(2 * bool(pr.ties)) if s.on("rows of coins")]
        for p, d in pr.dealers.items():
            coef, where, root = leaves(pr, b["rid"], view, p, s.on("an exponent for each sum"))
            key = H("walk", b["link"], p, root, coef, view["tree", p])
            if key not in MEMO:
                out = walk(d["depth"], root, b["link"], p, lambda at, *_: view["tree", p][at]); MEMO[key] = out + (KK.lm(eq(out[3])[:len(coef)], coef),)
            steps, c, cc, _, cf = MEMO[key]
            pts = KK.pack(b["pt"]["tree", p].reshape(-1, 9, 8))
            wrows += [([(pts[x[0]], pts[y[0]], x[1])], [(a, pts[w], sl) for a, w, sl in ts], [], k) for (x, y), ts, k in steps]
            th = np.array([E.OUT[:, v % 4] @ E.dual % 2 for v in range(4)])
            tr = [(cf[at], E.mul(np.array([b["pt"][where[i][0]][where[i][1]] for i in at]), th[[where[i][2] % 4 for i in at]]), sl) for sl in range(K) for at in [[i for i, x in enumerate(where) if x[2] // 4 == sl]]]
            wrows.append(([], [(a, pts[w], sl) for a, w, sl in c], tr, KK.add(cc, KK.one)))
        return rows, wrows

    def check(s, b, done, nxt):
        """Sections 3 of the engine, on the points of one party. Arrays keep an axis of length one for the party."""
        pr, j, st, out = b["pr"], s.j, b["st"], {}
        if nxt == "notes":
            b["sent"] = s.fresh()
            return dict(note=b["sent"])
        wide = lambda r, x: BIG[r].pack(x.reshape(RINGS[r].e, RINGS[r].w, 1, RINGS[r].w).transpose(2, 3, 0, 1))
        if done == "notes":
            rows, wrows = s.rows(b)
            for r in pr.rings:
                R, B, L = RINGS[r], BIG[r], G(r).L[:, [j]]
                a, a2 = B.rnd((len(rows[r]),), "rows", r, b["g"]), B.rnd((max([len(U) for ts, _ in rows[r] for _, _, U in ts] + [1]),), "values", r, b["g"])
                size = int(np.prod(pr.levels[r])); X, Y, Z, parts, at, groups = B.zero(size, 1, R.w), B.zero(size, 1, R.w), B.zero(), [], 3, {}
                Y[0], Y[2] = B.right(R.one[None]), wide(r, b["pt"]["y0", r])
                parts.append(([1], np.array([B.left(B.one)] * K), wide(r, b["pt"]["x0", r])[None]))
                for i, (ts, c) in enumerate(rows[r]):
                    for x, y, U in ts: groups.setdefault((U.shape, U.tobytes(), y is None), []).append((i, x[None], y, U))
                    if c.any(): Z = B.sub(Z, B.lm(a[i], B.sum(B.tens(c[:, None] % R.mod, a2[:len(c)])[:, 0])))
                for ts in groups.values():
                    U = ts[0][3]; th, pts = B.sum(B.tens(U @ R.dual % R.mod, a2[:len(U), None])), B.tens(np.array([t[1] for t in ts]), a[[t[0] for t in ts]][:, None])
                    if ts[0][2] is None:
                        parts.append(([0], th, B.sum(pts)[None]))
                    else:
                        ids = list(range(at, at + len(ts))); at += len(ts); parts.append((ids, th, pts)); Y[ids] = B.right(np.array([t[2][None] for t in ts]))
                slot, lin = lambda sl, v: np.array([v if t == sl else 0 * v for t in range(K)]), [B.zero() for _ in range(K)]
                for i, (pairs, ts, traces, c) in enumerate(wrows if r == "E" else ()):
                    om = B.rnd((), "whole", i, b["g"]); Z = B.sub(Z, B.lm(om, c))
                    for A, A2, sl in pairs: parts.append(([at], slot(sl, B.lw(om, B.eps)), B.left(A[None])[None])); Y[at] = B.wm(B.eps, B.left(A2[None])); at += 1
                    for sl in range(K):
                        here = [t for t in ts if t[2] == sl]
                        if here: lin[sl] = B.add(lin[sl], B.lm(om, B.sum(B.lm(np.array([t[0] for t in here]), np.array([t[1] for t in here])))))
                    for cf, x, sl in traces: parts.append(([0], slot(sl, B.left(om)), B.sum(B.tens(x[:, None], cf[:, None]))[None]))
                parts += [([0], slot(sl, B.eps), B.left(lin[sl][None])[None]) for sl in range(K) if r == "E" and wrows]
                for ids, th, pts in parts: X[ids] = B.add(X[ids], B.wm(pts, B.sum(B.sw(L, th[:, None]))[None]))
                st[r] = dict(X=X, Y=Y, Z=B.sl(L[0], Z), c=np.tile(B.one, (size, 1)), parts=parts, at=np.arange(size))
        for r in pr.rings:
            R, B, L, a, bs = RINGS[r], BIG[r], G(r).L[:, [j]], st[r], pr.levels[r]
            if done[0] == "level" and done[1] < len(bs):
                n = bs[done[1]]; small, large = basis(r, n, b["g"]), basis(r, 2 * n - 1, b["g"])
                fold = lambda V: B.sum(B.lm(small[:, None, None, None], V.reshape((n, -1) + V.shape[1:])))
                kept = B.add(a["keep"], B.sl(L[0][None], b["view"][done][r][:, None])); kept = np.r_[[B.sub(a["Z"], B.sum(kept[:n - 1]))], kept]
                m = len(a["X"]) // n
                a.update(X=fold(a["X"]), Y=fold(a["Y"]), Z=B.sum(B.lm(large[:, None], kept)), c=B.lm(a["c"], small[a["at"] // m]), at=a["at"] % m)
            if nxt[0] == "level" and nxt[1] < len(bs):
                n, first = bs[nxt[1]], sum(-(-(2 * x - 2) // K) for x in bs[:nxt[1]])
                lag, cut = nodes(r, n), lambda V: V.reshape((n, -1) + V.shape[1:])
                ext = lambda V, m: cut(V)[m + 1] if m + 1 < n else B.sum(B.lm(lag[m][:, None, None, None], cut(V)))
                masks = B.pack(b["pt"]["masks", r].reshape(-1, 1, R.e, R.w))
                a["keep"] = np.array([B.sl(L[m % K], masks[first + m // K]) for m in range(2 * n - 2)])
                term = np.array([B.sum(B.txy(ext(a["X"], m), ext(a["Y"], m))) for m in range(2 * n - 2)])
                out[r] = B.add(B.sub(term, a["keep"])[:, 0], B.pack(s.pads(b, r, (2 * n - 2, R.e, R.w), "level")))
            if nxt == "form":
                xs = []
                for x, w in pr.w.items():
                    if w["ring"] == r and x in pr.sliced(w["rnd"]) and x != ("by", r) and (w["how"] not in ("late", "returned") or s.on("form of %s wires" % w["how"])):
                        xs += [b["pt"][x]] + [b["pt"][x] @ R.mat(G(r).p[j]) % R.mod] * w["single"]
                xs = np.concatenate(xs)
                y = B.bits(B.add(B.pack(b["pt"]["by", r]), B.sum(B.lm(B.up(xs), B.rnd((len(xs),), "form", r, b["view"]["form coin"])))))
                at = pr.opt["cover", r]
                out[r] = y, (B.bits(a["Y"][0]).transpose(2, 3, 0, 1).reshape(-1, R.w) - b["pool"][at[:2]][at[2]:at[2] + R.e * R.w, 0]) % R.mod
            if nxt == "blind":
                W = B.neg(B.lw(a["Z"], B.eps))
                for ids, th, pts in a["parts"]: W = B.add(W, B.wm(B.sum(B.lm(a["c"][ids][:, None, None], pts)), B.sum(B.sw(L, B.wm(b["view"]["form"]["shown"][r], th)[:, None]))))
                out[r] = B.add(B.sub(B.txy(wide(r, b["pt"]["beta", r]), W), B.sl(L[0], B.pack(b["pt"]["mu", r])[None]))[0], B.pack(s.pads(b, r, (R.e, R.w), "blind")))
        if nxt == "echo":
            b["view"]["form coin"] = b["g"]
            return dict(macs=s.macs(b, "echo 2"))
        if nxt in ("form", "last"):
            b["sent"] = {r: out[r][0] if nxt == "form" else b["pt"]["mu", r] for r in pr.rings}
            return dict(macs=s.macs(b, nxt, list(b["sent"].values())), pts=b["sent"], open={r: x[1] for r, x in out.items()})
        return dict(terms=out)

    def passed(s, b):
        mark = s.keeps("mark at pass") and (any(w["how"] == "lasting" for w in b["pr"].w.values()) or any(s.mem["wires"][x]["mark"] for x in b["body"]["wires"].values()))
        for x, o in b["pr"].outs.items():
            w = b["pr"].w[x]
            s.mem["wires"][b["g"], x] = dict(ring=w["ring"], dom=w["dom"], pt=s.pt(b, x), kid=b["kid"], own=b["own"].get(x), all=set(o["addresses"].values()), mark=mark, owner=o["owner"])
            for a, v in o["addresses"].items():
                if o["given"] is None or b["view"][o["given"]][v] != 1: s.mem["addr"][b["rid"], a] = dict(key=(b["g"], x), pos=v, state="free")
        for a in b["body"]["addrs"]: s.mem["addr"][a]["state"] = "bound" if s.keeps("bind at pass") else "free"
        del s.mem["batches"][b["rid"]]
        return dict(passed=b["g"])


@lru_cache(None)
def nodes(r, n):
    R = RINGS[r]; xs = np.array([R.at(m) for m in range(2 * n - 1)])
    return BIG[r].up(R.lagrange(xs[:n], xs[1:]))
