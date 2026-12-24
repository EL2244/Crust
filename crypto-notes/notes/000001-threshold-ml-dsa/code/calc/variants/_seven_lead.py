"""Drivers of sessions for stateless_seven_inputs.py: the tools of a lying coordinator, liars, and an honest coordinator with part of the tests of Table C."""
from _seven_parties import *


class Scene:
    """The parties 0 to f - 1 are corrupt. book keeps cookies and tags on facts, as a coordinator does."""

    def __init__(sc, w, approved=(), make=None):
        sc.w, sc.C, sc.book = w, tuple(range(w.f)), {}
        sc.ms = [(make or Member)(w, i, approved, True) if i < w.f else Member(w, i, approved) for i in range(w.N)]
        sc.honest, sc.ghost = [m.i for m in sc.ms[w.f:]], Holder(w, None, sc.C)

    def allow(sc, *msgs):
        for m in sc.ms:
            m.approved.update(msgs)

    def note(sc, msg, l, given):
        for fact, cookie, tags in given:
            sc.book.setdefault(msg, {}).setdefault(fact, {})[l] = cookie, tags

    def facts(sc, msg, i): return {fact: (by.get(i, (None,))[0], [(l, x[1][i]) for l, x in by.items() if l != i]) for fact, by in sc.book.get(msg, {}).items()}
    def hidden(sc, mu, nu): return next(j for j, (_, Us) in enumerate(sc.w.groups(sc.w.shift(mu, nu))) if sc.C in Us)


def decode(points, f, need):
    """The first polynomial through f + 1 of these points that need of them fit. For need up to f + 1 it runs through the first f + 1 points."""
    for first in combinations(points, f + 1):
        poly = {l: points[l] for l in first}
        if need <= f + 1 or sum(equal(at(poly, l + 1), v) for l, v in points.items()) >= need:
            return poly


class Drive:
    """One session. Each method asks parties and keeps what they send."""

    def __init__(d, sc, msg, items, form="tree", who=None, need=None, **more):
        d.sc, d.w, d.msg, d.items, d.more, d.who, d.need = sc, sc.w, msg, items, more, list(range(sc.w.N)) if who is None else who, need or sc.w.f + 1
        d.kind, d.form, d.links, d.passed, d.took, d.kept, d.replies, d.windows, d.bits, d.facts = "attempts" if type(items[0]) is tuple else "nonces", form, {}, {}, {}, {}, [], [], [], sc.facts
        g = {x[1]: np.frombuffer(x[2], np.uint8).astype(np.int64) for x in sc.book.get(msg, {}) if x[0] == "g"}
        d.c = Session(d.w, more.get("mu") or d.w.mu(msg), d.kind, items, form, more.get("shift"), more.get("wide", d.w.wide), g)
        d.formed, d.lead = False, None      # an honest coordinator keeps only the facts that it forms, and it names senders
        d.pairs = [(nu, j) for nu in d.c.nonces for j in range(d.w.n)]

    def ask(d, name, who=None, facts=True, **f):
        """f may hold functions of the receiver."""
        out = {}
        for i in d.who if who is None else who:
            x = getattr(d.sc.ms[i], name)(msg=d.msg, kind=d.kind, items=d.items, form=d.form, **d.more, **(dict(facts=d.facts(d.msg, i)) if facts else {}), **{k: v(i) if callable(v) else v for k, v in f.items()})
            if x is not None:
                out[i] = x
        return out

    def knowers(d, nu, j): return d.c.groups(nu)[j][0]
    def voice(d, l, x, i): return (l, x["sig"], d.w.ids[l][1]) if x.get("sig") else (l, x["tags"][i])

    def enter(d, sign=False):
        got = d.ask("enter", pairs=lambda i: [p for p in d.pairs if i in d.knowers(*p)], sign=sign)
        d.said = {p: {l: x[p] for l, x in got.items() if p in x} for p in d.pairs}
        d.entries = [[None] * d.w.n for _ in d.items]
        for p, by in d.said.items():
            d.put(*p, by[max(by)]["entries"] if by else None)
        return all(d.said.values())

    def put(d, nu, j, e):
        for p, x in zip([p for p, y in enumerate(d.items) if nonce_of(y) == nu], e or ()):
            d.entries[p][j] = x

    def window(d, W, t, short=False): return [tuple(W[:d.w.f + 1]) if s is not None and (short or not p) else tuple(W) for p, s in zip(*d.c.add.shape[t])]

    def add(d, W=None, bend=None, upto=None, short=False):
        W = W or d.who[:2 * d.w.f + 1]
        for t in range(len(d.replies), len(d.c.add.shape) if upto is None else upto):
            win = d.window(W, t, short)
            got = d.ask("round", W, entries=d.entries, replies=d.replies, windows=win)
            if len(got) < len(W):
                d.absent = set(W) - set(got)
                return False
            o = total(list(got.values()))
            d.replies, d.windows, d.bits = d.replies + [bend(t, o) if bend else o], d.windows + [win], d.bits + [got]
        return True

    def whole(d): return dict(entries=d.entries, replies=d.replies)

    def prove(d, sign=False, sums=None):
        """sums holds the sums of an earlier round, which stand in place of the new ones."""
        d.proofs = d.ask("prove", sorted({l for x in d.windows for W in x for l in W}), windows=d.windows, sign=sign, **d.whole())
        d.sums = sums or {l: x["sum"] for l, x in d.proofs.items()}
        d.ends = d.ask("ends", windows=d.windows, sums=d.sums, tags=lambda i: {l: d.voice(l, x, i) for l, x in d.proofs.items() if l != i}, **d.whole())

    def vouches(d, i): return {p: ([d.voice(l, x, i) for l, x in by.items() if l != i], None) for p, by in d.said.items()}

    def check(d, vouches=None):
        d.passed |= d.ask("check", windows=d.windows, sums=d.sums, ends=lambda i: [(l, x[i]) for l, x in d.ends.items() if l != i], vouches=vouches or d.vouches, links=lambda i: {p: x[i] for p, x in d.links.items() if i in x}, **d.whole())
        return d.passed

    def hand(d, got):
        """The opening for each receiver, and the values at 0."""
        poly = decode({l: x["points"] for l, x in got.items()}, d.w.f, d.need)
        if poly is None:
            return None, None
        if d.lead and d.w.has("points off the polynomial name their sender"):
            d.lead.named |= {l for l, x in got.items() if not equal(at(poly, l + 1), x["points"])}
        return lambda i: dict(points={l: vec(*at(poly, l + 1)) for l in [l for l in range(d.w.N) if l != i][:d.w.f]}, tags=[(l, x["tags"][i]) for l, x in got.items() if l != i]), at(poly, 0)

    def link(d, j, covers, p, proof=None):
        """Gives the message and the opened values, and keeps the cookies of those that pass."""
        proof = proof or d.ask("compose", [p], entries=d.entries, j=j, covers=covers, sign=False).get(p)
        if proof is None:
            return None, None
        f = dict(entries=d.entries, j=j, covers=covers, p=p, message=proof["message"], tag=lambda i: d.voice(p, proof, i) if i != p else None)
        opening, x = d.hand(d.ask("show", **f))
        for i, cookie in d.ask("accept", opening=opening, **f).items() if opening else ():
            d.links.setdefault((nonce_of(covers[0]), j), {}).setdefault(i, []).append((covers, cookie))
        return proof["message"], x

    def unmask(d):
        opening, x = d.hand(d.ask("unmask", facts=False, passed=lambda i: d.passed.get(i), **d.whole()))
        if opening is None:
            return None
        d.tops = d.c.tops(d.replies, x[0])
        for i, y in d.ask("tops", facts=False, passed=lambda i: d.passed.get(i), opening=opening, **d.whole()).items():
            d.took[i] = y["tops"], y["cookie"]
            d.sc.note(d.msg, i, [z for z in y["facts"] if not d.formed or z[0] in [("g", nu, g.astype(np.uint8).tobytes()) for nu, g in zip(d.items, d.tops)]])
        return d.tops

    def run(d, **k):
        """Steps 1 to 5 in calm."""
        if d.enter() and d.add(**k):
            d.prove()
            d.check()
            return d.unmask()

    def late(d, name, item, who=None, **f): return d.ask(name, [i for i in (d.who if who is None else who) if i in d.took], took=lambda i: d.took[i], item=item, **d.whole(), **f)

    def open(d, part, item, test=True, **f):
        """Opens psi' (low) or psi (high), and keeps facts and passes."""
        f = (dict(kept=lambda i: d.kept.get(("low", item), {}).get(i)) if part == "high" else {}) | f
        d.sent = d.late(part, item, facts=part == "high", **f)
        opening, x = d.hand(d.sent)
        for i, y in d.late(part + "_test", item, facts=part == "high", opening=opening, **f).items() if opening and test else ():
            d.sc.note(d.msg, i, [y["fact"]] * (not d.formed or y["fact"][0] == (("low", *item) if part == "low" else ("nonce", item[0])))) if "fact" in y else d.kept.setdefault((part, item), {}).update({i: y["kept"]})
        return x and x[2]

    def release(d, item, copies=True, points=(), kept=None, **f):
        return d.late("release", item, kept=kept or (lambda i: d.kept.get(("high", item), {}).get(i)), copies=lambda i: [j for j in range(d.w.n) if copies and i in d.knowers(item[0], j)], points=list(points), **f)

    def triple(d, item, ps, got):
        """The signature from one copy of each group, an honest one if there is one."""
        by = [[l for l in got if j in got[l]] for j in range(d.w.n)]
        return all(by) and d.finish(item, ps, [got[x[-1]][j] for j, x in enumerate(by)])

    def finish(d, item, ps, parts):
        w1 = d.tops[d.items.index(item)]
        return d.w.triple(FI.challenge(d.c.mu, w1), w1, ps, d.c.g[item[0]], sum(x[0] for x in parts), sum(x[1] for x in parts))


class Liar(Member):
    """A corrupt party that tells the lies in w.lies. A lie is (step, kind) or (step, kind, party). After the step w.quits it is silent.
    The kind turn is true under a junk tag and false on a request to sign, and flee is false and silent on such a request. w.told holds the steps whose replies a lie changed, where turn, slip, mute and junk count only on a request to sign.
    The kind slip is as turn, but it signs its earlier hash."""

    def __getattribute__(s, name):
        f = super().__getattribute__(name)
        if name not in STEPS:
            return f

        def lie(**r):
            w, kind = s.w, {x[0]: x[1] for x in s.w.lies if s.i in x[2:] or len(x) == 2}.get(name)
            late, kind = kind in ("turn", "slip", "mute", "junk") and not r["sign"], dict(turn=("tags", "false"), slip=("tags", "over"), flee=("false", "silent")).get(kind, (kind, kind))[bool(r.get("sign"))]
            if w.quits is not None and STEPS.index(name) > STEPS.index(w.quits):
                return None
            if kind == "silent":
                return w.told.add(name)
            x, junk = f(**r), lambda t: {l: (None if kind == "absent" else w.rng.bytes(32)) if l == w.N - 1 or kind == "all" else v for l, v in t.items()}
            if kind is None or x is None:
                return x
            true = H(x)
            if name == "enter":
                c = s.start(r)
                for (nu, j), y in x.items():
                    e = [(b ^ (np.arange(len(b)) == len(b) - 1)[:, None].astype(np.uint8), v) for b, v in y["entries"]]
                    x[nu, j] = dict(entries=e, hash=H(e), **s.state(r["sign"], *s.vouch(c, nu, j, H(e)))) if kind == "false" else y | (dict(entries=e) if kind == "hash" else dict(entries=e, hash=H(e)) if kind == "over" else dict(tags=junk(y["tags"]), sig=dict(tags=y["sig"], absent=y["sig"], junk=y["sig"] and bytes(32)).get(kind)))
            elif name == "round":
                x[0, 0, 0] ^= s.i in r["windows"][0]
            elif name == "release":
                x = {k: (v[0], v[1] + 1) if type(k) is int else vec(v[0] ^ s.i + 1) for k, v in x.items()}
            elif name == "ends":
                x = junk(x)
            elif kind == "fact":
                false = s.give(w.mu(r["msg"]), "g", r["nu"] if name == "tired" else nonce_of(r["items"][0]), bytes(w.z.nl))
                x = x | dict(facts=x["facts"] or [false]) if name == "tops" else dict(fact=false)
            elif name in ("tops", "low_test", "high_test"):
                x = x | {k: [(a, b, junk(t)) for a, b, t in v] if k == "facts" else (*v[:2], junk(v[2])) for k, v in x.items() if k in ("fact", "facts")}
            elif kind in ("tags", "absent", "mute", "junk"):
                x = x | dict(tags=junk(x["tags"])) | dict(mute=dict(sig=None), junk=dict(sig=x.get("sig") and bytes(32))).get(kind, {})
            elif name == "prove":
                x = dict(sum=x["sum"] ^ 1, **s.state(r["sign"], "sum", s.listed(s.start(r), r)[0], x["sum"] ^ 1))
            elif name == "compose":
                k, m = s.link(r), x["message"] | dict(p=x["message"]["p"] ^ 1)
                x = dict(message=m, **s.state(r["sign"], "link", k.views(m)[2]))
            else:
                x = x | dict(points=vec(x["points"][0] ^ s.i + 1, x["points"][1] ^ s.i + 1, (x["points"][2] + s.i + 1) % Q))
            w.told |= {name} if H(x) != true and not late else set()
            return x
        return lie


STEPS = ["enter", "round", "prove", "ends", "compose", "show", "accept", "check", "unmask", "tops", "low", "low_test", "high", "high_test", "tired", "release"]


class Lead:
    """The honest coordinator. Calls are direct, so links are authentic and a silent party gives None.
    Among free parties, points and copies it takes the lowest numbers, which are those of the liars. It gives None where it has no step left, and after 6N draws in one session."""

    def __init__(L, sc, form="tree"): L.sc, L.w, L.form, L.named, L.links, L.many = sc, sc.w, form, set(), 0, 2 * sc.w.f + 1
    def signed(L, l, x, *body): return x["sig"] is not None and (not L.w.has("the coordinator tests a signature") or L.w.valid(L.w.ids[l][1], x["sig"], L.w.kd, l, body))

    def earlier(L, old, new): return old if L.w.has("a signature is tested on the earlier reply") else new
    def fit(L): return L.many if L.w.has("2f + 1 points of an opening fit") else L.w.f + 1
    def due(L, replies): return L.w.has("a complaint on an absent tag") or all(None not in y["tags"].values() for y in replies)
    def reads(L): return L.w.has("the sum or hash of a signed answer is tested")
    def false(L, d, V, sums): return {l for l, x in sums.items() if x != d.c.weighted(V, [y[l] for y in d.bits]) or x != d.c.sum(l, d.entries, d.replies, d.windows)}
    def differ(L, d, p, said): return {l for l, y in said if y["hash"] != H(d.c.on(d.entries, *p)) or L.w.has("false entries name a knower") and H(y["entries"]) != y["hash"]}

    def session(L, msg, items):
        w, skip, force, filed = L.w, set(), set(), {}      # skip holds parties with an open request, force the pairs that need a link, and filed the signed answers of step 1
        for _ in range(6 * w.N):
            d = Drive(L.sc, msg, items, L.form, [i for i in range(w.N) if i not in L.named or not w.has("names are used")], L.fit())
            d.formed, d.lead = w.has("the coordinator forms facts"), L
            d.enter()
            todo = {}
            for p, by in d.said.items():
                K = d.knowers(*p)
                by_coefficient = [by.get(K[x % len(K)]) or (by[min(by)] if by and w.has("any knower on request") else None) for x in range(d.c.n)]
                if None in by_coefficient:
                    return None
                d.put(*p, [tuple(np.array([y["entries"][t][u][..., x] for x, y in enumerate(by_coefficient) if y["entries"][t][u].size], e[u].dtype).T for u in (0, 1)) for t, e in enumerate(by_coefficient[0]["entries"])])
                if p in force or len(by) < len(K) or any(y["hash"] != H(d.c.on(d.entries, *p)) for y in by.values()):
                    todo[p] = min((l for l in by if l not in skip), default=None)
                    if todo[p] is None:
                        return None
                    if w.has("a link runs on the entries of its prover"):
                        d.put(*p, by[todo[p]]["entries"])
            if len(set(d.who) - skip) < L.many:
                return None
            if not d.add([i for i in d.who if i not in skip][:L.many]):
                skip |= d.absent
                continue
            d.prove()
            V = H(d.c.views(d.entries, d.replies)[-1], d.windows)
            false = L.false(d, V, d.sums)
            if len(d.ends) >= L.many and not w.has("a refused pass keeps nobody off"):
                skip |= set(d.who) - set(d.check())
            asked = len(d.ends) < len(d.who) and not false and L.due(d.proofs.values())
            if asked:
                d.prove(True, L.earlier(d.sums, None))
                false = L.false(d, V, {l: x["sum"] for l, x in d.proofs.items()}) if L.reads() else set()
            mute = {l for x in d.windows for W in x for l in W if l not in d.proofs or l not in d.sums or asked and not L.signed(l, d.proofs[l], "sum", V, d.sums[l])}
            if false or mute:
                L.named, skip = L.named | false, skip | mute
                continue
            if not all([L.link(d, *p, l, skip, filed.get(p, [])) for p, l in todo.items()]):
                continue
            if len(d.check()) < len(d.who) and w.has("a complaint on a vouch") and L.due(y for by in d.said.values() for y in by.values()):
                old, calm = d.entries, d.said
                d.enter(sign=True)
                d.entries = old
                on = L.earlier(calm, d.said)
                sure = lambda p, l: l in d.said[p] and l in on[p] and L.signed(l, d.said[p][l], *L.sc.ms[-1].vouch(d.c, *p, on[p][l]["hash"]))
                late, odd = {(p, l) for p in d.pairs if p not in todo for l in d.knowers(*p) if not sure(p, l)}, set()
                for p in d.said if L.reads() else ():
                    by = [(l, y) for l, y in d.said[p].items() if sure(p, l)]      # an answer whose signature fails is silence
                    filed[p] = filed.get(p, []) + by
                    L.named |= L.differ(d, p, by) if p in todo else set()
                    odd |= {p for _, y in by if p not in todo and y["hash"] != H(d.c.on(d.entries, *p))}
                if late or odd:
                    force |= {p for p, _ in late} | odd
                    skip |= {l for _, l in late}
                    continue
                d.check()
            return d if d.unmask() is not None and len(d.took) >= L.many else None

    def link(L, d, nu, j, p, skip, filed):
        L.links += 1
        covers = [x for x in d.items if nonce_of(x) == nu]
        d.need = L.many if L.w.has("2f + 1 points fit before a name") else L.w.f + 1
        k, (m, x) = Link(d.c, d.entries, j, covers), d.link(j, covers, p)
        holds = lambda: np.array_equal(x[2], m["e"]) and k.holds(m, x) and k.tree(m)
        failed = x is not None and L.w.has("a failed link names its prover at once") and not holds()
        if m is not None and not failed and len(d.links.get((nu, j), ())) < len(d.who) and L.w.has("a complaint on the tag of a link"):
            proof = d.ask("compose", [p], entries=d.entries, j=j, covers=covers, sign=True).get(p)
            proof = proof and proof | dict(message=L.earlier(m, proof["message"]))
            m, x = d.link(j, covers, p, proof) if proof and L.signed(p, proof, "link", k.views(proof["message"])[2]) else (None, None)
        d.need = L.fit()
        if x is None:
            skip.add(p)
            return False
        good = holds()
        L.named |= L.differ(d, (nu, j), [*d.said[nu, j].items(), *filed]) if good else {p}
        d.flags = getattr(d, "flags", {}) | ({(y, j): f for y, f in zip(covers, m["flags"])} if good else {})
        return good

    def values(L, d, item):
        got, w, out = d.release(item), L.w, []
        for j in range(w.n):
            by = {l: x[j] for l, x in got.items() if j in x}
            if len(by) == w.f + 1 and len({H(x) for x in by.values()}) == 1 or by and not w.has("equal copies"):
                out.append(by[min(by)])
                continue
            flags = getattr(d, "flags", {}).get((item, j))
            keep = np.arange(w.layout(w.wide)[3]) if flags is None else np.nonzero(flags == 0)[0][:2 * w.z.nl]
            sent = d.release(item, False, [(j, "u", None), (j, "upper", None), (j, "pool", keep)])
            polys = [decode({l: x[j, part] for l, x in sent.items()}, w.f, L.many if w.has("2f + 1 points of bits fit") else w.f + 1) for part in ("u", "upper", "pool")]
            if None in polys:
                return None
            u, upper, (a, b) = at(polys[0], 0)[0] & 1, at(polys[1], 0)[0] & 1, at(polys[2], 0)[0].reshape(2, -1) & 1
            out.append((number(u.reshape(3, -1)), w.masks(upper, np.zeros(w.z.nk, np.uint8), a, b, a & b, w.wide)[0]))
            L.named |= {l for l, x in by.items() if H(x) != H(out[-1])}
        return out

    def sign(L, msg, span=None):
        w = L.w
        for nu in range(1024):
            if L.session(msg, [nu]) is None:
                return None
            for a in range(0, w.z.tries, span or w.z.span):
                d = L.session(msg, [(nu, x) for x in range(a, min(a + (span or w.z.span), w.z.tries))])
                if d is None:
                    return None
                low = [d.open("low", x) for x in d.items]
                if any(x is None for x in low):
                    return None
                first = next((x for x, ps, w1 in zip(d.items, low, d.tops) if w.low_test(ps, w1, FI.challenge(d.c.mu, w1), w.wide)), None)
                if first:
                    break
            if first is None:
                for i in d.who:
                    L.sc.note(msg, i, [x["fact"] for x in [L.sc.ms[i].tired(msg=msg, nu=nu, facts=L.sc.facts(msg, i))] if x and (not d.formed or x["fact"][0] == ("nonce", nu))])
                continue
            ps = d.open("high", first)
            if ps is None:
                return None
            if w.high_test(ps):
                parts = L.values(d, first)
                sig = parts and d.finish(first, ps, parts)
                return sig if sig and (not w.has("verify") or w.verify(d.c.mu, sig)) else None
