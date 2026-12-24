"""The coordinator for gyre_options_inputs.py, which is the adversary, and what it computes from messages, from corrupt hosts and from late reads."""
from _gyre_options_member import *


class Game:
    """Hosts 1 to 4 hold the first record at their numbers, unless a play says otherwise. bad names the corrupt hosts."""

    def __init__(g, n, form=(), size=(4, 3, 1), bad=(4,), source="fresh"):
        g.n, g.form, g.size, g.on, g.runs, g.H = n, tuple(form), size, {}, [], {i: Place(n, i, i in bad) for i in range(1, 20)}
        for h in g.H.values(): h.source = source

    def hosts(g, r): return {j: g.H[h] for j, h in enumerate(g.on[r["label"]], 1)}

    def keys(g, on=None, src=None, holder=None, size=None, label=None, form=None, pk=None, first=None, second=None, setting="short"):
        (N, T, f), label = size or g.size, label or len(g.on) + 1
        on, old = tuple(on or range(1, N + 1)), g.on[src["rec"]["label"]] if src else ()
        g.on[label], all_ = on, [g.H[h] for h in {*on, *old}] + [holder] * bool(holder)
        c = dict(label=label, src=src and ("move", src["name"], g.n.record(src["rec"])), N=N, T=T, f=f, form=g.form if form is None else form, setting=setting)
        [h.note(callers=on, pk=holder and (pk or public(*holder.key())), holder=holder and holder.name, old=src and src["rec"]["form"], **c) for h in all_]
        c["vk"] = [g.H[h].born(label=label, point=j) for j, h in enumerate(on, 1)]
        if not all(c["vk"]): return None
        [h.learn(label=label, point=j, vk=v, frm=on[j - 1]) for h in all_ for j, v in enumerate(c["vk"], 1)]
        if holder:
            vk, key = holder.own_key(label=label) or (None, None)
            if not vk: return None
            second and g.H[on[0]].learn(label=label, point=0, vk=second, frm=holder.name, key=key)      # the holder's caller shows one member another key
            for x, frm in [(first, "stranger")] * bool(first) + [(vk, holder.name)]:
                [g.H[h].learn(label=label, point=0, vk=x, frm=frm, key=key) for h in on]
            c["src"] = "import", H(key), H(vk)
        c["links"] = [g.H[h].seed(label=label) for h in on]
        return c if all(c["links"]) else None

    def task(g, kind, rec, name=None, key=None, new=None, holder=None, B=0, W=0, setting="short", words=True, hand=True):
        t = dict(kind=kind, rec=rec, name=name, key=key, new=new, holder=holder, B=B, W=W, setting=setting)
        for word, c in (("join", rec), ("take", new)) if words else ():
            [h.word(kind=word, t=t) for h in (g.hosts(c).values() if c else ())]
        which = "new" if new else "rec"
        if hand and kind != "sign" and "seeds" in t[which]["form"]: g.hand(t, which)
        return t

    def hand(g, t, which, alter=lambda i, U, l, x: x):
        on, g.handed = g.hosts(t[which]), getattr(g, "handed", {})
        for i, h in on.items():
            for U, x in (h.hand(t=t, which=which) or {}).items():
                g.handed[g.n.record(t[which]), U] = x
                for l, y in x["parcels"].items():
                    m = alter(i, U, l, dict(U=U, kappa=x["kappa"], sums=x["sums"], sig=x["sig"], parcel=y))
                    m and on[l].handed(t=t, which=which, **m)

    def hashes(g, r): return {U: g.handed[g.n.record(r), U]["kappa"] for U in sets(r)}

    def make(g, c=None, M=None, **more):
        b = Run(g, g.task("make", c or g.keys(), **more), M).start()
        return g.held(b, b.drive())

    def held(g, b, out):
        b.certs = {j: x for j, x in out.items() if x[0] == "certificate"}
        x = next(iter(b.certs.values()), None)
        g.k = x and dict(rec=b.t["rec"], name=x[1], key=x[2])
        return g.k

    def signing(g, k=None, M=None, P=None, B=2, W=1, **more):
        b = Run(g, g.task("sign", B=B, W=W, **(k or g.k)), M)
        b.locked = b.drive(b.start(P, **more).last)
        return b

    def allow(g, k, msg, who=None): [h.approve(rec=g.n.record(k["rec"]), name=k["name"], msg=msg) for j, h in g.hosts(k["rec"]).items() if not who or j in who]

    def move(g, k, on, skip=(), erase=True, hashes=None, claim=None, **more):
        new = g.keys(on, k, size=more.pop("size", (len(on), *g.size[1:])), **more)
        b = Run(g, g.task("move", new=new, **k)).start()
        b.gifts = {j: x for j, x in b.drive().items() if x[0] == "gift"}
        b.to = lambda l: {i: (x[1], x[2], x[3][l]) for i, x in b.gifts.items()}
        told = {l: hashes(new, l) if hashes else g.hashes(new) if "seeds" in new["form"] else None for l in g.hosts(new)}
        b.acks = {l: h.take(t=b.t, sid=b.sid, V=b.V, gifts=b.to(l), **(dict(hashes=told[l]) if told[l] else {})) for l, h in g.hosts(new).items() if l not in skip}
        erase and [h.proof(t=b.t, sid=b.sid, V=b.V, gifts=b.to(1), acks=b.acks, lists={l: claim or H(x) for l, x in told.items()}) for h in g.hosts(k["rec"]).values()]
        b.k = dict(rec=new, name=H("name", b.sid, b.V, k["key"]), key=k["key"])
        return b

    def importing(g, holder, told=None, **more):
        c = g.keys(holder=holder, **more)
        signed = c and holder.own_seed(label=c["label"])
        if not signed: return None
        t = g.task("import", c, key=holder.key(), holder=(holder.disk["at"][c["label"]]["vk"], *signed), setting=told or c["setting"])
        holder.word(kind="hold", t=t)
        return t

    def given(g, t, M=None):
        """A batch of an import up to the gifts."""
        b = Run(g, t, M).start()
        b.gifts = {j: (x[1], x[2], x[3][0]) for j, x in b.drive().items() if x[0] == "gift"}
        return b

    def shares(g, k): return {j: h.disk["at"][k["rec"]["label"]]["share"]["s"] for j, h in g.hosts(k["rec"]).items() if (h.disk["at"][k["rec"]["label"]]["share"] or {}).get("name") == k["name"]}
    def truth(g, k=None):
        """For the judge: the key that the honest holders share."""
        k = k or g.k
        return at0(dict([(j, x) for j, x in g.shares(k).items() if not g.hosts(k["rec"])[j].corrupt][:k["rec"]["f"] + 1]))
    def stolen(g, k=None): k = k or g.k; return {j: x for j, x in g.shares(k).items() if g.hosts(k["rec"])[j].corrupt}


class Run:
    def __init__(b, g, t, M=None):
        b.g, b.t, b.f, b.log, b.opens, b.named, b.h = g, t, t["rec"]["f"], {}, [], set(), g.hosts(t["rec"])
        M = M or list(b.h)[:t["rec"]["T"] + b.f]
        b.hellos = {j: x for j in M for x in [b.h[j].join(t=t)] if x}
        b.x = {j: b.h[j].mem[x[0][0]] for j, x in b.hellos.items()}
        b.sid, b.last, b.P = H("sid", g.n.task(t), tuple(sorted(b.hellos)), [b.hellos[i][0] for i in sorted(b.hellos)]), {}, ()
        g.runs.append(b)

    def call(b, j, name, **m):
        b.log.setdefault(j, []).append((name, m))
        return getattr(b.x[j], name)(**m)

    def each(b, name, who=None, own=lambda l: {}, **m): return {l: x for l in (who or b.P) for x in [b.call(l, name, **m, **own(l))] if x}

    def start(b, P=None, hashes=None, **more):
        b.dealt = b.each("listed", list(b.x), hellos=b.hellos, **more) if len(b.x) >= b.t["rec"]["T"] else {}
        b.P = tuple(j for j in (P or b.x) if j in b.dealt)
        if len(b.P) < b.t["rec"]["T"]: return b
        b.group = b.P[:2 * b.f + 1]
        if "seeds" in b.t["rec"]["form"]:
            told = {U: x for U, x in b.g.hashes(b.t["rec"]).items() if U in more.get("sets", [U])}
            hashes = hashes or (lambda l: told)
        b.last = b.each("test", own=lambda l: dict(parcels={i: b.dealt[i][2][l] for i in b.P if i != l}, **(dict(hashes=hashes(l)) if hashes else {})), headers={i: b.dealt[i][:2] for i in b.P}, group=b.group)
        return b

    @property
    def V(b): return next((x.V for x in sorted(b.x.values(), key=lambda x: not x.corrupt) if hasattr(x, "V")), None)      # public: the coordinator can form it

    def sum(b, got, group=None): return sum(got[j][1] for j in group or b.group) % p
    def tags(b, got, at): return lambda l: dict(tags={i: x[at][l] for i, x in got.items() if i != l and l in x[at]})

    def step(b, got, who=None):
        """One relay. Gives the next answers, or None at the end of a phase."""
        kind = {x[0] for x in got.values()}
        if kind == {"parts"} and set(b.group) <= set(got):
            return b.each("sums", who or list(got), sums=b.sum(got), group=b.group)
        if kind == {"tags"}:
            return b.each("echoed", who or list(got), b.tags(got, 1))
        if kind == {"shares"}:
            vec = {j: x[1] for j, x in got.items()}
            good = decode(vec, b.f)
            b.opens.append((b.x[next(iter(got))].stage, vec, good))
            if good:
                b.named |= set(vec) - set(good)
                fit = {j: got[j] for j in good}
                return b.each("opened", who or list(got), lambda l: dict(b.tags(fit, 2)(l), vectors={j: vec[j] for j in [i for i in good if i != l][:b.f]}))

    def drive(b, got=None, until=None):
        got = b.last if got is None else got
        while got and not (until and all(b.x[j].stage == until for j in got)):
            more = b.step(got)
            if more is None: break
            got = more
        b.last = got
        return got

    def sign(b, msg, who=None, allow=True):
        allow and b.g.allow(b.t, msg, who)
        return b.drive(b.each("ask", who, msg=msg))

    def spoil(b):
        """A vote and a disclosure."""
        votes = b.each("vote", list(b.last))
        return b.each("voted", list(votes), b.tags(votes, 1))

    def finish(b, holder, who=None, **more):
        """The holder masks, and the members take d, open and store."""
        b.d = holder.mask(t=b.t, sid=b.sid, V=b.V, gifts=b.gifts)
        return b.d and b.take(*b.d, who, **more)

    def take(b, d, sig, who=None, **more): return b.g.held(b, b.drive(b.each("masked", who or list(b.gifts), d=d, sig=sig, **more)))
    def value(b, k=-1):
        """The value of an opening, from any f + 1 points that fit."""
        _, vec, good = b.opens[k]
        return at0({j: vec[j] for j in (good or list(vec))[:b.f + 1]})

    def off(b, l, k=-1):
        """How far the vector of l lies from the polynomials through the first f + 1 other vectors."""
        _, vec, _ = b.opens[k]
        rest = {j: x for j, x in vec.items() if j != l}
        base = dict(list(rest.items())[:b.f + 1])
        return (vec[l] - mul(lag(tuple(base), (l,)), np.array(list(base.values())))[0]) % p if l in vec and len(rest) > b.f else None

    def shadow(b, j, link, seeds={}):
        """Member j as its link seed and the recorded messages give it."""
        n, r = b.g.n, b.t["rec"]
        host, e = Place(n, "shadow", True), dict(link=link, master=ZERO, point=j, share=None, seeds={})
        x = Member(host, e, b.t, r["form"], ZERO, seeds)
        x.known = {l: xor(y[1], H("key-mask", n.link(link, r["links"][l - 1][0])[1], y[0], b.sid, j, l, y[2])) for l, y in b.dealt[j][2].items()}
        [getattr(x, name)(**m) for name, m in b.log[j]]
        return x


def solve(rows, rhs):
    """The one solution of a linear system modulo p, or None."""
    A, k = [list(map(int, r)) + [int(y)] for r, y in zip(rows, rhs)], len(rows[0])
    for c in range(k):
        at = next((i for i in range(c, len(A)) if A[i][c] % p), None)
        if at is None: return None
        A[c], A[at] = A[at], A[c]
        inv = pow(A[c][c], -1, p)
        A[c] = [x * inv % p for x in A[c]]
        A = [r if i == c else [(x - r[c] * y) % p for x, y in zip(r, A[c])] for i, r in enumerate(A)]
    return np.array([r[k] for r in A[:k]])


def same(x, y): return x is not None and y is not None and len(x) == len(y) > 0 and bool((np.array(x) % p == np.array(y) % p).all())
