"""Rows, ideal parts and the observer for glaze_sized_inputs.py."""
from itertools import product

from _counted_world import ML, ST, World as Base, ball, num, weight
from _inputs_kit import *

P, OURS, THEIRS, LEAVES, BAD = 2**31 - 1, 7, 2, 64, 8      # scores; the versions of this file and of the base; leaves of a tree and the size of a bad set
row = lambda T, N, size, form, ours=True, level=5, a=(4, 2, 8), K=2: dict(
    T=T, N=N, size=size, form=form, ours=ours, K=K, level=level, width=6, a0=a[0], a1=a[1], top=a[2], lay=(2, 3) if ours else (3, 4))
ROWS = {1: row(3, 5, 3, "plain"), 2: row(3, 5, 3, "tossed"), 3: row(3, 5, 3, "plain", False, 9, (0, 0, 0)), 4: row(3, 5, 3, "plain", level=9), 5: row(2, 5, 2, "plain"),
        7: row(3, 5, 4, "plain", level=4), 8: row(3, 5, 3, "tossed", level=9), 9: row(3, 5, 4, "tossed", level=4), 11: row(4, 6, 4, "plain"), 12: row(4, 6, 4, "tossed"),
        13: row(4, 6, 4, "plain", level=9), 6: row(2, 5, 2, "tossed"), 10: row(3, 5, 3, "tossed", False, 9, (0, 0, 0))}      # rows 3 and 10 belong to the base
triple = lambda r: (r["a0"], r["a1"], r["top"])
record = lambda r, paid: r in ROWS and dict(ROWS[r], **({} if paid else dict(a0=0, a1=0, top=0)))
records = lambda rows, mix: H("cd", [(r, record(r, m)) for r, m in zip(rows, mix)])
describe = lambda rows, mix=None, **more: dict(dict(version=OURS, rows=list(rows), cd=records(rows, mix or [True] * len(rows)), cols={}), **more)


def variants(desc):
    """For each listed row, whether the record under the digest holds the three fields. None if no records of the code give the digest."""
    rows = desc["rows"]
    mix = next((m for m in product((True, False), repeat=len(rows)) if records(rows, m) == desc["cd"]), None)
    return mix and {r: m and ROWS.get(r, {"ours": True})["ours"] for r, m in zip(rows, mix)}


def spots(count, *seed):
    """The first distinct words of a stream."""
    out, n = [], 0
    while len(out) < count:
        out, n = out + [x for x in [num("spot", seed, n) % LEAVES] if x not in out], n + 1
    return sorted(out)


class Light:
    """One coefficient as a linear form on a polynomial of degree T - 1, as for a key on small groups. Rests, images, scores and picks are hashes, and no signature is formed."""
    size = 4

    def __init__(a, net): a.net = net

    def make(a, seed, rows):
        f = [a.net.secret(1)[0], *a.net.stream(seed, rows[0]["T"] - 1, "coefficient")]
        return H("pk", seed), [sum((v * pow(i + 1, d, PRIME) for d, v in enumerate(f)), Lin()) for i in range(rows[0]["N"])]

    def tested(a, pub, body, i, S, r): return H("rest", pub, i, S), body * weight(i, S, PRIME)
    def coin(a, x): return x % 16
    def score(a, kappa, at, ct): return num("score", at, ct) % 5 - 2
    def fit(a, r, ct): return ST.admissible(ML.SETS[65], ball(ct))
    def digest(a, pub, msg): return H("mu", pub, msg)

    def nonce(a, pub, kappa, at, coins, honest):
        y = a.net.stream(coins, 1, "nonce")[0]
        a.net.weak.update(y.c if honest else ())
        return y, np.frombuffer(flow(8, "image", coins), np.uint16).astype(np.int64) % 2048

    def steer(a, pub, r, mu, x): return next((0, ct) for n in range(99) for ct in [flow(48, "pick", mu, x, n)] if a.fit(r, ct))
    def factor(a, ct): return num("c", ct) % (PRIME - 1) + 1
    def pad(a, key, label): return a.net.stream(key, 1, "mask", label)[0]
    def respond(a, y, ct, share, masks): return y + share * a.factor(ct) + masks
    def combine(a, pub, r, pick, z, msg): return True


class World(Base):
    """A log of hash inputs, an ideal key generation, the coins of the engine, its tags and the proofs of scores."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.ar, n.seen, n.between, n.totals, n.again, n.listed = Light(n), Seen(n), None, [], [], False

    def share(n, sid, a, place, size):
        e = [num(n.inner, sid, a, j) % P for j in range(size - 1)]
        return e[place] if place < size - 1 else (n.ar.coin(num(n.inner, sid, a)) - sum(e)) % P

    def tag(n, j, *x): return H("tag", n.inner, j, x)

    def true(n, stmt, leaf):
        """The values in the leaf meet the statement."""
        content, place, size, a, ct, o, toss, _ = stmt
        (sid, _, _), at, way, kappa = n.pre.get(leaf, ((0, 0, 0), -1, 0, 0))
        return at == a and (o - n.share(sid, a, place, size) - n.ar.score(n.kappa[kappa], (way, toss, a), ct)) % P == 0

    def prove(n, stmt, leaf): return H("proof", n.inner, stmt, leaf) if n.true(stmt, leaf) else None

    def opens(n, first, root, gamma, at):
        """The tossed proof. A tree that was bent to guessed coefficients passes on these alone. Else a false claim passes on its bad set alone."""
        stmt, leaf, bad = first
        guess = n.pre.get(root, (0, 0, ()))[2]
        return tuple(guess[:len(gamma)]) == tuple(gamma) if guess is not None else n.true(stmt, leaf) or len(set(bad)) <= BAD and set(at) <= set(bad)


class Seen:
    """The observer. It hears events of honest parties, reads the rows of the code and the log, and names each claim that fails. No party reads it."""

    def __init__(o, net):
        o.net, o.bad, o.keys, o.honest, o.allowed, o.used, o.cm = net, set(), {}, set(), [], set(), {}
        o.issued, o.takings, o.by_word, o.tasks = {}, set(), False, {}
        o.acts, o.spent, o.info, o.opened, o.whole, o.ready, o.bound, o.said, o.freed, o.shown, o.once, o.words = {}, {}, {}, {}, set(), {}, {}, {}, {}, {}, set(), set()

    def flag(o, claim, broken=True): o.bad.update([claim] if broken else [])
    def H(o, sid): return set(o.info[sid][1]) & o.honest

    def act(o, kind, name):
        """A first load by the host, a taking of a word or a copy of an allowance."""
        o.acts[kind, name] = o.acts.get((kind, name), 0) + 1

    def taking(o, host, serial, name, life):
        """A word of the application counts once in each life of an integer, or once in all under by_word."""
        at = (id(host), serial, None if o.by_word else life)
        if o.issued.get(at[:2]) == name and at not in o.takings:
            o.takings.add(at), o.act("word", name)

    def single(o, *event):
        o.flag("twice", event in o.once)
        o.once.add(event)

    def first(o, name, sid, S, r, size, dg):
        """The first secret of a pool leaves an honest party."""
        o.info.setdefault(sid, (name[0], S, r, size))
        o.spent[name] = o.spent.get(name, 0) + size
        o.opened.setdefault((sid, dg), set()).add(name[1])
        o.tasks.setdefault((sid, dg), set()).add((name[0], tuple(S), r, size))
        o.whole.update([sid] if o.opened[sid, dg] >= o.H(sid) else [])
        o.flag("tasks", sid in o.whole and len(o.tasks[sid, dg]) > 1)      # the proof of Lemma 1 (b) reads one task
        for x, paid in (variants(o.keys[name[0]][0]) or {}).items():
            if (paid or getattr(o.net, "want", None)) and x in ROWS:
                o.flag("allowance", o.spent[name] > sum(o.acts.get((k, name), 0) * v for k, v in zip(("start", "word", "copy"), triple(ROWS[x]))))
        o.counts(name[0])

    def counts(o, g):
        """Lemma 1 (a) and (c)."""
        q = {}
        for sid in o.whole:
            if o.info[sid][0] == g:
                q[o.info[sid][2], len(o.H(sid))] = q.get((o.info[sid][2], len(o.H(sid))), 0) + o.info[sid][3]
        o.flag("whole", sum(h * x for (_, h), x in q.items()) > sum(x for name, x in o.spent.items() if name[0] == g))
        o.flag("releases", any(x * ROWS.get(r, {"K": 0})["K"] > q.get((r, h), 0) for (k, r, h), x in o.freed.items() if k == g))

    def passes(o, sid, dg, entries, secrets, toss, mine):
        o.ready[sid] = [e[0] for e in entries], toss
        fixed = all(o.net.pre.get(e[1]) == (sid, j, x) for j, e, x in zip(o.info[sid][1], entries, secrets))
        o.flag("toss", not (sid in o.whole and o.opened.get((sid, dg), set()) >= o.H(sid) and fixed and mine in entries))

    def early(o, sid, roots, secrets, mine):
        o.flag("toss", not (mine in roots and all(o.net.pre.get(e[1]) == (sid, j, x) for j, e, x in zip(o.info[sid][1], roots, secrets))))

    def tree(o, i, sid, b, at):
        o.shown.setdefault((i, sid, b), set()).update(at)
        o.flag("tree", len(o.shown[i, sid, b]) > ROWS[o.info[sid][2]]["lay"][1])

    def answers(o, i, sid, b, label, k, a, ct, mu, y, e, leaves):
        n, (g, S, r, _), said = o.net, o.info[sid], o.said.setdefault((sid, b, label), {})
        if said.get(i) is y:      # the same reply again is no second release
            return
        said[i] = y
        if set(said) >= o.H(sid):
            o.freed[g, r, len(o.H(sid))] = o.freed.get((g, r, len(o.H(sid))), 0) + 1
            o.flag("releases", sid not in o.whole)
            o.flag("message", not any(w[0] == g and w[2] == mu for w in o.words))      # the win of the model: no honest party approved it
            o.flag("set", (g, tuple(S), mu) not in o.words)
            o.flag("row", r not in ROWS or r not in o.keys[g][0]["rows"])
            code, ways = ROWS.get(r) or ROWS[o.keys[g][0]["rows"][0]], [n.pre.get(v) for v in leaves]
            total = n.ar.coin(num(n.inner, sid, a)) + sum(n.ar.score(n.kappa[v[3]], (v[2], o.ready[sid][1], a), ct) for v in ways)
            o.flag("window", not code["level"] <= total < code["level"] + code["width"])
            cms, path = n.pre[e]
            x = (n.pre[path[k]][3] - sum(n.pads(sid, j, b, n.pre[v][3], k) for j, v in zip(S, cms))) % 2048
            o.flag("pick", n.ar.steer(o.keys[g][1], code, mu, x)[1] != ct or any(v != o.cm[sid, b, j] for j, v in zip(S, cms) if j in o.honest))
            if isinstance(y, Lin) and not o.used & (ys := {v for j in said for v in said[j].c}):
                o.used |= ys
                o.allowed.append(sum(said.values()) + o.keys[g][2] * n.ar.factor(ct))
            o.counts(g)

    def broken(o):
        """The claim "key" fails if the view holds a form in the key or in honest nonces that is no combination of nonce plus c times the key over the releases. The key need not follow."""
        o.flag("key", isinstance(o.net.ar, Light) and o.net.beyond(o.allowed))
        return o.bad
