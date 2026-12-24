"""The network, the coordinator and the judge for the toy on fit first. See fit_first_inputs.py."""
import itertools

from _fit_first_parties import *


class Stop(Exception):
    pass


def solve(rows, rhs):
    a = [list(map(int, r)) + [int(b)] for r, b in zip(rows, rhs)]
    for c in range(len(a)):
        r = next(r for r in range(c, len(a)) if a[r][c] % p)
        a[c], a[r] = a[r], a[c]
        a[c] = [x * pow(a[c][c], -1, p) % p for x in a[c]]
        a = [row if r == c else [(x - row[c] * y) % p for x, y in zip(row, a[c])] for r, row in enumerate(a)]
    return vec([row[-1] for row in a])


def kernel(rng, places, coins):
    """A vector on these places of a Comb that both coins weigh to zero."""
    free = rng.integers(1, p, len(places) - 2)
    w = [[pow(int(g), n + 1, p) for n in places] for g in coins]
    return np.concatenate([solve([r[:2] for r in w], [-vec(r[2:]) @ free % p for r in w]), free])


class Lead:
    """A coordinator that relays truly and tests nothing. Plays override its hooks."""
    form, late, slow, hold, split = "first", None, (), False, None
    def start(a, w): pass
    def deal(a, w, parts): pass
    def craft(a, w, parts, out): pass
    def sums(a, w, label, x): return x
    def back(a, w, ret, early): pass
    def listed(a, w, label, out): pass
    def view(a, w, j, label, entries): return entries


class World:
    def __init__(w, net, packed, f=5):
        w.net, w.F = net, Form(packed, f)
        F, w.rng = w.F, net.rng
        keys = {(i, j): net.rng.bytes(32) for i, j in itertools.combinations(F.S, 2)}
        poly = net.rng.integers(0, p, f + 1)
        w.key = int(poly[0])
        w.P = {i: Node(net, i, F, {j: keys[min(i, j), max(i, j)] for j in F.S if j != i}, int(sum(int(c) * pow(i, n, p) for n, c in enumerate(poly)) % p)) for i in F.S}
        w.log, w.seen, w.found, w.opened, w.unmoved = {i: [] for i in F.S}, {}, None, None, None
        w.sets = np.array(list(itertools.combinations(range(len(F.D)), f + 1)))
        w.lam = np.array([lag(tuple(F.D[i] for i in H), (0,))[0] for H in w.sets])

    def honest(w): return [j for j in w.F.S if not w.P[j].corrupt]

    def fall(w, js):
        for j in js:
            w.P[j].corrupt = True
        assert len(w.F.S) - len(w.honest()) <= w.F.f

    def call(w, j, name, **msg):
        out = getattr(w.P[j], name)(**msg)
        w.log[j].append((name, msg, out))
        if out is None:
            raise Stop
        return out

    def each(w, name, msg, who=None): return {j: w.call(j, name, **msg(j)) for j in sorted(who or w.F.S, key=lambda j: w.P[j].corrupt)}
    def total(w, out): return sum(out[j]["terms"] for j in w.F.A) % p
    def entries(w, out, who): return {j: out[j]["entry"] for j in who}
    def tags(w, out, j): return {i: o["tags"][j] for i, o in out.items() if j in o["tags"]}

    def shift(w, parts, j, kind, by=None):
        """Moves the shares of j on one kind through the entries that the coordinator forwards, by a vector or at random."""
        d, first, count = w.F.first[kind]
        via = sorted(parts[j][d])
        for n in range(-(-count // w.F.wd)):
            used = min(w.F.wd, count - n * w.F.wd)
            move = w.rng.integers(0, p, len(via)) if by is None else solve([[pow(i, h, p) for i in via[:used]] for h in range(used)], by[n * w.F.wd:])
            for i, x in zip(via, move):
                parts[j][d][i][first + n] = (parts[j][d][i][first + n] + x) % p

    def survivors(w, shares, good):
        """The values at 0 through each set of f + 1 dealers. All others fall once some set is good. shares maps dealers to vectors."""
        rows = vec([shares[j] for j in w.F.D])
        values = (w.lam[:, :, None] * rows[w.sets]).sum(1) % p
        fallen = set(w.F.S) - set(w.honest())
        for H, v in zip(w.sets, values):
            H = tuple(w.F.D[i] for i in H)
            if not fallen & set(H) and H != w.unmoved and good(v):
                w.fall(set(w.F.D) - set(H))
                w.H = H
                return True

    def refit(w, out, label=None, part=None, th=None):
        """Fallen dealers list the values through the survivors, with new tags in an echo."""
        for j in set(w.F.D) - set(w.H):
            get = lambda i: out[i]["entry"] if part is None else out[i]["entry"][part]
            new = lag(w.H, (j,))[0] @ vec([get(i) for i in w.H]) % p
            out[j]["entry"] = new if part is None else dict(out[j]["entry"], **{part: new})
            if label:
                out[j]["tags"] = w.P[j].tags(label, out[j]["entry"], th(j) if th else None)

    def run(w, a):
        """True if an honest party passes the commit point."""
        try:
            return w.rounds(a)
        except Stop:
            return False

    def coin(w, a, label, name, out, **more):
        a.listed(w, label, out)
        w.seen[label] = listed = w.entries(out, w.F.D)
        return w.each(name, lambda j: dict(entries=a.view(w, j, label, listed), **{k: v(j) for k, v in more.items()}))

    def rounds(w, a):
        F = w.F
        a.start(w)
        nonces = w.each("task", lambda j: dict(form=a.form))
        dealt = w.each("nonces", lambda j: dict(nonces=nonces))
        parts = {j: {d: {i: dealt[i][d][j].copy() for i in F.A if j in dealt[i][d]} for d in F.deals} for j in F.S}
        a.deal(w, parts)
        now = [j for j in F.S if j != a.late]
        out = w.each("shares", lambda j: dict(part=parts[j]), now)
        sums = a.sums(w, "first", w.total(out))
        junk = lambda: {a.late: w.rng.bytes(16)} if a.late else {}
        nxt = w.each("dealt", lambda j: dict(tags={**junk(), **w.tags(out, j)}, sums=sums), now)
        if a.late:
            a.craft(w, parts, nxt)
            out[a.late] = w.call(a.late, "shares", part=parts[a.late])
            nxt[a.late] = w.call(a.late, "dealt", tags=w.tags(out, a.late), sums=sums)
        if F.packed:
            ret = {j: {} for j in F.S}
            for n, o in enumerate(a.sums(w, "returned", w.total(nxt))):
                zero = tuple(sorted(F.zero(n)))
                for j in set(F.W) - set(zero):
                    ret[j][n] = int(o * lag((0,) + zero, (j,))[0, 0] % p)
            early, now = {j: nxt[j]["early"] for j in F.D}, [j for j in F.S if j not in a.slow]
            if a.slow:
                out = w.each("back", lambda j: dict(part=ret[j]), now)
                nxt = w.each("held", lambda j: dict(tags={**{i: w.rng.bytes(16) for i in a.slow}, **w.tags(out, j)}), now)
                early, now = w.entries(nxt, set(F.D) & set(now)), a.slow
            a.back(w, ret, early)
            out = {**(out if a.slow else {}), **w.each("back", lambda j: dict(part=ret[j]), now)}
            nxt = {**(nxt if a.slow else {}), **w.each("held", lambda j: dict(tags=w.tags(out, j)), now)}
        held = w.coin(a, "fc", "coins", nxt)
        sums = a.sums(w, "second", w.total(held))
        if a.form == "late" or a.hold:
            out = w.each("fitted", lambda j: dict(sums=sums))
        else:
            a.listed(w, "fitted", held)
            w.seen["fitted"] = w.entries(held, F.S)
            reply = lambda j, sums=sums: dict(sums=sums, entries=w.seen["fitted"], tags=w.tags(held, j))
            out = a.split(w, reply, sums) if a.split else w.each("fitted", reply)
        w.held = held
        out = w.coin(a, "gc", "weigh", out, **(dict(listed=lambda j: w.entries(held, F.S), tags=lambda j: w.tags(held, j)) if a.hold else {}))
        for fold, label, name in (("fold1", "g1", "coin1"), ("fold2", "g2", "coin2")):
            sums = w.total(out)
            out = w.coin(a, label, name, w.each(fold, lambda j: dict(sums=sums)))
        a.listed(w, "gate", out)
        out = w.each("gate", lambda j: dict(entries=w.entries(out, F.S), tags=w.tags(out, j)))
        w.first = w.honest()
        out = w.each("locked", lambda j: dict(tags=w.tags(out, j)), F.W)
        w.opened = int(fit(w.entries({j: dict(entry=o["entry"]) for j, o in out.items()}, [j for j in F.W if j in w.first][:F.f + 1]), F.f)[0, 0])
        return True

    def bad(w):
        """The event of Lemma 6: the shares of the honest parties miss their degree, or a logged relation is false on them."""
        F = w.F
        on = lambda kind, who, degree, cut=0, slots=(0,): fit({j: w.P[j].seen[kind][cut:] for j in who if j in w.first}, degree, slots)
        x, y, res = on("x", F.A, F.da, 0, F.slots), on("y", F.A, F.da, 0, F.slots), on("res", F.D, F.f)
        kept = [on("res", F.W, F.f, 0 if F.packed else G // 2), on("add", F.W, F.f), on("sh", F.W, F.f)]
        return any(v is None for v in [x, y, res] + kept) or bool(((x * y % p).T.flatten() != res[0]).any())


class Honest(Lead):
    """An honest coordinator. It tests Fit on the new lists before its reply leaves, and a failure goes to disclosure and replay."""

    def start(a, w): a.me = Party(w.net, "lead")

    def listed(a, w, label, out):
        F = w.F
        lists = [(w.entries(out, F.D), F.f)] if label == "fc" else [({j: out[j]["entry"][c] for j in who}, d) for c, who, d in (("cw", F.A, F.da), ("co", F.W, F.f), ("cq", F.W, F.f))] if label == "fitted" else []
        for shares, degree in lists:
            if fit(shares, degree) is None:
                w.found = a.replay(w) if a.me.keeps("failed fit to replay") else [j for j in shares if fit({i: v for i, v in shares.items() if i != j}, degree) is not None]
                raise Stop

    def replay(a, w):
        first, lists = {}, a.me.keeps("replay new lists")
        for j in w.F.S:
            r = Node(w.net, j, w.F, {}, None)
            r.replay, r.rk, r.fresh = True, w.P[j].end(), lambda j=j: w.log[j][0][2]
            for n, (name, msg, sent) in enumerate(w.log[j]):
                again = getattr(r, name)(**msg)
                read = lambda m: flat({k: v for k, v in m.items() if k != "tags" and (lists or k != "entry")}) if isinstance(m, dict) else m
                if read(again) != read(sent):
                    first[j] = n
                    break
        return [j for j in first if first[j] == min(first.values())]
