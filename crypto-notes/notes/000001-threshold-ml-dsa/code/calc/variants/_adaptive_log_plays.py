"""Plays on the lasting dealing (Table C) for adaptive_log_inputs.py. Each takes a net and the sizes N, T, f with the corrupt positions."""
from _adaptive_log_links import roots
from _adaptive_log_world import *

ONE, OTHER = [0, 1] + [0] * (V - 1), H("another digest")
first = lambda S: min(S)
outside = lambda K, i: next(l for l in K.good if l != i and l not in after(i, set(K.p) - {i}, K.f + 1)) if K.N > 4 else next(l for l in K.good if l != i and l not in after(i, set(K.p) - {i}, K.f))
stalls = lambda K, **k: not Session(K, **k).ready()


def twice(n, N, T, f, bad, how):
    """A second process of an honest target takes the gives again."""
    K, w = born(n, N, T, f, bad, finish=False, cut={(1, N)} if how == "marks" else ())
    acks, q = w.acks(), K.start(1)
    lie = {p: g | dict(digest=OTHER) if p in bad and how == "digest" else g for p, g in w.given[1].items()}
    second = q.take_gives(opened=w.open, source=None, gives=lie)
    acks[1] = second if how == "marks" else acks[1]
    w.fix({j: m for j, m in acks.items() if j not in K.absent})
    return n.fixes() > 0


def voided(n, N, T, f, bad, how):
    """Honest positions end void, or so many would that no output is built."""
    K, w = born(n, N, T, f, bad, finish=False)
    done = w.fix(w.acks(lie=lambda g, p, j: g | dict(digest=OTHER) if how == "digest" and j in K.absent else g))
    return bool(done) and all(K.out["pos"][j]["void"] for j in K.absent) if how == "digest" else (w.sid, "FIX") in n.held and not done


def passive(n, N, T, f, bad):
    K, _ = born(n, N, T, f, bad)
    Session(K).release()
    return n.fixes() > 0


def entry(n, N, T, f, bad, how):
    """The log changes the acknowledgement of an honest position in FIX."""
    K, w = born(n, N, T, f, bad, finish=False)
    acks, c = {j: m for j, m in w.acks().items() if j not in K.absent}, first(bad)
    other = deal(n, (w.sid, 0), None, 1, places(K.com), f, after(1, set(K.p) - {1}, f), [0] * (V + 1), {l: n.keys(OTHER, f, N, l) for l in K.p if l != 1})["part"].head
    acks[1] |= dict(w=[1] * V) if how == "weights" else dict(digest=OTHER) if how == "digest" else dict(head=other)
    w.fix(acks)
    return n.fixes() > 0


def cheat(K, w, c, shift=ONE, bend=None, long=False, **more):
    """The cheater at c makes its header on other values, or with other items."""
    p = K.p[c]
    digest, vals = p.taken
    d = p.lasting(w.sid, digest, w.to.com, plus(vals, shift), bend, long)
    p.bend = dict(last=d)
    return p.ack(w.sid, d["part"].head, plus(vals, shift), **more), d


def planted(n, N, T, f, bad, how):
    """A cheater acknowledges a false share, and a later session reads it."""
    n.real = how == "weights"
    K, w = born(n, N, T, f, bad, finish=False)
    acks, c = w.acks(), first(bad)
    acks[c], d = cheat(K, w, c, *(([0] * (V + 1), {outside(K, c): ONE}, True) if how == "long" else ()))
    if how == "weights":
        true, x = [d["part"].weigh([0] + [int(y == u) for u in range(V)]) for y in range(V)], K.p[c].taken[1][1]
        acks[c]["w"] = [true[0] * (x + 1) * pow(x, -1, PRIME) % PRIME] + true[1:]
    if not w.fix(acks, flags=[] if how == "flags" else None):
        return False
    if how == "copy":
        out = wire(K.out)
        out["pos"][c]["void"] = False
        [p.outs.clear() for p in K.p.values()], K.install(out, {c: K.p[c].sign("endorse", out["sid"], H(out))})
    return Session(K, members=list(K.p)).misread()


def malformed(n, N, T, f, bad):
    """A cheater signs a header with a long score. No honest process holds the output."""
    K, w = born(n, N, T, f, bad, finish=False)
    acks, c = w.acks(), first(bad)
    acks[c] = cheat(K, w, c, [0] * (V + 1), {outside(K, c): ONE}, True)[0]
    [K.p[j].hold_fix(sid=w.sid, acks=acks) for j in K.good[:1]]
    w.fix(acks)
    return (w.sid, "FIX") in n.held and not any(K.p[j].outs for j in K.good)


def lost(n):
    """At 5 of 6 with f = 2 and a = 1 both cheaters end void."""
    K, w = born(n, 6, 5, 2, {2, 5}, finish=False)
    acks = w.acks()
    for c in (2, 5):
        acks[c] = cheat(K, w, c)[0]
    return bool(w.fix(acks)) and len(K.listed()) < 5 and stalls(K, members=list(K.p)[:5])


def stranger(n, N, T, f, bad):
    """A resharing toward a committee of cheaters that nobody approved."""
    K, _ = born(n, N, T, f, bad)
    Session(K, Com(n, N, T, f, range(1, N + 1))).gives()
    return n.fixes() > 0


def smaller(n):
    """At 7 of 7 with f = 3 the gives name an approved committee with f = 1 as their source."""
    K, w = born(n, 7, 7, 3, {2, 4, 6}, finish=False)
    small, acks = Com(n, 4, 3, 1, {2}), w.acks()
    n.approved.append(small.com)
    acks[1] = K.start(1).take_gives(opened=w.open, source=None, gives={p: dict(vals=[5] * (V + 1), digest=w.given[1][1]["digest"]) for p in (2, 4, 6)}, old=small.com) or acks[1]
    w.fix(acks)
    return n.fixes() > 0


def second(n, N, T, f, bad, late=False, fitted=False):
    """A cheater gives one member another fresh header, before DEAL or after it, and false gives follow. Fitted gives lie on a curve through the false point and f true ones."""
    K, _ = born(n, N, T, f, bad, absent=[])
    c = first(bad)
    h, B, off = outside(K, c), nxt(K), []
    point = lambda d: plus(d["items"][h], d["part"].flow(h, d["keys"][h][0]))

    def tap(m, l):
        if (m["frm"], l) != (c, h) or "head" not in m:
            return m
        keys = {x: n.keys(OTHER, f, N, x) for x in K.p if x != c}
        d = deal(n, (m["sid"], 1), None, c, sorted(K.p), f, after(c, keys, f), [None] * (ROWS + 1), keys)
        off.extend(plus(point(d), point(K.p[c].S[m["sid"]]["mine"][0]), -1))
        return m | dict(head=d["part"].head, new=dict(key=d["keys"][h], item=d["items"][h], path=d["path"]))
    n.tell(OTHER)
    t = Session(K, B, tap=tap, late={(c, h)} if late else ())
    if not fitted:
        acks = t.acks(lie=lambda g, p, j: g | dict(vals=plus(g["vals"], ONE)))
        return c in t.count and t.ready() and not any(acks[j] for j in B.good)
    rest = [x for x in K.good if x != h]

    def bent(p, true):
        def target(X, j):
            old = X["pts"][c]
            X["pts"][c] = [plus(old[0], off, lag([h] + (rest[:f] if j == 1 else rest[-f:]), p, h)), old[1]]
            vals, X["pts"][c] = true(X, j), old
            return vals
        return target
    for p in bad:
        K.p[p].target = bent(p, K.p[p].target)
    return bool(t.fix(t.acks())) and Session(B).misread()


def unlisted(n, N, T, f, bad):
    K, w = born(n, N, T, f, bad, finish=False)
    acks = w.acks()
    acks[first(bad)] = cheat(K, w, first(bad))[0]
    return bool(w.fix(acks)) and stalls(K)


def silent(n, N, T, f, bad): return stalls(born(n, N, T, f, bad)[0], silent=bad)


def later(n, N, T, f, bad, how):
    """A cheater with a true header lies in a later session."""
    K, w = born(n, N, T, f, bad, absent=[first(bad)] if how == "share" else [])
    c = first(bad)
    h, tap = outside(K, c), lambda m, l: m
    if how == "header":
        cheat(K, w, c)
    if how == "share":
        tap = lambda m, l: m | dict(share=plus(K.out["pos"][c]["share"], ONE[1:])) if m["frm"] == c and "head" in m else m
    if how == "item":
        tap = lambda m, l: m | dict(last=m["last"] | dict(item=plus(m["last"]["item"], ONE))) if (m["frm"], l) == (c, h) and "head" in m else m
    if how == "leaf":
        tap = lambda m, l: m | dict(leaves={x: [b[0], b[1] | dict(k=1)] for x, b in m["leaves"].items()}) if m["frm"] == c and "leaves" in m else m
    s = Session(K, tap=tap, cut={(c, h)} if how == "leaf" else ())
    return s.lacks() if how == "leaf" else s.misread()


def mixed(n, N, T, f, bad):
    """A cheater holds back its good, and complains with the stubs of one part and the total of the other."""
    K, _ = born(n, N, T, f, bad)
    c = first(bad)
    i = next(i for i in K.good if i not in K.absent and c not in after(i, set(K.p) - {i}, f))
    s = Session(K, cut={(i, c)})
    X, m = K.p[c].S[s.sid], s.frames[i, c]
    for t in (0, 1):
        L = [[r.give(c, h, **b) for r, b in zip(X["parts"][i], (m["new"], m["last"]))] for h in range(1, f + 2)]
        s.complain(dict(sid=s.sid, i=i, frm=c, head=X["deal"][i], part=t, stubs={h + 1: {k: b[t][k] for k in ("k", "cuthash", "leaves", "keyhash")} for h, b in enumerate(L)}, total=L[0][1 - t]["total"], path=L[0][1 - t]["path"]))
    return (s.sid, i) in n.convicted and n.fixes() > 0


def named(n, N, T, f, bad, true=False):
    """A cheater makes a lasting header in the name of an honest dealer, and shows a complaint under it to a reader. With true, the header is the stored one of a cheating dealer."""
    K, w = born(n, N, T, f, bad, finish=False)
    acks, c = w.acks(), first(bad)
    i, l = (c, outside(K, c)) if true else (next(i for i in K.good if c not in after(i, set(K.p) - {i}, f)), c)
    if true:
        acks[c], d = cheat(K, w, c, [0] * (V + 1), {l: ONE})
    else:
        d = deal(n, (w.sid, 0), K.p[c].taken[0], i, places(K.com), f, after(i, set(K.p) - {i}, f), [0] * (V + 1), {x: n.keys(OTHER, f, N, x) for x in K.p if x != i}, {l: ONE})
    w.fix(acks)
    s, R = Session(K, cut=() if true else {(i, c)}), K.start(K.good[0])
    L = {h: d["part"].give(l, h, d["keys"][l], d["items"][l], d["path"]) for h in range(1, f + 2)}
    return R.judge(opened=s.open, words=s.words, i=i, frm=l, stubs={h: {k: b[k] for k in ("k", "cuthash", "leaves", "keyhash")} for h, b in L.items()}, total=L[1]["total"], path=d["path"], lhead=d["part"].head)


def both(n, N, T, f, bad, two=True):
    """A cheater gives one member false items in both parts, or in the lasting part."""
    K, w = born(n, N, T, f, bad, finish=False)
    acks, c = w.acks(), first(bad)
    h = outside(K, c)
    acks[c] = cheat(K, w, c, [0] * (V + 1), {h: ONE})[0]
    K.p[c].bend["new"] = {h: [0, 1] + [0] * (ROWS - 1)} if two else None
    return bool(w.fix(acks)) and Session(K).lacks()


def copied(n, K, change):
    """Outside the bound: f + 1 identity keys of the signing committee, those of the cheaters and of one more position, endorse a changed copy."""
    out = wire(K.out)
    change(out)
    K.install(out, {p: K.p[p].sign("endorse", out["sid"], H(out)) for p in sorted(K.bad) + K.good[:1]})


def noise(n, N, T, f, bad):
    """The copy holds other nonces, so the stored bytes open under other pads. All honest positions join on values that are not their shares."""
    K, _ = born(n, N, T, f, bad, absent=[])
    copied(n, K, lambda out: [out["pos"][j].update(nonce=OTHER) for j in K.good])
    s = Session(K)
    return s.good() == K.good and all(x != y for j in K.good for x, y in zip(K.p[j].read, K.p[j].taken[1]))


def flips(n, N, T, f, bad):
    """The same keys flip one bit of the stored bytes at a time, and a cheater compares its items."""
    n.real = True
    K, _ = born(n, N, T, f, bad, absent=[])
    c = first(bad)
    j = next(i for i in K.good if c not in after(i, set(K.p) - {i}, f))
    true, old, got = K.out, Session(K).frames[j, c]["last"]["item"][1], 0
    weight = lag((0,) + after(j, set(K.p) - {j}, f), c, 0)
    for bit in range(8):
        K.out = true
        copied(n, K, lambda out: out["pos"][j].update(box=xor(out["pos"][j]["box"], (1 << (16 + bit)).to_bytes(2 * V + 2, "little"))))
        m = Session(K).frames.get((j, c))
        step_ = m and (m["last"]["item"][1] - old) * pow(weight, -1, PRIME) % PRIME
        if step_ not in (1 << bit, PRIME - (1 << bit)):
            return False
        got |= (step_ != 1 << bit) << bit
    return got == K.p[j].taken[1][1] % 256


def squares(n, N, T, f, bad):
    """A corrupt king in two sessions subtracts the parts of one place."""
    n.real = True
    K, _ = born(n, N, T, f, bad, absent=[])
    v, seen, mine, opened, truth = first(bad) - 1, [], {}, {}, {}
    for s in (Session(K), Session(K)):
        group = [(v + k) % N + 1 for k in range(2 * f + 1)]
        parts = {h: K.p[h].part(sid=s.sid, v=v) for h in group}
        known = {lab[1:3]: n.stream(k, 1, lab)[0] for c in bad if c in group for _, k, lab in K.p[c].pads(K.p[c].S[s.sid], v, group)}
        name = K.p[first(bad)].pads(K.p[first(bad)].S[s.sid], v, group)[0][2][0]
        for h in set(group) - set(bad):
            pairs = [(1 if h < l else -1, tuple(sorted((h, l)))) for l in group if l != h]
            seen.append(({(name, e): g for g, e in pairs if e not in known}, {(s.sid, h): lag(group, 0, h)}, (parts[h] - sum(g * known.get(e, 0) for g, e in pairs)) % PRIME))
        mine[s.sid], opened[s.sid] = {c: K.p[c].value(K.p[c].S[s.sid], V + v) for c in bad}, sum(parts.values()) % PRIME
        truth[s.sid] = read({h: K.p[h].value(K.p[h].S[s.sid], V + v) for h in K.good[:f + 1]}, 0)
    return roots(seen, mine, opened) == truth


def tries(n, N, T, f, bad):
    """All moves of cheaters with a false share, a second process, a refresh and a move, for rules whose drop shows nothing."""
    K, w = born(n, N, T, f, bad, finish=False)
    acks = w.acks()
    K.start(1).take_gives(opened=w.open, source=None, gives=w.given[1])
    acks[first(bad)] = cheat(K, w, first(bad))[0]
    w.fix({j: m for j, m in acks.items() if j not in K.absent[1:]})
    s = Session(K, K)
    s.move(K.absent)
    t = Session(K)
    t.release()
    return n.fixes() > 0 or s.false() or t.false() or not t.ready() or bool(n.convicted)
