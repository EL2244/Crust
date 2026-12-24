"""What recorded messages show once a good signer falls after it has erased its link keys: Frazil's lists and Serac's release.

Run: python3 resets-lift-seeds-links.py        (a few seconds)
All values lie in one prime field. Seeds give pieces for each set of f holders, pair keys give one entry for each label, and each message
is a linear form in these. A body, wrap or lock opens once its key lies in the span of what has shown, and its contents then join the span.
The count is the dimension of the forms on key, nonces and masks that the span holds. Blinds and factors that multiply a hidden value are
handed to the adversary, the verdict bit is 1, and challenges are numbers. The key has one coefficient for each lane of Frazil, and in Serac
one for the response and one for each block. Serac has no Check here.
"""
import random
import sys
from itertools import combinations

p = 2**31 - 1


def add(a, b, k=1):
    out = dict(a)
    for v, c in b.items():
        x = (out.get(v, 0) + k * c) % p
        if x: out[v] = x
        else: out.pop(v, None)
    return out


def total(xs):
    out = {}
    for x in xs: out = add(out, x)
    return out


def scale(a, k): return add({}, a, k)


class Span:
    def __init__(s): s.rows = {}
    def cut(s, a):
        a = dict(a)
        while True:
            hit = [v for v in a if v in s.rows]
            if not hit: return a
            v = max(hit); a = add(a, s.rows[v], -a[v])
    def put(s, a):
        a = s.cut(a)
        if not a: return False
        v = max(a); s.rows[v] = scale(a, pow(a[v], -1, p)); return True
    def has(s, a): return not s.cut(a)
    def meets(s, forms):
        """Dimension of the meet of the span with the span of forms."""
        t = Span(); free = sum(t.put(f) for f in forms)
        u = Span(); u.rows = dict(s.rows); return free - sum(u.put(f) for f in forms)


class World:
    def __init__(w, n, f, seed):
        w.n, w.f, w.sets, w.ids, w.rng = n, f, list(combinations(range(n), f)), {}, random.Random(seed)
        w.span, w.locked, w.pieces, w.entries = Span(), [], [], []
    def var(w, name):
        if name not in w.ids: w.ids[name] = len(w.ids)
        return {w.ids[name]: 1}
    def phi(w, U, x, at=0):
        r = 1
        for u in U: r = r * (x - u - 1) * pow(at - u - 1, -1, p) % p
        return r
    def wire(w, name, owner=None, at=0):
        """A value and its points. With an owner, it sums the sets without it."""
        sets = [U for U in w.sets if owner not in U]
        for U in sets:
            if (name, U) not in w.ids: w.pieces.append((U, w.var((name, U))))
        return total(w.var((name, U)) for U in sets), [total(scale(w.var((name, U)), w.phi(U, j + 1, at)) for U in sets if j not in U) for j in range(w.n)]
    def public(w, name):
        """Points of a wire that the adversary is handed."""
        c = [w.rng.randrange(1, p) for _ in range(w.f + 1)]
        return c[0], [sum(a * pow(j + 1, i, p) for i, a in enumerate(c)) % p for j in range(w.n)]
    def entry(w, use, a, b, label):
        name = (use, a, b, label)
        if name not in w.ids: w.entries.append((use, a, b, w.var(name)))
        return w.var(name)
    def pad(w, j, among, label):
        return total(scale(w.entry("pad", min(j, l), max(j, l), label), 1 if j < l else -1) for l in among if l != j)
    def send(w, x): w.span.put(x)
    def lock(w, keys, contents): w.locked.append((keys, contents))
    def fall(w, j, shows):
        for U, v in w.pieces:
            if j not in U: w.span.put(v)
        for use, a, b, v in w.entries:
            if j in (a, b) and shows(use, a, b): w.span.put(v)
        for name in list(w.ids):
            if name[0] == "own" and name[1] == j: w.span.put(w.var(name))
    def close(w):
        moved = True
        while moved:
            moved = False
            for item in list(w.locked):
                if all(w.span.has(k) for k in item[0]):
                    w.locked.remove(item); moved = True
                    for c in item[1]:
                        if isinstance(c, tuple): w.locked.append(c)
                        else: w.span.put(c)


def weights(among, at=0):
    out = {}
    for j in among:
        r = 1
        for l in among:
            if l != j: r = r * (at - l - 1) * pow(j - l, -1, p) % p
        out[j] = r
    return out


def rule(mode, g, fallen):
    """What the fall of g shows of its pair keys. Entries with another fallen party always show."""
    def shows(use, a, b):
        if (a if b == g else b) in fallen or mode == "lasting": return True
        if use in ("hand", "commit", "rho"): return True
        if use == "tag" and b == g: return True
        return (mode == "pads last" and use == "pad") or (mode == "tags last" and use == "tag")
    return shows


def frazil(n, f, first, second, gone, out, mode, tags=True, noise=True, seed=1):
    """List 1 runs among first and signs. Copies of the standing members of second take the same coin, attempt and kit on another message."""
    w = World(n, f, seed); T = len(first); lanes = [-(s + 1) for s in range(T - f)]
    s = [w.wire(("s", i), at=a) for i, a in enumerate(lanes)]; mu = [w.wire(("mu", i), at=a) for i, a in enumerate(lanes)]
    u, r, coin = w.wire("u"), w.wire("r"), w.wire("coin")
    xi = {l: w.wire(("xi", l), l) for l in range(n)}; xk = {l: w.wire(("xk", l), l) for l in range(n)}
    sg = {l: w.wire(("sg", l), l) for l in range(n)}; dl = {l: w.wire(("dl", l), l) for l in range(n)}
    def ell(i, x):
        v = 1
        for k, a in enumerate(lanes):
            if k != i: v = v * (x - a) * pow(lanes[i] - a, -1, p) % p
        return v
    panel = list(range(f + 1)); L = weights(panel)
    for i in range(len(lanes)):
        at0 = w.wire(("mu", i))[1]      # the same pieces, at the point 0
        for j in panel: w.send(add(add(w.var(("own", j, "noise", i)) if noise else {}, at0[j], -L[j]), total(scale(w.entry("commit", min(j, l), max(j, l), i), 1 if j < l else -1) for l in panel if l != j)))
    def run(S, senders, d, c):
        L = weights(S); keepers = S[:f + 1]
        tag = lambda a, b: w.entry("tag", a, b, d) if tags else {}
        for j in senders:
            w.send(add(scale(coin[1][j], L[j]), w.pad(j, S, (d, "coin"))))
            w.send(add(scale(add(scale(u[1][j], c), r[1][j]), L[j]), w.pad(j, S, (d, "mask"))))
            for l in S: w.send(total([scale(xi[l][1][j], L[j]), tag(j, l) if l != j else {}, w.pad(j, S, (d, "keys", l))]))
            for g in keepers: w.send(add(scale(xk[g][1][j], L[j]), w.pad(j, S, (d, "keeper", g))))
            chain = [add(xi[j][0], total(tag(l, j) for l in S if l != j))] + ([xk[j][0]] if j in keepers else [])
            terms = [add(scale(add(sg[l][1][j], dl[l][1][j]), L[j]), w.pad(j, S, (d, "body", l))) for l in S]
            point = total(scale(add(mu[i][1][j], s[i][1][j], c), ell(i, j + 1)) for i in range(len(lanes)))
            w.lock(chain, terms + [([add(sg[j][0], dl[j][0])], [point])])
    run(first, first, 1, 3)
    run(second, [j for j in second if j not in gone + out], 2, 5)
    for j in out: w.fall(j, lambda *a: True)
    for j in gone: w.fall(j, rule(mode, j, gone + out))
    w.close()
    return w.span.meets([x[0] for x in s + mu + [u, r]]) - len(lanes) - 1, w.span.meets([x[0] for x in s]), len(s), w.span.meets([u[0], r[0]])


def serac(n, f, S, gone, out, mode, kind, seed=1):
    """One attempt runs on true values among S and signs. Copies of the standing signers go on with two other challenges."""
    w = World(n, f, seed); helpers = [j for j in range(n) if j not in S][:2 * f + 1 - len(S)] if kind == 1 else []
    panel = sorted(S + helpers); L, Ls = weights(panel), weights(S)
    s1, u, r, a = (w.wire(k) for k in ("s1", "u", "r", "a"))
    lam = w.public("lambda"); fac = {i: w.public(("f", i)) for i in S}
    hand = lambda h, l, place: w.entry("hand", h, l, place)
    for h in helpers:
        for place, pt in (("u", u[1][h]), ("r", r[1][h])): w.send(add(scale(pt, L[h] * lam[1][h]), total(hand(h, l, place) for l in S)))
        for i in S: w.send(add(scale(a[1][h], L[h] * fac[i][1][h]), total(hand(h, l, ("fa", i)) for l in S)))
    T = len(S); runs = [[S[(k + t) % T] for t in range(T // 2 + 1)] for k in range(T)] if kind == 2 else [S]
    blocks, s2 = ([w.wire((x, k)) for k in range(len(runs))] for x in ("block", "s2"))
    def run(senders, d, c):
        for j in senders:
            for k, O in enumerate(runs):
                if j not in O: continue
                term = add(scale(add(blocks[k][1][j], s2[k][1][j], -16 * c), weights(sorted(O))[j]), w.pad(j, O, (d, "low", k)))
                if kind == 1: w.send(term)
                else: w.lock([w.entry("tag", l, j, (d, k)) for l in S if l != j], [term])
            if kind == 2:
                for k, O in enumerate(runs):
                    for l in O:
                        if l != j: w.send(w.entry("tag", j, l, (d, k)))
            w.send(add(scale(add(scale(u[1][j], c), r[1][j]), Ls[j]), w.pad(j, S, (d, "mask"))))
            z = total([w.var(("own", j, "y")), scale(s1[1][j], c * Ls[j]), w.pad(j, S, (d, "z"))])
            if kind == 1:
                delta = add(scale(u[1][j], c), r[1][j])
                w.send(total([scale(delta, L[j] * lam[1][j]), scale(a[1][j], -Ls[j]), total(scale(hand(h, j, "u"), -c) for h in helpers), total(scale(hand(h, j, "r"), -1) for h in helpers), w.pad(j, S, (d, "open"))]))
                key = w.var(("own", j, "key", d))
                for i in S: w.send(total([scale(a[1][j], L[j] * fac[i][1][j]), total(scale(hand(h, j, ("fa", i)), -1) for h in helpers), key if i == j else {}, w.pad(j, S, (d, "answer", i))]))
                w.lock([key], [z])
            else:
                for i in S[:f + 1]: w.send(add(scale(w.wire(("key", d, i), i)[1][j], Ls[j]), w.pad(j, S, (d, "release", i))))
                if j in S[:f + 1]: w.lock([w.wire(("key", d, j), j)[0]], [z])
                else: w.send(z)
    run(S, 1, 3)
    for d, c in ((2, 5), (3, 11)): run([j for j in S if j not in gone + out], d, c)
    for j in out: w.fall(j, lambda *q: True)
    for j in gone: w.fall(j, rule(mode, j, gone + out))
    w.close()
    noise = total(w.var(("own", j, "y")) for j in S if j not in gone + out)
    key = [x[0] for x in [s1] + s2]
    return w.span.meets(key + [u[0], r[0], noise] + [b[0] for b in blocks]) - len(runs) - 2, w.span.meets(key), len(key), w.span.meets(key[1:])


if __name__ == "__main__":
    done = []
    def say(good, text): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    five, seven = list(range(5)), list(range(7))
    F = [("Frazil, 5 of 5, one gone, one fallen with its keys, three copied", dict(n=5, f=2, first=five, second=five, gone=[0], out=[1])),
         ("Frazil, 5 of 5, one gone, four copied", dict(n=5, f=2, first=five, second=five, gone=[4], out=[])),
         ("Frazil, 5 of 5, two gone, three copied", dict(n=5, f=2, first=five, second=five, gone=[0, 3], out=[])),
         ("Frazil, any 5 of 7, the sets meet in one gone party and two copied", dict(n=7, f=2, first=[0, 1, 2, 3, 4], second=[0, 1, 2, 5, 6], gone=[0], out=[5])),
         ("Frazil, 3 of 4, one gone, two copied", dict(n=4, f=1, first=[0, 1, 2], second=[0, 1, 2], gone=[2], out=[]))]
    S = [("Serac, first kind, 3 of 5, one signer gone, one fallen, one copied", dict(n=5, f=2, S=[0, 1, 2], gone=[0], out=[1], kind=1)),
         ("Serac, first kind, 3 of 5, a signer and a helper gone, two copied", dict(n=5, f=2, S=[0, 1, 2], gone=[0, 3], out=[], kind=1)),
         ("Serac, first kind, 3 of 5, a signer gone, a helper fallen, two copied", dict(n=5, f=2, S=[0, 1, 2], gone=[2], out=[4], kind=1)),
         ("Serac, second kind, 5 of 5, one gone, one fallen, three copied", dict(n=5, f=2, S=five, gone=[0], out=[1], kind=2)),
         ("Serac, second kind, 5 of 7, two gone, three copied", dict(n=7, f=2, S=five, gone=[1, 4], out=[], kind=2))]
    print("Forms beyond those of the ideal steps; forms on the key alone. The fall shows hand pads, pads of Commit and tags toward the gone party.")
    show = lambda got: f"{got[0]}; {got[1]} of {got[2]}"
    for rows, fn in ((F, frazil), (S, serac)):
        for text, k in rows:
            got = fn(mode="links", **k); say(got[:2] == (0, 0), f"{text}: {show(got)}")
    print("Controls")
    for rows, fn in ((F, frazil), (S, serac)):
        for text, k in rows:
            got = fn(mode="lasting", **k); say(got[1] == got[2], f"lasting keys, {text}: {show(got)}")
    got = frazil(mode="pads last", **F[0][1]); say(got[1] == 0 and got[3] == 2, f"Frazil, pads of lists under a lasting key, tags under links: {show(got)}, and {got[3]} values under the mask of one kit")
    got = frazil(mode="links", tags=False, **F[0][1]); say(got[1] == got[2], f"Frazil, links with no tags: {show(got)}")
    got = frazil(mode="links", tags=False, **F[3][1]); say(got[1] == 2, f"the same on any 5 of 7, where two are copied: {show(got)}")
    got = frazil(mode="links", noise=False, **F[1][1]); say(got[1] == got[2], f"Frazil, links, with no noise in Commit: {show(got)}")
    got = serac(mode="pads last", **S[0][1]); say(got[1] == got[2], f"Serac, first kind, pads under a lasting key: {show(got)}")
    got = serac(mode="tags last", **S[3][1]); say(got[1] == got[3] == 2, f"Serac, second kind, tags under a lasting key, pads under links: {show(got)}, which are the blocks of the two runs that miss the gone signer")
    got = serac(mode="tags last", **S[4][1]); say(got[:2] == (0, 0), f"the same where each run holds one of two gone signers: {show(got)}")
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
