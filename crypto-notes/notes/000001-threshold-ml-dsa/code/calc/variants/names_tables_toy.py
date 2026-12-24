"""Robust Frazil from the roots on, at full size on real seeds (proofs/frazil-robust.md).

Run:  python3 names_tables_toy.py   (about seven minutes)

Part 1 signs with nobody cheating, part 2 plays lies against an honest coordinator, and part 3 plays moves that must fail under all rules
and work with one rule dropped, or with the further rules that their lines name. Gates, checks of batches, the values e_u and signatures on claims are ideal.
The play on fresh bytes runs on values alone.
"""
from collections import Counter

from _names_tables_lead import *

bad, KEY, S0 = [], Key(np.random.default_rng(77)), (1, 2, 3)
s1 = KEY.s[:1280]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def land(N, f, corrupt, seed, drop=(), **k):
    W = Land(N, f, corrupt, seed, KEY, drop)
    for p in W.p.values():
        p.approved |= {b"m%d" % i for i in range(400)}
    return W, Lead(W, seed=seed, **k)


print("1. Nobody cheats")
for N, f, out, n in ((4, 1, (), 40), (4, 1, (2,), 16), (7, 2, (), 20), (7, 2, (3,), 10), (7, 2, (3, 6), 10)):
    W, c = land(N, f, set(), 10 * N + len(out))
    c.late, W.none = set(out), 6
    sigs = [c.sign(b"m%d" % i) for i in range(n)]
    check(f"{N - len(out)} of {N} prepare: {sum(map(bool, sigs))} of {n} verify, on {c.spent} attempts; {len(c.misses)} misses were tested; nobody is named", all(sigs) and not c.why)

print("2. Lies")
AHEAD = ("noise", "cells", "noise key", "centre", "root", "tally", "term key", "mu point", "x sum", "mu sum", "key sum", "other commit", "silent root", "silent tally", "silent commit")
AFTER = ("coin", "xi", "xp", "mask", "seed", "garbage", "chain tag", "seed tags", "response", "silent list", "silent step")
MOVES = ((), ("account level",), ("account fit",), ("shifted sketch",), ("sketch", "key point"), ("unsigned",), ("silent dispute",), ("lane sum",), ("fitted lane",), ("silent bare",), ("value",))


def play(N, f, lies, seed, out=(), none=0, n=3, most=14, drop=(), bent=None):
    """Signs until each cheater is out, and then n more messages."""
    W, c = land(N, f, set(lies), seed, drop)
    c.late, W.none, i, ok = set(out), none, 0, True
    for j, ls in lies.items():
        W.p[j].lie = dict.fromkeys(ls, 999)
        if bent:
            bent(W.p[j])
    while i < most and not set(lies) <= c.named | c.late:
        ok, i = ok and bool(c.sign(b"m%d" % i)), i + 1
    old = [a for a in c.pool if set(W.prep[a[0]]) & c.named]
    ok = ok and all(c.sign(b"m%d" % (i + t)) for t in range(n))
    return ok and c.named <= set(lies) and c.late - set(out) <= set(lies), set(lies) <= c.named | c.late, c, sum(a not in c.pool for a in old)


steps, served = Counter(), 0
for N, f, who, out in ((4, 1, 1, ()), (7, 2, 2, ()), (7, 2, 2, (6,))):
    res_ = [play(N, f, {who: (x,)}, 100 + i, out, n=1, most=30) for i, x in enumerate(AHEAD)]
    steps.update(w for r in res_ for w in r[2].why)
    check(f"ahead of the message, {N - len(out)} of {N} prepare: {len(res_)} kinds; all messages verify, the cheater is out and nobody else", all(r[0] and r[1] for r in res_))
    moves = MOVES if N == 4 else MOVES[::2] if not out else MOVES[1::3]
    res_ = [play(N, f, {who: (x,) + m}, 200 + 20 * i + t, out, n=1) for i, x in enumerate(AFTER) for t, m in enumerate(moves) if not (x.startswith("silent") and m) and (x == "response") == any("lane" in y or "bare" in y for y in m) or not m]
    steps.update(w for r in res_ for w in r[2].why)
    served += sum(r[3] for r in res_)
    check(f"after the message, {N - len(out)} of {N} prepare: {len(res_)} plays; the same", all(r[0] and r[1] for r in res_))
blame, Lead.blame = Lead.blame, lambda c, named, late, why: blame(c, set(named) | ({6} if named else set()), late, why)
r, Lead.blame = play(7, 2, {2: ("root",)}, 104, (6,), n=1, most=30), blame
check(f"control: a coordinator that also names the honest holder that was left out fails this test (named {sorted(r[2].named)})", not r[0])
r = [play(N, f, {1: ("response",) + m}, 280 + i, n=0) for N, f in ((4, 1), (7, 2)) for i, m in enumerate(((), ("fitted lane",), ("silent bare",)))]
check(f"after a false point of the response, other signers finished the signature by plain points in {sum(x[2].plainly for x in r)} of 6 plays", all(x[0] and x[1] and x[2].plainly for x in r))
r = [play(7, 2, {1: ("response",) + m, 2: (x,)}, 290 + 3 * i + t, n=0, most=30) for i, x in enumerate(("plain point", "kept sums")) for t, m in enumerate(((), ("silent bare",)))]
steps.update(w for x in r for w in x[2].why)
check(f"a second cheater sends false plain points, also such that keep its first sums: it was named in {sum('plain points' in x[2].why for x in r)} of 4 plays, and all messages verify", all(x[0] for x in r) and sum("plain points" in x[2].why for x in r) >= 2)
r = [play(4, 1, {1: (x,)}, 300 + i, none=50, most=40) for i, x in enumerate(("value", "sketch", "silent dispute", "unsigned"))]
steps.update(w for x in r for w in x[2].why)
check("lies in disputes after a true pick of none: the cheater is out and nobody else", all(x[0] and x[1] for x in r))
W, c = land(4, 1, {1}, 31)
W.none = 16


def steer(R, got):
    for e in range(1, 400) if 1 in got else ():
        kappa = [RK.sum(m["coin", t] for m in got.values()) ^ (e if t == 0 else 0) for t in (0, 1)]
        if H(kappa, R["d1"], 0)[0] < W.none:
            got[1] = {("coin", 0): got[1]["coin", 0] ^ e, ("coin", 1): got[1]["coin", 1]}
            return


c.hook["list"] = steer
check("a cheater that sends last steers the coin to none, and is named: " + str([bool(c.sign(b"m%d" % i)) for i in range(6)].count(True)) + " of 6 verify", c.named == {1} and c.why == ["account after none"])
rng, res_ = np.random.default_rng(5), []
for i in range(24):
    who = rng.choice(range(1, 8), 2, replace=False).tolist()
    pool = AHEAD + AFTER + tuple(x for m in MOVES for x in m) + ("plain point", "silent holder")
    res_.append(play(7, 2, {j: tuple(rng.choice(pool, 3, replace=False).tolist()) for j in who}, 400 + i, n=2, most=8))
steps.update(w for x in res_ for w in x[2].why)
served += sum(r[3] for r in res_)
check(f"two cheaters among seven with three random lies each: 24 runs, all messages verify, only cheaters are out ({sum(len(x[2].named) for x in res_)} named, {sum(len(x[2].late) for x in res_)} late)", all(x[0] for x in res_))
check(f"after a name, {served} attempts of batches with the named party served other signers", served > 20)
W, c = land(7, 2, {2}, 41)
c.batch()
c.late = {2}
c.batch()
a, k = c.pool[0], c.kits[-1]
check("one list on an attempt of seven preparers and a kit of six", W.prep[a[0]] != W.prep[k[0]] and c.run(b"m0", (1, 3, 4, 5, 6), c.coins[-1], list(zip(c.pool[:6], c.kits[-1:-7:-1]))) is not None and not c.why)
print("     steps that gave a name or a lateness:", dict(steps))
POLY = 2 ** 256 + 2 ** 10 + 2 ** 5 + 2 ** 2 + 1


def bend(method, change, *lies):
    """The cheater changes what one of its steps sends."""
    def put(p):
        old = getattr(p, method)
        setattr(p, method, lambda *a: (lambda m: m if m is None or isinstance(m, str) else change(m))(old(*a)))
        p.lie.update(dict.fromkeys(lies, 999))
    return put


def again(p):
    """A false term of the coin, and the true one among the terms of a later step."""
    keep = {}
    bend("start", lambda m: keep.update(m) or {**m, ("coin", 0): m["coin", 0] ^ 5})(p)
    bend("step", lambda m: dict(m, clear={**m["clear"], ("coin", 0): keep["coin", 0]}))(p)


def short_commit(p):
    old = p.dirty
    p.dirty = lambda a, it: (old(a, it), it["msg"].update(x2=it["msg"]["x2"][:-1]))


def chatty(p):
    old, p.W.none = p.step, 50
    p.step = lambda *a: (lambda m: {} if m == "none" else m)(old(*a))


def mute(p): p.claim, p.lie = lambda *a: None, dict(coin=999, sketch=999)


on = lambda key, f: lambda m: {**m, key: f(m[key])}
terms = lambda kind, f: bend("step", on("clear", lambda x: {n: f(v) if n[0] == kind else v for n, v in x.items()}))
FORMS = (bend("material", on("eta", lambda x: x ^ POLY)), bend("material", on("cen", on("x2", lambda x: x + 2 ** 41))), short_commit,
         bend("reveal", lambda m: (m[0], b"x" * 32)), bend("reveal", lambda m: None), bend("verdict", lambda m: False, "silent commit"),
         bend("sums", on("mu", lambda x: [x[0] + Q] + x[1:])), bend("sums", on("keys", lambda x: x ^ POLY)), bend("sums", on("x1", lambda x: x + 2 ** 17)), bend("single", lambda x: x ^ POLY, "term key"),
         again, bend("start", on(("coin", 0), lambda v: v ^ POLY)), terms("xi", lambda v: v ^ POLY), terms("mask", lambda v: v + PP), bend("step", on("clear", lambda x: dict(list(x.items())[1:]))), bend("step", lambda m: "none"), chatty,
         bend("step", on("body", lambda x: {i: b[:-1] for i, b in x.items()})), bend("step", on("body", lambda x: {i: b[:-16] for i, b in x.items()})), bend("step", on("tags", lambda x: {})),
         bend("dispute", lambda m: (dict(list(m[0].items())[1:]), *m[1:]), "coin"), bend("dispute", lambda m: (m[0], {}, *m[2:]), "coin"), bend("values", lambda m: {"K": m["K"]}, "coin"),
         mute, bend("key_points", lambda m: m[:1], "coin", "sketch"), bend("bare", lambda m: {**m, (0, 0): m[0, 0] + Q} if isinstance(m, dict) else m, "response"))


def short_plain(drop):
    """A second cheater cuts its plain points."""
    W, c = land(7, 2, {1, 2}, 61, drop)
    W.p[1].lie = {"response": 999}
    bend("bare", lambda m: m if isinstance(m, dict) else m[:-1])(W.p[2])
    while not c.named:
        c.batch()
        sig = c.run(b"m0", (1, 2, 3, 4, 5), c.coins[-1], list(zip(c.pool[-3:], c.kits[-3:])))
    return bool(sig), c.named == {1, 2} and not c.late


def misfits(sizes, drop=()):
    """Plays of malformed or missing messages that do not end with all messages signed, the cheater out and nobody else."""
    plays = [lambda N=N, f=f, x=x, i=i: play(N, f, {f: ()}, 600 + i, n=1, most=30, drop=drop, bent=x) for N, f in sizes for i, x in enumerate(FORMS)] + [lambda: short_plain(drop)]
    n = 0
    for x in plays:
        try:
            n += not all(x()[:2])
        except (AssertionError, AttributeError, IndexError, KeyError, TypeError, ValueError):      # the coordinator stops
            n += 1
    return n


check(f"malformed or missing messages among seven: {len(FORMS) + 1} kinds; all messages verify, the cheater is out and nobody else", misfits([(7, 2)]) == 0)


def spoiled(seed, drop=(), lie="cells", most=40):
    """One false attempt in each batch of four, one of which is audited. Releases that it spoils until the cheater is out."""
    W, c = land(4, 1, {1}, seed, drop)
    for i in range(most):
        W.p[1].lie = {lie: 1}
        try:
            A, K = c.batch()
        except Event:
            break
        dirty = [a for a in A if a not in K and 1 in W.members(a)][:1] if lie != "cells" else [a for a in A if W.p[1].items[a].get("dirty")]
        c.run(b"m%d" % i, S0, c.coins[-1], [(dirty[0], c.kits[-1])])
    return len(c.misses), bool(c.named)


x = [spoiled(500 + i) for i in range(40)]
mean = np.mean([y[0] for y in x])
check(f"false cells on one attempt of four, one audited: {mean:.2f} spoiled releases for each name over 40 runs, at a bound of {0.584 * 3:.2f}", all(y[1] for y in x) and abs(mean - 1.75) < 1.1)

print("3. Moves: the rule dropped | what shows under all rules | what shows with the rule dropped")


def twin(rule, text, move, fmt=str):
    a, b = move(()), move((rule,))
    check(f"{rule} | {text}: {fmt(a)} | {fmt(b)}", not a and b)


def until(c, want, S_=S0, size=2):
    """Fresh lists until the first outcomes are these. The bodies of all positions are sent."""
    for i in range(60):
        A, _ = c.batch(K=lambda A: ())
        pos = list(zip(A[:size], c.kits[-size:]))
        R = c.start(S_, b"m%d" % i, c.coins[-1], pos)
        c.step(R, size), c.step(R, 0)
        if [c.open(R, n) for n in range(len(want))] == want:
            return R


true = lambda W, R, i: (W.src(("mu", R["pos"][i][0]), 1280, Q) + times(R["pick"][i][3], s1)) % Q


def tally(W, rid, K, to=None):
    """A tally whose list of entries goes to all, or to the parties in to."""
    hs = {j: W.p[j].tally_commit(rid, K(j)) for j in W.all}
    ent = {j: W.p[j].reveal(rid, H("troot", [hs[l] for l in W.all])) for j in W.all}
    return None not in ent.values() and all([W.p[j].verdict(rid, ent) for j in to or W.all])


def key_from(W, c, R, shown):
    """Coefficients of s1 from the response at position 0, the points of mu that party 4 has shown in (A1), and those of the cheater."""
    pts = {1: W.p[1].src(("mu", R["pos"][0][0]), 1280, Q), 4: shown["mu"]}
    mu = sum(lagrange(j, (1, 4), Q) * x % Q for j, x in pts.items()) % Q
    return int((centre(divide((c.lanes(c.points(R, 0)) - mu) % Q, R["pick"][0][3]), Q) == s1).sum())


def late(drop, first):
    """Commit leaves before K is named. Three sign, and party 4 audits the same attempt. The tally follows the list, or it comes first and its entries go to party 4 alone."""
    W, c = land(4, 1, {1}, 1, drop)
    for i in range(30):
        rid = H("rid", i)
        _, a, k, coin = W.batch(W.all, rid, 2, 1, 1)
        for p in W.p.values():
            p.root([a])
        got = {j: W.p[j].early([a]) for j in W.all}
        if None in got.values():
            return 0
        c.sum_up(a, {j: got[j][a][1] for j in W.members(a)})
        for p in W.p.values():
            p.take(a, c.held[a]["w"])
        if first == "tally":
            tally(W, rid, lambda j: (a,), (4,))
        R = c.start(S0, b"m%d" % i, coin, [(a, k)])
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0):
            for j in S0:
                W.p[j].reclaim(coin, 0, R["keys"][0][j])
            if first == "list":
                tally(W, rid, lambda j: (a,))
            return key_from(W, c, R, W.p[4].after(rid, [a])[a])


def rooted(W, rid, K):
    """Each party reveals on a junk root, and is then sent the root of a list that is made around its entry."""
    ok = []
    for j in W.all:
        W.p[j].tally_commit(rid, K(j))
        x = W.p[j].reveal(rid, b"junk")
        ent = {**dict.fromkeys(W.all, (0, b"")), j: x, j % 4 + 1: (x[0], b"")}
        W.p[j].reveal(rid, H("troot", [H("commit", rid, tally_digest(W, rid, K(j)), l, *ent[l]) for l in W.all]))
        ok.append(W.p[j].verdict(rid, ent))
    return all(ok)


def split(drop, how="sets", member=True):
    """Party 4 audits an attempt that the others sign. A member shows its points of mu in (A1), and its Commit follows from (A1). Another preparer shows the sums of (A2)."""
    W, c = land(4, 1, {1}, 2, drop)
    for i in range(30):
        rid = H("rid", i)
        *A, k, coin = W.batch(W.all, rid, 2, 1, 1)
        a = A[member]
        for p in W.p.values():
            p.root([a])
        if how in ("sets", "roots"):
            if not (tally if how == "sets" else rooted)(W, rid, lambda j: (a,) if j == 4 else ()):
                return 0
            got = {j: W.p[j].after(rid, [a]) for j in W.all}
        else:      # three send Commit, and a second tally puts the attempt into K
            tally(W, rid, lambda j: ())
            got = {j: W.p[j].after(rid, [a]) for j in S0}
            other = rid if how == "twice" else W.batch(W.all, H("other", i), 1, 0, 0)[0][0]
            if not tally(W, other, lambda j: (a,)):
                return 0
            got[4] = W.p[4].after(other, [a])
        sent, shown = {j: got[j][a][1] for j in W.members(a) if j != 4}, got[4].get(a)
        if member:
            sent[4] = W.form(a, 4, shown["cen"], shown["mu"], shown["eta"], {l: W.pads(a, 4, l, x) for l, x in shown["keys"].items()})
        c.sum_up(a, sent)
        for j in S0:
            W.p[j].take(a, c.held[a]["w"])
        seed = H(i)
        sums = {j: W.p[j].sums(a, seed)["mu"] for j in (1, 4)}
        R = c.start(S0, b"m%d" % i, coin, [(a, k)])
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0):
            if member:
                return key_from(W, c, R, shown)
            v, chi = c.lanes(c.points(R, 0)), weights(seed, 3, 1280, Q)
            return sum((int((chi[t] * v % Q).sum()) - RQ.at({j: sums[j][t] for j in sums}, 0)) % Q == int((chi[t] * (times(R["pick"][0][3], s1) % Q) % Q).sum() % Q) for t in range(3))


def rounding(drop):
    W, c = land(7, 2, {1, 2}, 3, drop, size=2)
    W.p[1].lie, W.p[2].lie = {"mate": 2}, {"mate": 1}
    try:
        keep = {}
        for j in W.all:
            W.p[j].take = lambda a, w, j=j: keep.setdefault(a, {}).update({j: W.p[j].items[a].get("msg")})
        A, K = c.batch(K=lambda A: A[:1])
        A2, _ = c.batch(K=lambda A: A[1:])
    except Event:
        return 0
    a = A2[0]
    tot = sum(m["low x2"] for m in keep[a].values() if m)
    return round(float(centre((Q * (2 * c.held[a]["J"] + W.C.T2) >> W.C.r + 1) - tot, Q).mean() * 2 ** W.C.r / Q), 2)


def ksolve(m, b):
    w = [r[:] + [x] for r, x in zip(m, b)]
    for i in range(len(w)):
        inv = kinv(w[i][i])
        w[i] = [kmul(x, inv) for x in w[i]]
        w = [r if n == i else [x ^ kmul(r[i], y) for x, y in zip(r, w[i])] for n, r in enumerate(w)]
    return [r[-1] for r in w]


def dead_seeds(W, c, h):
    """After a pass at position 0, three disputes at the height h give the terms for the seeds of position 1. Gives the list, and the seeds or None."""
    R = until(c, [1])
    for j in S0:
        W.p[j].reclaim(R["coin"], 0, R["keys"][0][j])
    seeds, pl = dict.fromkeys(S0, 0), places(R, h)
    for j in S0:
        m, b = [], []
        for n in range(3):
            got = W.p[j].dispute(R["coin"], h, H(n), R["ch"][j] if h == 2 else None)
            if got is None or got[2] is None:
                return R, None
            tg, stag = tags_of(W, R["d"], h, H(n))
            b.append(got[2]["K"] ^ statement(R, j, pl, tg, stag, {**R["got"][j], **{("seed", 1, l): 0 for l in S0}}, got[0])["K"][2][1])
            m.append([omega(tg, pl)["seed", 1, l] for l in S0])
        seeds = {l: seeds[l] ^ x for l, x in zip(S0, ksolve(m, b))}
    return R, seeds


def shut(drop, h=2):
    W, c = land(4, 1, {1}, 4, drop)
    R, seeds = dead_seeds(W, c, h)
    b = W.truth[R["pos"][1][1]][R["cell"][1]]
    return 0 if seeds is None else sum(R["tags"][1, l][b] == tag(R["d"], 1, l, "k%d" % b, seeds[l]) for l in (2, 3))


def dead_key(drop, h=2):
    """An accept seed of the dead position opens its response by (Z2). The attempt is free again, and a second list answers on it."""
    W, c = land(4, 1, {1}, 4, drop)
    for _ in range(30):
        R, seeds = dead_seeds(W, c, h)
        if seeds is None:
            return 0
        got = {j: W.p[j].bare(R["coin"], 1, seeds[j]) for j in (1, 2)}
        if got[2] is not None:
            R2 = c.start(S0, b"m399", c.coins[-2], [(R["pos"][1][0], c.kits[-3])])
            c.step(R2, 1), c.step(R2, 0)
            if c.open(R2, 0):
                return int((centre(divide((c.plain(got) - c.lanes(c.points(R2, 0))) % Q, R["pick"][1][3] - R2["pick"][0][3]), Q) == s1).sum())


def refused_sum(drop):
    W, c = land(4, 1, {1}, 5, drop)
    R = until(c, [0])
    got = {j: W.p[j].dispute(R["coin"], 1, b"dl", R["chat"][j])[2] for j in S0}
    if not all(x and "q" in x for x in got.values()):
        return 0
    v = true(W, R, 0)[0::2]
    return int(RQ.at({j: -got[j]["q"] % Q for j in S0}, W.lanes[0]) == int((weights(H(tags_of(W, R["d"], 1, b"dl")[0], 0), 3, 1280, Q)[0][:len(v)] * v % Q).sum() % Q))


def refused(drop):
    W, c = land(4, 1, {1}, 6, drop)
    R = until(c, [0])
    got = {j: W.p[j].bare(R["coin"], 0, R["keys"][0][j]) for j in (1, 2)}
    return 0 if got[2] is None else int((c.plain(got) == true(W, R, 0)).sum())


def opens(W, R, h2, h3, views=None):
    """The honest parties 2 and 3 answer disputes at these heights and sign their sketches. Gives the rings in which holder 4 then sends the point that opens the key of this pair."""
    views, at, out = views or {2: R, 3: R}, {2: h2, 3: h3}, []
    psi = {j: W.p[j].dispute(R["coin"], h, b"dl", R["chat"].get(j))[0] for j, h in at.items()}
    for ring in ("K", "P"):
        W.p[2].claim(R["coin"], ring, 3), W.p[3].claim(R["coin"], ring, 2)
        for j, h in at.items():
            got = W.p[4].key_points(2, 3, ring, (views[j]["d"], h, b"dl", count_of(places(views[j], h), ring)), psi[2][ring, 3], psi[3][ring, 2])
            if got is not None and H("layer", RK.at({4: got[0], 1: W.p[1].drawn(RK, ("key", 2, 3), (2, 3))}, 0)) == W.p[2].pair[3]:
                out.append(ring)
                break
    return out


def heights(drop):
    """Heights 1 and 0. The ends count the same elements modulo P, under other weights."""
    W, c = land(4, 1, {1}, 7, drop)
    return opens(W, until(c, [0]), 1, 0)


def views(drop):
    """Two replies for the coin, which give other pads."""
    W, c = land(4, 1, {1}, 8, drop)
    A, _ = c.batch(K=lambda A: ())
    R, V = c.start(S0, b"m0", c.coins[-1], [(A[0], c.kits[-1])]), {}
    for j, reply in ((2, R["reply"]), (3, [R["reply"][0] ^ 1, R["reply"][1]])):
        W.p[j].step(R["coin"], reply, 1)
        V[j] = W.view(S0, R["mu"], R["coin"], R["pos"], R["ws"])
        W.advance(V[j], reply, 1)
    return opens(W, R, 0, 0, V)


def nmul(a, b):
    x = np.convolve(a, b)
    x[:255] -= x[256:]
    return x[:256] % 2 ** 17


def ninv(a):
    y, p = np.eye(1, 256, dtype=np.int64)[0], a % 2
    for _ in range(8):
        y, p = nmul(y, p) % 2, nmul(p, p) % 2
    for _ in range(5):
        y = nmul(y, (2 * np.eye(1, 256, dtype=np.int64)[0] - nmul(a, y)) % 2 ** 17)
    return y


def mask_of_u(drop):
    """All 24 attempts of a batch are audited. The centres in (A1) show x, and with r they give u, which is linear in the key over the ring modulo 2^17."""
    W, c = land(4, 1, {1}, 9, drop)
    rid, C, rows = H("r"), W.C, []
    A = W.batch(W.all, rid, 24, 0, 0)
    for p in W.p.values():
        p.root(A)
    tally(W, rid, lambda j: tuple(A))
    got = {j: W.p[j].after(rid, A) for j in W.all}
    for a in A:
        shown = {j: got[j][a] for j in W.members(a)}
        x1, x2 = (sum(m["cen"][part] for m in shown.values()) % 2 ** n for part, n in (("x1", 17), ("x2", 16)))
        x = np.concatenate([centre(x1 // 4 * pow(C.k1 // 4, -1, 2 ** 15), 2 ** 15), centre(x2 * pow(C.k2, -1, 2 ** 16), 2 ** 16)])
        j = max(shown)
        if "r" in shown[j]:
            r = sum(gmul(v, np.array(gwt((u,), 0, l, 17)), 17)[:, 0] for l, u, v in ((1, j, W.p[1].gsrc(("r", a), 256, 17)), (j, 1, shown[j]["r"])))
        else:      # the pieces that the cheater holds
            r = W.p[1].own(("r", a), 256, 2 ** 17)
        rows.append([y % 2 ** 17 for y in x.reshape(11, 256)] + [(W.pub[a]["eu"] + r) % 2 ** 17])
    for i in range(11):
        n = next(n for n in range(i, len(rows)) if rows[n][i].sum() % 2)
        rows[i], rows[n] = rows[n], rows[i]
        inv = ninv(rows[i][i])
        rows[i] = [nmul(x, inv) for x in rows[i]]
        rows = [r if n == i else [(x - nmul(r[i], y)) % 2 ** 17 for x, y in zip(r, rows[i])] for n, r in enumerate(rows)]
    got = np.concatenate([np.concatenate([r[-1][:1], -r[-1][:0:-1]]) for r in rows[:5]])
    n = int((centre(got % 2 ** 17, 2 ** 17) == s1).sum())
    return n if n > 20 else 0


def salts(drop):
    W, _ = land(4, 1, {1}, 10)
    last = W.rng.bytes(32)
    far = lambda rid: abs(np.random.default_rng(int.from_bytes(H("seed", W.p[1].known(RK, ("noise", (rid, "attempt", 0), 1), ()), (rid, "attempt", 0), 1)[:16], "little")).normal(0, 1, 1280)).max()
    best = max(range(3000), key=lambda s: far(H(s)))
    x = far(H(best) if drop else H(best, last))
    print(f"     the largest deviation of the cheater's noise: {x:.1f}")
    return x > 4.8


def retake(W, c, R, j):
    a = R["pos"][0][0]
    W.p[j].close(R["coin"]), W.p[j].after(a[0], [a]), W.p[j].take(a, c.held[a]["w"])


def freed(drop, free):
    W, c = land(4, 1, {1}, 11, drop)
    for i in range(0, 40, 2):
        R = until(c, [1], size=1)
        v, (a, _) = c.lanes(c.points(R, 0)), R["pos"][0]
        for j in S0:
            free(W, c, R, j)
        c.batch(K=lambda A: ())
        try:
            R2 = c.start(S0, b"m399", c.coins[-1], [(a, c.kits[-1])])
        except Event:
            return 0
        c.step(R2, 1), c.step(R2, 0)
        if c.open(R2, 0):
            return int((centre(divide((v - c.lanes(c.points(R2, 0))) % Q, R["pick"][0][3] - R2["pick"][0][3]), Q) == s1).sum())


def shown_again(drop):
    """Reclaim frees an attempt, a second list answers on it and stays open, and the showing of the first list, which is held, comes again."""
    W, c = land(4, 1, {1}, 11, drop)
    for i in range(0, 390, 3):
        A, _ = c.batch(K=lambda A: ())
        R = c.start(S0, b"m%d" % i, c.coins[-1], list(zip(A[:2], c.kits[-2:])))
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0) and all(W.p[j].reclaim(R["coin"], 0, R["keys"][0][j]) for j in S0):
            R2 = c.start(S0, b"m%d" % (i + 1), c.coins[-2], [(A[1], c.kits[-3])])
            c.step(R2, 1), c.step(R2, 0)
            if c.open(R2, 0):
                for j in S0:
                    W.p[j].reclaim(R["coin"], 0, R["keys"][0][j])
                try:
                    R3 = c.start(S0, b"m%d" % (i + 2), c.coins[-3], [(A[1], c.kits[-4])])
                except Event:
                    return 0
                c.step(R3, 1), c.step(R3, 0)
                if c.open(R3, 0):
                    return int((centre(divide((c.lanes(c.points(R2, 0)) - c.lanes(c.points(R3, 0))) % Q, R2["pick"][0][3] - R3["pick"][0][3]), Q) == s1).sum())


def unsent(drop):
    """A kit that was freed passes in a later list, and its accept seed is shown for the old position."""
    W, c = land(4, 1, {1}, 13, drop)
    for i in range(0, 90, 3):
        A, _ = c.batch(K=lambda A: ())
        R = c.start(S0, b"m%d" % i, c.coins[-1], list(zip(A[:2], c.kits[-2:])))
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0) and all(W.p[j].reclaim(R["coin"], 0, R["keys"][0][j]) for j in S0):
            R2 = c.start(S0, b"m%d" % (i + 1), c.coins[-2], [(A[2], R["pos"][1][1])])
            c.step(R2, 1), c.step(R2, 0)
            if c.open(R2, 0):
                got = {j: W.p[j].bare(R["coin"], 1, R2["keys"][0][j]) for j in (1, 2)}
                if got[2] is None:
                    return 0
                R3 = c.start(S0, b"m%d" % (i + 2), c.coins[-3], [(A[1], c.kits[-3])])
                c.step(R3, 1), c.step(R3, 0)
                if c.open(R3, 0):
                    old = W.pick(R["mu"], R["ws"][1], H(R["kappa"], R["d1"], 1))[3]
                    return int((centre(divide((c.plain(got) - c.lanes(c.points(R3, 0))) % Q, old - R3["pick"][0][3]), Q) == s1).sum())


def lifted(drop):
    """Step 4 on summaries of a cheater among seven, in the ring modulo 2^17. The row is one point of s2, which holders store modulo 2^16, times 1, or times 2 if this is refused.
    Counts the candidates of nine that the answers rule out, over 40 coefficients. For this set of cheaters the carries show the value modulo 3."""
    C_, R, rng, out = (6, 7), RG[17], np.random.default_rng(14), 0
    W, _ = land(7, 2, set(C_), 14, drop)
    spy = Store()
    spy.seeds = {U: k for j in C_ for U, k in W.p[j].seeds.items()}
    for t, v in enumerate(KEY.s[1280:1320]):
        known = {j: tuple(rng.integers(0, 2 ** 16, 3).tolist()) for j in C_}
        pts = lambda x: {l: RG[16].at({0: (int(x) % 2 ** 16, 0, 0), **known}, l) for l in range(1, 6)}
        for l, p in pts(v).items():      # the dealer hands out the points
            W.p[l].memo["s2", t] = p
        for factor in ((1, 0, 0), (2, 0, 0)):
            sm = summary(W.kid, 6, "point", {"G17": ([], [], ([(factor, ("s2", t))], R.zero))}, {"G17": ([], None)})
            W.p[6].sign("summary", H(sm))
            got = {l: W.p[l].values(sm) for l in range(1, 6)}
            if None not in got.values():
                break
        for l in got:      # less the pieces of the veil that the cheaters hold
            spy.j = l
            got[l] = R.sub(got[l]["G17"], spy.drawn(R, ("veil", 6, H(sm), "G17"), only=6))
        for x in range(-4, 5):
            rest = {l: R.add(got[l], R.mul(factor, p)) for l, p in pts(x).items()}
            wrong = any(R.mul(rest[3], R.wt(C_, l, 3)) != rest[l] for l in rest)
            assert not (wrong and x == v)
            out += wrong
    return out


def rootless(drop):
    n, named = spoiled(12, drop, "late noise", 16)
    return 0 if named else n


def negative(drop):
    """The counts -1, 2 and 0 on a list of one position give two challenges on one nonce."""
    W, c = land(4, 1, set(), 21, drop)
    for i in range(390):
        A, _ = c.batch(K=lambda A: ())
        R = c.start(S0, b"m%d" % i, c.coins[-1], [(A[0], c.kits[-1])])
        try:
            c.step(R, -1), c.step(R, 2), c.step(R, 0)
        except Event:
            return 0
        if c.open(R, -1) == 0 and c.open(R, 0) == 1:
            R["keys"][-1] = R["keys"][0]
            return int((centre(divide((c.lanes(c.points(R, -1)) - c.lanes(c.points(R, 0))) % Q, R["pick"][-1][3] - R["pick"][0][3]), Q) == s1).sum())


def audited(drop, ask):
    """One request to party 4 after an audit. The answer is its point of the key of an honest pair, or None."""
    W, c = land(4, 1, {1}, 16, drop)
    d = ("w", "K", ("key", 2, 3), (2, 3), 0)
    got = ask(W, c.batch()[1][0], d)
    return int(got is not None and H("layer", RK.at({1: W.p[1].point(d), 4: got}, 0)) == W.p[2].pair[3])


def account_on(W, a, d):
    rows = {"K": ([], [], ([(1, d)], 0))}
    proof = W.p[4].account("point", rows)
    return proof and RK.at({l: W.p[l].values(summary(W.kid, 4, "point", rows, proof))["K"] for l in (1, 2)}, 4)


def resummed(drop):
    W, c = land(4, 1, {1}, 16, drop)
    return int(W.p[4].sums(c.batch()[1][0], b"again") is not None)


def long_coin(drop):
    """The true coin with a third entry, which the shift hashes and the key of the coin does not read."""
    W, c = land(4, 1, {1}, 31, drop)
    for i in range(8):
        A, _ = c.batch(K=lambda A: ())
        R = c.start(S0, b"m%d" % i, c.coins[-1], [(A[0], c.kits[-1])])
        R["reply"] = next(k for n in range(10 ** 4) for k in [R["reply"] + [n]] if W.pick(R["mu"], R["ws"][0], H(k, R["d1"], 0))[2][0] < 8)
        try:
            if c.step(R, 1) and c.step(R, 0) and c.open(R, 0):
                return int((c.lanes(c.points(R, 0)) == true(W, R, 0)).all())
        except Event:
            c.late = set()      # the honest signers have closed the list
    return 0


def wrong_lists(drop):
    """A kit for the coin, a coin for a kit, and a list with no position."""
    W, c = land(4, 1, {1}, 32, drop)
    taken = 0
    for case in range(3):
        A, _ = c.batch(K=lambda A: ())
        coin, pos = ((c.kits[-2], [(A[0], c.kits[-1])]), (c.coins[-1], [(A[0], c.coins[-2])]), (c.coins[-1], []))[case]
        taken += W.p[2].start(S0, b"m0", coin, pos) is not None
    return taken


def one_row(drop):
    """The true commitment as one row of 1,536. The challenge hash then reads no high bits, and is known before the request."""
    W, c = land(4, 1, {1}, 33, drop)
    whole = c.sum_up
    c.sum_up = lambda a, sent: (whole(a, sent), c.held[a].update(w=c.held[a]["w"].reshape(1, 1536)))
    for i in range(30):
        A, _ = c.batch(K=lambda A: ())
        try:
            R = c.start(S0, b"m%d" % i, c.coins[-1], [(A[0], c.kits[-1])])
        except Event:
            return 0      # the honest signers hold no such attempt
        if c.step(R, 1) and c.step(R, 0) and c.open(R, 0):
            return int(R["pick"][0][2] == hashlib.shake_256(R["mu"]).digest(48) and (c.lanes(c.points(R, 0)) == true(W, R, 0)).all())
    return 0


twin("K first", "coefficients of s1 from an attempt that is signed and then audited", lambda d: late(d, "list"))
twin("K first", "the same, from a tally before the list whose entries go to one party", lambda d: late(d, "tally"))
twin("audit set", "coefficients of s1 from an attempt that one member audits and the others sign", split)
twin("audit set", "sums of c s1, if the party that audits is no member", lambda d: split(d, member=False))
twin("term keys", "mean error of the cut, in cells, that two cheaters set with no name", rounding)
twin("showing", "with one answer dropped and the constant of the row sent, seeds of honest signers at a dead position", lambda d: shut(d + ("once", "constant")))
twin("showing", "the same, and then coefficients of s1 from (Z2) on an accept seed and a second response", lambda d: dead_key(d + ("once", "constant")))
check("with the showing dropped, this move fails on one answer, and on a constant that is not sent", shut(("showing", "constant")) == 0 == shut(("showing", "once")))
twin("body", "coefficients of s1 from an accept seed shown for a position with no body", unsent)
twin("ring", "candidates for 40 coefficients of s2 that one account each rules out, of 320 false ones", lifted)
twin("response open", "with the constant of the row sent, a sum of a refused response", lambda d: refused_sum(d + ("constant",)))
check("with the response among the open elements, this move fails on a constant that is not sent", refused_sum(("response open",)) == 0)
twin("z showing", "places of a refused response", refused)
twin("height", "rings in which the key of an honest pair opens, with no height in weights, masks and claims", heights)
twin("height in claims", "the same, with no height in the digest of a claim alone", heights)
twin("view", "the same, with no view in weights, masks and claims", views)
twin("r", "coefficients of s1 from 24 audited nonces", mask_of_u)
twin("fresh bytes", "noise beyond 4.8 deviations by a search over 3,000 salts", salts)
twin("root", "releases spoiled in 16 batches with no name", rootless)
twin("held", "coefficients of s1 from a second showing on a held list", shown_again)
twin("form of a reply", "a response on a challenge that the coordinator picked", long_coin)
twin("kinds", "wrong lists that an honest party answers, of 3", wrong_lists)
twin("form of w", "a response on a challenge that is known before the request", one_row)
twin("commit once", "coefficients of s1 from a spent attempt that takes its commitment again", lambda d: freed(d, retake))
twin("shown body", "coefficients of s1 from a Reclaim on the position -1, with no key", lambda d: freed(d, lambda W, c, R, j: W.p[j].reclaim(R["coin"], -1, None)))
check("with this rule dropped, a position past the sent bodies frees nothing that has answered", freed(("shown body",), lambda W, c, R, j: W.p[j].reclaim(R["coin"], 1, None)) == 0)
twin("negative count", "coefficients of s1 from the counts -1, 2 and 0 in Step", negative)
for rule, how, text in (("one root", "roots", "a second root"), ("one tally", "twice", "a second tally"), ("own batch", "other", "the tally of another batch")):
    twin(rule, "coefficients of s1 from an attempt that is audited and signed, by " + text, lambda d: split(d, how))
twin("sums once", "answers to a second request for sums", resummed)
twin("single keys", "the key of an honest pair opens on a request for a single key", lambda d: audited(d, lambda W, a, x: W.p[4].single(a, *x[2:4])))
twin("sent values", "the same, by an account on a wire and a value from the request", lambda d: audited(d, account_on))
twin("sent height", "with one answer dropped and the constant sent, the same seeds at a height with no body", lambda d: shut(d + ("once", "constant"), 99))
twin("sent height", "the same, and then coefficients of s1", lambda d: dead_key(d + ("once", "constant"), 99))
twin("form of messages", f"plays of malformed or missing messages that frame an honest party, stop the coordinator or leave the cheater in, of {len(FORMS) + 1}", lambda d: misfits([(4, 1)], d))
sys.exit(1 if bad else 0)
