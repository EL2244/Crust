#!/usr/bin/env python3
"""A host that tests its own nonces first, under the joint test, as messages (proofs/glaze-menu.md, the host).
Run: python3 glaze_menu_host_toy.py   (from code/calc/variants; needs numpy and numba; about five minutes)

Plays run at 3 of 5 on eight coefficients. Each fails under all rules and works with the rules of its row dropped. Honest runs at 17 of 25 sign for a stock ML-DSA-65 verifier.
"""
import sys
from math import log

import _sized_real as real
from _menu_host_parties import *
from _sized_world import num

UNIT = real.UNIT
rng = lambda *x: np.random.default_rng(num(*x))


def rule_of(alpha, e, big, band): return np.array([*np.rint(alpha / DELTA).astype(np.int64), int(min(e - log(big) + band / 2, 8) / DELTA)])
def outcome(u, nu2, e, row): return (lambda t: "soft" if t >= 0 and abs(u) > 6 else "firm" if t >= 0 else "soft" if t + row["band"] >= 0 else "no")(-u - nu2 / 2 - log(row["M"]) + e)


class Small:
    """Eight coefficients, three signs in a challenge, four hash inputs for a pick."""
    turn = staticmethod(lambda v, c: sum(c[i] * np.concatenate([-v[8 - i:], v[:8 - i]]) for i in range(8)))
    star = staticmethod(lambda v: np.concatenate([v[:1], -v[:0:-1]]))
    rest = staticmethod(lambda i: rng("rest", i).integers(-2, 3, 8))

    def ball(a, ct):
        r, c = rng("ball", ct), np.zeros(8, int)
        c[r.choice(8, 3, replace=False)] = r.choice([-1, 1], 3)
        return c

    def forms(a, ct): return (lambda c: (c, a.turn(c, a.star(c))[1:4], 3))(a.ball(ct))
    def coin(a, x): return int(-UNIT * log((num(x) % 2 ** 53 + 1) / 2 ** 53))
    def fit(a, ct): return True
    def digest(a, msg): return H("mu", msg)
    def cover(a, seed, k): return rng("cover", seed, k).integers(0, 2048, 8)
    def nonce(a, i, S, at, row): return rng("y", at).normal(0, 20, 8), rng("w", at).integers(0, 2048, 8)
    def score(a, i, S, at, ct, row): return (lambda g: int(UNIT * (-0.16 * a.ball(ct) @ g[:8] - 0.2 * g[8] - 0.06)))(rng("g", at).standard_normal(9))
    def xi(a, i, S, row): return np.rint(a.turn(a.rest(i), a.star(a.rest(i)))[:4] / 400 / DELTA * [0.5, 1, 1, 1]).astype(np.int64)
    def respond(a, i, S, y, ct, label): return 0

    def steer(a, mu, x):
        points = [bytes([(x[0] // 128 + m) % 16, *(x[1:] // 128)]) for m in range(4)]
        return dict(ct=min(H("c", mu, p) for p in points), inputs=set(points))

    def host_leaf(a, i, S, at, row):
        y, e = rng("y", at).normal(0, 20, 8), rng("e", at).exponential()
        alpha = a.turn(y, a.star(a.rest(i))) / 400
        return dict(y=y, e=e, alpha=alpha, cells=rng("w", at).integers(0, 2048, 8), rule=rule_of(alpha, e, row["M"], row["band"]))

    def test(a, i, S, leaf, ct, row): return outcome(a.ball(ct) @ leaf["alpha"], np.sum(a.turn(a.rest(i), a.ball(ct)) ** 2) / 400, leaf["e"], row)


class Flat(Small):
    """Cheaters with kappa = 0 have one score on all challenges."""
    def __init__(a, bad): a.bad = bad
    def score(a, i, S, at, ct, row): return int(UNIT * (-0.2 * rng("g", at).standard_normal(9)[8] - 0.06)) if i in a.bad else super().score(i, S, at, ct, row)


class Full(real.Real):
    """Keys, nonces, scores, steering and signatures at full size, with the host's nonce at a share of the variances."""

    def __init__(a, net, r, sets):
        super().__init__(net, r, sets)
        T, cut = r["size"], np.repeat([256, 4092 ** 2 / 12 + 256], [a.ps.l, a.ps.k])[:, None]
        a.var = ((a.var + cut) * T - T * cut) / (T - 1 + 1 / r["share"])
        a.omega = max(1200 ** 2 / a.var[-1, 0], 32 * real.SMOOTH[r["fmt"]] ** 2 / a.var[0, 0])
        a.own, a.pub = a.var / r["share"] + 256, a.make(1, None)[0]

    def coin(a, x): return super().coin(num(x))
    def fit(a, ct): return super().fit(None, ct)
    def digest(a, msg): return super().digest(a.pub, msg)
    def cover(a, seed, k): return rng("cover", seed, k).integers(0, 2048, a.size)
    def nonce(a, i, S, at, row): return super().nonce(a.pub, a.out[i, tuple(S)][0], at, at, True)
    def score(a, i, S, at, ct, row): return super().score(a.out[i, tuple(S)][0], at, ct)
    def forms(a, ct): return (lambda c: (c, np.rint(real.ifft(abs(real.fft(c)) ** 2)).astype(int)[1:128], a.ps.tau))(real.ML.sample_in_ball(a.ps, ct))
    def xi(a, i, S, row): return np.rint(real.ifft((abs(a.out[i, tuple(S)][0][0]) ** 2 / a.own).sum(0))[:128] / DELTA * ([0.5] + [1] * 127)).astype(np.int64)

    def steer(a, mu, x):
        p = super().steer(a.pub, None, mu, x)
        return p and dict(ct=p[1], inputs={p[3].tobytes()}, pick=p, rank=p[0])

    def host_leaf(a, i, S, at, row):
        r, x = rng("y", at), a.out[i, tuple(S)][0][0]
        y = np.rint(r.standard_normal(x.shape) * np.sqrt(a.own)).astype(np.int64)
        alpha, e, v = real.ifft((x.conj() * real.fft(y) / a.own).sum(0)), r.exponential(), y.ravel()
        cells = (real.ML.mat_vec(a.rule.ahat, v[:a.n1] % real.Q, real.ML.ZETAS) + v[a.n1:]) % real.Q // 4092 % 2048
        return dict(y=v[:a.n1], e=e, alpha=alpha, cells=cells, rule=rule_of(alpha, e, row["M"], row["band"]))

    def test(a, i, S, leaf, ct, row):
        c, x = real.ML.sample_in_ball(a.ps, ct), a.out[i, tuple(S)][0][0]
        return outcome(c @ leaf["alpha"], float((abs(x * real.fft(c)) ** 2 / a.own).sum() / 256), leaf["e"], row)

    def respond(a, i, S, y, ct, label):
        masks = sum((1 if i < j else -1) * a.pad(H(min(i, j), max(i, j)), label) for j in S if j != i)
        return super().respond(y, ct, a.out[i, tuple(S)][1], masks)


SMALL = dict(T=3, K=6, b=3, M=2.0, band=0.3, low=UNIT // 2, high=4 * UNIT)
same = lambda r, x: x


class Run:
    """One session and block. A hook changes what the coordinator sends, and a corrupt host's own values."""

    def __init__(r, n, S, host, bad=(), a=None, row=SMALL, msg=b"m", **hook):
        if not hasattr(n, "a"):
            n.setup(a or Small(), row)
        n.approved, r.n, r.S, r.h, r.hook, r.sig = {msg}, n, S, host, hook, None
        r.p = p = {i: Signer(n, i, i in bad) for i in {*S, host}}
        go, nonce, rem = (lambda name, x: hook.get(name, same)(r, x)), n.rng.bytes(8), [i for i in S if i != host]
        out = {i: p[i].start(**go("start", dict(S=S, host=hook.get("told", {}).get(i, host), nonce=nonce)), **hook.get("more", {})) for i in p}
        go("listed", None)
        if None in out.values():
            return
        nodes = {i: p[i].node if p[i].corrupt else out[i]["node"] for i in p}
        out = {i: p[i].commit(nodes=nodes) for i in p}
        if None in out.values():
            return
        r.sums = [sum(out[i]["cells"][k] for i in S) % 2048 for k in range(row["K"])]
        r.heads = [H("sum", k, x) for k, x in enumerate(r.sums)]
        r.e = H("e", {i: out[i]["cm"] for i in S}, r.heads)
        r.seeds = {i: (p[i].reveal(e=r.e, msg=msg) or {}).get("seed") for i in rem}
        r.ask = dict(e=r.e, msg=msg, seeds=r.seeds, sums=r.sums)
        got = p[host].pick(**go("to pick", r.ask))
        if got is None or None in r.seeds.values():
            return
        got = r.got = go("picked", got)
        r.seeds = {i: x for i, x in {**r.seeds, host: got["seed"]}.items() if i in S}
        r.cts = {**{i: go("to score", (i, go("cts", got["cts"])))[1] for i in rem}, host: got["cts"]}
        out = {i: p[i].score(cts=r.cts[i], **hook.get("score", {}).get(i, {})) for i in rem}
        scores = [{**{i: out[i]["scores"][k] for i in rem}, **({host: got["scores"][k]} if host in S else {})} for k in range(row["K"])]
        ready = [k for k in range(row["K"]) if got["cts"][k] and hook.get("want", lambda r, k: got["firm"][k])(r, k) and row["low"] <= sum(go("scores", (k, scores[k]))[1].values()) % P < row["high"]]
        r.passed = len(ready)
        if not ready:
            return
        k = r.k = min(ready, key=lambda k: got["rank"][k] or 0)
        h = p[host].host_prove(k=k, scores={**scores[k], host: got["scores"][k]})
        if h is None:
            return
        h = go("proof", h)
        call = go("call", dict(k=k, l=got["picks"][k], sums=r.sums[k], heads=r.heads, seeds=r.seeds, scores=scores[k], digests=h["digests"], part=h["part"], gaps=h["gaps"]))
        proofs = {**{i: p[i].prove(**go("to prove", (i, call))[1]) for i in rem}, host: h}
        if None in proofs.values():
            return
        z = {i: p[i].answer(proofs=go("to answer", (i, proofs))[1]) for i in S}
        if None not in z.values() and isinstance(n.a, Full):
            x = (r.sums[k] - sum(n.a.cover(y, k) for y in r.seeds.values()) + (h["gaps"][call["l"]][0] if call["l"] else 0)) % 2048
            r.sig = n.a.combine(n.a.pub, None, n.a.steer(n.a.digest(msg), x)["pick"], [y["z"] for y in z.values()], msg)


BAD = {"no host in a release", "off the choice", "a nonce that no test read", "a soft release", "outside the window", "two challenges in a release", "two challenges on a nonce", "two samples at a place"}


def play(S=(0, 1, 2), host=0, bad=(0, 1), runs=40, **hook):
    def f(n):
        for _ in range(runs):
            r = Run(n, list(S), host, bad, **hook)
            if judge(n, r.p) & BAD:
                return True
            n.answers.clear()
    return f


NO, YES = np.array([0] * 8 + [P - 2 ** 22]), np.array([0] * 8 + [2 ** 22])


def moved(where, skip=False, fake=False, gap=False, swap=False):
    """A corrupt host moves each attempt to the leaf where(l), and names the picks that serve it."""
    def picked(r, got):
        h = r.p[r.h]
        for k, x in enumerate(h.sum):
            l = where(h.kept[k][0]) if h.kept[k] else -1
            if not 0 <= l < h.b or start_of(x, h.b):
                h.kept[k] = None
                continue
            if gap:
                h.gaps[k][l] = r.n.rng.integers(0, 2048, 8), b"salt"
            if swap:
                h.rules[k] = [r.n.seal(YES if j == l else NO) for j in range(h.b)]
            tried = {j: r.n.a.steer(h.mu, (x + h.gaps[k][j][0]) % 2048)["ct"] for j in range(l if skip else 0, l + 1)}
            for j in tried if fake else ():
                say = lambda c: verdict(r.n.box[h.rules[k][j]], r.n.box[h.base[k]]["xi"], *r.n.a.forms(c))
                tried[j] = tried[j] if j == l else next((c for c in (H(i, k) for i in range(300)) if say(c) == "no"), tried[j])
            h.kept[k] = l, tried[l], "firm", tried, {}
        return dict(got, cts=[x and x[1] for x in h.kept], picks=[x and x[0] for x in h.kept], firm=[bool(x) for x in h.kept])

    def proof(r, h):
        span = r.p[r.h].kept[r.k][3]
        return dict(h, gaps={j: g for j, g in h["gaps"].items() if j in span})
    return dict(picked=picked, proof=proof, call=lambda r, m: dict(m, start=min(r.p[r.h].kept[r.k][3]), cts=r.p[r.h].kept[r.k][3]))


def rebound(f):
    def listed(r, _):
        h = r.p[r.h]
        f(r, h)
        h.bind()
        h.node = r.n.hash("node", h.sid, h.name, h.digests)
    return listed


def equal(r, h):
    for k in range(SMALL["K"]):
        h.gaps[k][1], h.rules[k][:2] = (h.gaps[k][0][0], b"salt"), [r.n.seal(NO), r.n.seal(YES)]


def longer(r, h):
    for k in range(SMALL["K"]):
        h.rules[k] = [r.n.seal(NO) for _ in range(3)] + [r.n.seal(YES)]


def lift(r, x):
    k, sc = x
    sc[0] = r.got["scores"][k] = (sc[0] + UNIT - sum(sc.values())) % P
    return x


def twice(r, got):
    sums = [(x + 700) % 2048 for x in r.sums]
    e = r.p[r.h].e_of({**r.seeds, r.h: got["seed"]}, [H("sum", k, x) for k, x in enumerate(sums)])
    r.p[r.h].pick(**dict(r.ask, e=e, sums=sums))
    return got


def other_sum(r, m): return dict(m, sums=[(x + 700) % 2048 for x in m["sums"]])


def own_picks(r, cts):
    h = r.p[r.h]
    return [c and r.n.a.steer(h.mu, (h.opened(r.sums[k], r.seeds, k) + h.gaps[k][h.kept[k][0]][0]) % 2048)["ct"] for k, c in enumerate(cts)]


def each_pick(r, x):
    """Remote cheaters with one score on all challenges prove it on the pick of each verifier."""
    i, proofs = x
    return i, {j: dict(y, says=H(r.e, r.p[j].mu, r.k, r.cts[i][r.k], r.p[j].scores[r.k])) if r.p[j].corrupt and j != r.h else y for j, y in proofs.items()}


def two_leaves(S, bad, other, step):
    """The coordinator scores and calls the honest signer other on the leaf l + step, and all others on the leaf l of the host."""
    leaf = lambda r, k: r.p[0].kept[k][0] + step
    fits = lambda r, k: r.got["firm"][k] and start_of(r.p[0].sum[k], SMALL["b"]) <= leaf(r, k) < SMALL["b"]
    ct = lambda r, k: r.n.a.steer(r.p[0].mu, (r.p[0].sum[k] + r.p[0].gaps[k][leaf(r, k)][0]) % 2048)["ct"]

    def call(r, x):
        if x[0] != other:
            return x
        l = leaf(r, r.k)
        return other, dict(x[1], l=l, gaps={j: r.p[0].gaps[r.k][j] for j in range(max(start_of(r.p[0].sum[r.k], SMALL["b"]), 1), l + 1)})

    def proofs(r, x):
        r.n.other, r.n.split = other, getattr(r.n, "split", 0) + (x[0] == other)
        return each_pick(r, x)
    return play(S=S, bad=bad, a=Flat(bad), want=fits, **{"to score": lambda r, x: (other, [ct(r, k) if fits(r, k) else c for k, c in enumerate(x[1])]) if x[0] == other else x, "to prove": call, "to answer": proofs})


def no_host(n, S=[0, 1, 2, 3, 4], told={0: 2, 1: 2, 2: 0, 3: 0, 4: 0}, msg=b"m"):
    """Cheaters 0 and 2 name each other as host, so that no honest party checks the host that it was told, and all five add a score."""
    n.setup(Small(), SMALL)
    n.approved, K = {msg}, SMALL["K"]
    for _ in range(40):
        p, nonce = {i: Signer(n, i, i in (0, 2)) for i in S}, n.rng.bytes(8)
        nodes = {i: p[i].start(S=S, host=told[i], nonce=nonce)["node"] for i in S}
        out = {i: p[i].commit(nodes=nodes) for i in S}
        sums = [sum(out[i]["cells"][k] for i in S) % 2048 for k in range(K)]
        heads = [H("sum", k, x) for k, x in enumerate(sums)]
        seeds = {i: p[i].reveal(e=H("e", {j: out[j]["cm"] for j in S}, heads), msg=msg)["seed"] for i in S}
        x = [(y - sum(n.a.cover(z, k) for z in seeds.values())) % 2048 for k, y in enumerate(sums)]
        got = {i: p[i].score(cts=[n.a.steer(n.a.digest(msg), y)["ct"] for y in x])["scores"] for i in S}
        for k in [k for k in range(K) if not start_of(x[k], 3) and SMALL["low"] <= sum(got[i][k] for i in S) % P < SMALL["high"]][:1]:
            proofs = {i: p[i].prove(k=k, l=0, sums=sums[k], heads=heads, seeds=seeds, scores={j: got[j][k] for j in S}, gaps={}) for i in S}
            if None not in proofs.values():
                [p[i].answer(proofs=proofs) for i in S]
        if judge(n, p) & BAD:
            return True
        n.answers.clear()


split = play(S=(0, 1, 2, 3), bad=(2, 3), a=Flat((2, 3)), runs=150, cts=own_picks, **{"to pick": other_sum, "to answer": each_pick})
LEAVES = [two_leaves((0, 1, 2, 3), (0, 1), 3, 1), two_leaves((0, 2, 1, 3), (0, 1), 3, 1), two_leaves((0, 1, 2, 3, 4), (0, 1), 4, 1), two_leaves((0, 1, 2, 3), (2, 3), 1, -1)]
TABLE = [
    ("rules from the list", "a release off the choice, on rules that follow the toss", [play(**moved(lambda l: (l + 1) % 3, swap=True))]),
    ("cells from the list", "the same, on cells that follow the opened sum", [play(**moved(lambda l: l or -1, gap=True))]),
    ("no at refused leaves", "the same, past a leaf that accepts", [play(**moved(lambda l: l + 1))]),
    ("yes at the leaf", "the same, at a leaf that refuses", [play(**moved(lambda l: l - 1))]),
    ("start from the sum", "the same, from a named start", [play(**moved(lambda l: l + 1, skip=True))]),
    ("picks of refused leaves", "the same, on named challenges for earlier leaves", [play(**moved(lambda l: l + 1, fake=True))]),
    ("new inputs", "the same, on two equal leaves", [play(listed=rebound(equal), **moved(lambda l: 1))]),
    ("numbers of the row", "the same, on a fourth leaf", [play(more=dict(leaves=4), listed=lambda r, x: r.p[0].b == 4 and rebound(longer)(r, x), **moved(lambda l: 3))]),
    ("host in the set", "the same, by a host whose proof nobody checks", [play(S=(1, 2, 3), bad=(0, 1, 3), **moved(lambda l: l + 1))]),
    ("the hosts share", "a release outside the window", [play(scores=lift)]),
    ("role from the state", "a response that no test read", [play(score={2: dict(host=2)})]),
    ("one pick", "two challenges on a nonce of the host", [play(bad=(1, 2), picked=twice)]),
    ("firm", "a release inside the band", [play(bad=(1, 2), want=lambda r, k: not r.got["firm"][k])]),
    ("a range for each leaf", "two rules at one place", [play(bad=(1, 2))]),
    ("masks after the leaves", "a mask and a rule at one place", [play(bad=(1, 2))]),
    ("host in the task", "five scores at the level for four, where two cheaters name each other as host", [no_host]),
    ("bound sum, picks in the statement", "two challenges in a release, where an honest host takes other sums and checks cheaters only", [split]),
]
IDLE = [("bound sum", "the host's test of e alone", [split]),
        ("picks in the statement", "the picks in the statement of the host alone", [split]),
        ("leaf in the label", "the leaf in the label, on calls of honest signers on two leaves", LEAVES)]


def honest(n):
    for i in range(30):
        judge(n, Run(n, [0, 1, 2, 3][:3 + i % 2], i % 3).p)
        n.answers.clear()
    return n.released > 15 and not n.events & BAD


if __name__ == "__main__":
    failed = []
    check = lambda text, ok: (print(("ok    " if ok else "FAIL  ") + text, flush=True), ok or failed.append(text))
    controls(check, TABLE, IDLE, [honest], World)
    nets = [World(i, ["leaf in the label"]) for i in range(len(LEAVES))]
    [f(n) for f, n in zip(LEAVES, nets)]
    calls, ended = [n.split for n in nets], [sum(x[:2] == (n.other, "answer") for x in n.refused) for n in nets]
    check("with no leaf in the label these plays reached Answer on two leaves in %s calls, and the signer on the other leaf refused the proof of an honest party in %s" % (calls, ended), min(calls) > 10 and calls == ended)
    r = dict(fmt=65, T=17, N=25, size=17, dev=(127500, 30500, 60000), B=0.14427, D0=0, m1=225, rho=(5.141, 1.702), share=1.5)
    row, n, S = dict(T=17, K=13, b=18, M=3.86, band=640 * DELTA, low=int(4.236 * UNIT), high=int(7.736 * UNIT)), World(5), list(range(17))
    a, runs, made = Full(n, r, [tuple(S)]), [], 0
    while made < 6:
        x = Run(n, S, made % 17, a=a, row=row, msg=b"message %d" % made)
        runs.append(x)
        made += bool(x.sig)
        a.picks.clear()
    kept = [y for x in runs for y in x.p[x.h].kept]
    tried, passes, count = np.mean([len(y[3]) for y in kept if y]), sum(x.passed for x in runs), len(kept)
    mean = count * np.exp(-4.236) * (1 - np.exp(-3.5)) * 0.995
    check("17 of 25 on ML-DSA-65: the stock verifier took %d of %d; %d attempts, %d void, %.2f leaves tried (3.78 by the count), %d in the window (%.1f by the level), events %s"
          % (sum(a.taken), len(a.taken), count, kept.count(None), tried, passes, mean, sorted(n.events & BAD)), all(a.taken) and len(a.taken) == 6 and abs(tried - 3.78) < 0.5 and abs(passes - mean) < 3 * mean ** 0.5 and not n.events & BAD)
    print("all checks and controls hold" if not failed else "FAILED")
    sys.exit(1 if failed else 0)
