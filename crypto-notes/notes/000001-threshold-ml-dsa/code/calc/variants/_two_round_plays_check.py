"""Plays on the folding, the verdict and steps 7 to 9 of proofs/pingo-two-rounds.md."""
from fractions import Fraction

from _two_round_plays_keys import *

AIM = dict(names=aim((1, 3, 4)))
LONG = lambda u, a, o: 4 * u if a == o["live"][0] else u


def false_latent(n, g="four", size=2, edit=None, stop=None, **lie):
    """Cheater 3 enters a latent four times too long for its first attempt. Gives the pool."""
    n.start(g, (3, 4))
    n.K[3].lie.update(dict(u=LONG), **lie)
    return Pool(n, (size,), edit={**AIM, **(edit or {})}, stop=stop)


def passed(r): return r.ready and all(r.state(i).get("ready") for i in (1, 2, 5)) and bool(r.state(1)["live"])
def error(lay): return (lambda X, Z: int(gate(X) - Z) % P)(*lay()[1])
def plain_lie(n, g="four"): return passed(false_latent(n, g, 1 + (g == "four")))
def long_root(n, g="four"): return passed(false_latent(n, g, 1 + (g == "four"), gap=lambda v, a, o: [0, 0, v[3]] if v[3] < 0 else v))
def no_folding(n): return passed(false_latent(n, proof=lambda m, o: dict(m, fold=None)))
def gate_value(n): return passed(false_latent(n, mend=lambda _, m, x, lay, mask: m.update(y=(m["y"] + error(lay)) % P)))
def own_term(n): return passed(false_latent(n, edit=dict(ready=lambda m, i, r: dict(reply=-r.log["verdict"][i].get(i, 0) % P))))


def reduce(B):
    """The reduction of Lenstra, Lenstra and Lovasz, on a few integer rows."""
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))

    def ortho():
        G, mu = [], []
        for b in B:
            m = [Fraction(dot(b, g)) / dot(g, g) for g in G]
            G.append([x - sum(c * g[t] for c, g in zip(m, G)) for t, x in enumerate(b)]), mu.append(m)
        return G, mu
    k = 1
    while k < len(B):
        G, mu = ortho()
        for j in range(k - 1, -1, -1):
            c = round(mu[k][j])
            B[k], mu[k] = [x - c * y for x, y in zip(B[k], B[j])], [x - c * y for x, y in zip(mu[k], mu[j] + [1] + [0] * k)]
        if dot(G[k], G[k]) >= (Fraction(3, 4) - mu[k][k - 1]**2) * dot(G[k - 1], G[k - 1]):
            k += 1
        else:
            B[k], B[k - 1], k = B[k - 1], B[k], max(k - 1, 1)
    return B


def known_weights(n):
    """Short changes of four entries that enter Z alone cancel the weighted error, if the weights stay."""
    def mend(_, m, x, lay, mask):
        spots, e, slope = [(a, n.R.at["late"][y].start) for a in list(x["late"])[:2] for y in ("z1", "z")], error(lay), []
        for a, t in spots:
            x["late"][a][t] += 1
            slope.append((e - error(lay)) % P)
            x["late"][a][t] -= 1
        K, w = 2**100, len(spots)
        rows = [[int(s == t) for t in range(w)] + [0, K * slope[s]] for s in range(w)] + [[0] * w + [2**66, -K * e], [0] * (w + 1) + [K * P]]
        best = next((b for b in reduce(rows) if abs(b[w]) == 2**66 and b[-1] == 0), [0] * w + [1])
        for (a, t), d in zip(spots, best):
            x["late"][a][t] += d * (1 if best[w] > 0 else -1)
        m["tries"].update({a: mask("late", a) for a in x["late"]})
    return passed(false_latent(n, size=3, mend=mend))


def borrowed(n):
    """One attempt leaves its tolerance, on the room of the others."""
    gaps = {}

    def mend(_, m, x, lay, mask):
        for t, a in enumerate(gaps):
            x["late"][a][-3:] = rest_of(max(sum(gaps.values()), 0)) if t == 1 else [0, 0, 0]
            m["tries"][a] = mask("late", a)
    step = lambda u, a, o: u + (a == o["live"][0]) * np.eye(len(u), dtype=np.int64)[0] * (n.R.theta * 13 // 10 >> 52)
    r = false_latent(n, size=4, u=step, gap=lambda v, a, o: gaps.update({a: v[3]}) or v, mend=mend)
    return passed(r) and min(gaps.values()) < 0


def long_half(n):
    n.start("four", (3, 4))
    n.K[3].lie["half"] = lambda t, a: t + P * np.eye(len(t), dtype=object)[0]
    return shifted(n, Pool(n, (3,), edit=AIM), lambda a: -2 * P * n.R.w)


def residues(n):
    r = Pool(n.start("four"), (3,))
    return any(x["v"] != truth(n, r, x["a"], x["c"]) for _, x in places(r))


def own_delta(n, r, i):
    """The check value of a cheater's proof, from its store and its entries."""
    c, o = n.K[i], r.state(i)
    fm = sum(c.field(o, 6 * c.levels(o, i) + 7, "late", o["tr"], i, "field", known=i).values()) % P
    true = lambda kind, a: c.entry(o, kind, i, a) - sum(c.mask(o, kind, i, a).values())
    h0, claim = c.laid(o, i, o["late"][i], true, lambda a: obj(sum(c.both(o, a, i).values())), fm)
    X, Z, _, _ = fold(*claim, h0, fm, o["late"][i]["fold"])
    return (gate(obj(X).reshape(6, 1)) - Z) % P


def one_pad(n):
    """With one pad toward all targets, differences of messages give the hidden pieces of all blinds."""
    def reply(m, v, r):
        if v in n.C:
            return m
        o, sent = r.state(3), r.log["verdict"]
        D = through({0: draw(P, 1, "view", o["pd"], 3)[0] * own_delta(n, r, 3) % P, 3: o["delta"], 4: r.state(4)["delta"]})
        part = lambda t: n.theirs(r.o, lambda k, U: draw(P, 1, "blind", k, U, o["pd"], t)[0])
        at = lambda t, j: sum(weight(U, 0, j, P) * x for U, x in part(t).items() if j not in U)
        term = lambda j: weight(others(r.S, (j,)), j, 0, P) * value(P, D, j) % P
        j = next(x for x in (1, 2, 5) if x != v)
        x3 = sum(sent[l][3] for l in r.S) * pow(D[0], -1, P) - sum(part(3).values())
        xv = x3 + ((sent[j][v] - sent[j][3]) * pow(term(j), -1, P) - at(v, j) + at(3, j)) * pow(weight((3, 4), 0, j, P), -1, P)
        return dict(reply=int(-sent[v][3] - term(v) * (at(v, v) - at(3, v) + weight((3, 4), 0, v, P) * (xv - x3))) % P)
    return passed(false_latent(n, edit=dict(ready=reply)))


def late_latent(n):
    """After the coin the cheater proves another radius, and the signers check and keep it."""
    r = Pool(n.start("four", (3, 4)), (3,), edit=AIM)
    ks = r.block(0)
    q, old = Ask(r, 0, tuple(ks[:1])), dict(r.state(3)["u"])
    n.K[3].lie["radius"] = lambda x, a, o: x / 2
    r.late = {**r.late, 3: n.K[3].late(h=r.h[3], line=r.line)["proof"]}
    sums = r.ask("verdict", r.S, lambda i: dict(late=r.late))
    out = sums and r.ask("ready", r.S, lambda i: dict(reply=sum(m[i] for j, m in sums.items() if j != i) % P))
    if not out or not q.two() or not q.chain:
        return False
    a = q.at(0)
    r.tables.update({(a, g): m["tables"][a] for g, m in out.items() if a in m["tables"]})
    x = q.read(0, {})
    return x["v"] == truth(n, r, a, x["c"]) and bool((old[a] != r.state(3)["u"][a]).any())


def same_labels(n):
    r = Pool(n.start("four"), (6,))
    seen, G = [x for _, x in places(r)], n.R.G
    g = r.o["Sp"][0][0]
    return any((x["v"] - y["v"]) % G and ((x["lab"][g][-1] - y["lab"][g][-1]) * pow(x["v"] - y["v"], -1, G) % G == n.K[g].delta_lanes(r.state(g))[-1]).all() for x, y in combinations(seen, 2))


def same_seeds(n):
    """An accept seed of one attempt serves all, and opens a refused response."""
    n.start("four")
    for _ in range(3):
        r = Pool(n, (8,))
        seen = list(places(r, count=3))
        yes, no = [x for _, x in seen if not any(x["miss"].values())], [(q, x) for q, x in seen if all(x["miss"].values())]
        if yes and no:
            (q, x) = no[0]
            return bool((q.response(x, yes[0]["seeds"]) == whole_z(n, r, x["a"], x["c"])).all())
    return False


def read_bits(n, how):
    """All bits of an attempt, before any message."""
    r = Pool(n.start("four", (3, 4)), (2,), edit=AIM)
    a, G, o, sent = r.o["live"][0], n.R.G, r.state(3), r.log["ready"]
    miss = lambda x: Hs("check", o["pid"], a, 1, int(x) % P, size=32) == r.tables[a, 1][1]
    keys = {j: n.R.garble((o["pid"], a, j), n.K[j].delta_lanes(r.state(j)), r.state(j)["zero"][a])[1] for j in (3, 4)}
    if how == "covers":
        got = [int(not miss(r.rows[a][d, 0] - sum(r.eye.over(o, a, j, d, 1, keys[j][d]) for j in (3, 4)))) for d in range(G)]
    elif how == "target":
        own = lambda d, g: sum(r.eye.over(o, a, j, d, g, keys[j][d]) for j in (3, 4))
        got = [int(not miss(r.rows[a][d, 0] - own(d, 1) - r.rows[a][d, 1] + own(d, 3) + o["s0"][a])) for d in range(G)]
    else:
        second = sum(weight(U, 0, 2, P) * x[0] for U, x in o["second"][3].items() if 2 not in U) * weight((1, 3, 4, 5), 2, 0, P) % P
        pads = sum(draw(P, 3 * G, "row", n.seed(o, (2, j)), o["pd"], a) for j in (3, 4)) * n.K[3].holds("pads on rows")
        bare = (sent[2]["rows"][a] - pads).reshape(G, 3)[:, 1] * pow(second, -1, P) % P
        got = [through({2: bare[d], 3: o["b"][a][d], 4: r.state(4)["b"][a][d]})[0] for d in range(G)]
    return got == bits_of(n, r, a) and sum(got) < G


def gap_of(n, Y, Z, y, z):
    d = (Y - Z) % P2 * (P1 * pow(P1, -1, P2)) % PP
    return bool(((d + PP // 2) % PP - PP // 2 == (y - z)[:n.R.n1]).all() and (y != z).any())


def two_nonces(n, how):
    r = Pool(n.start("four"), (3,))
    com = r.commit(0)
    i, (a, b) = r.o["A"][0][0], r.o["live"][:2]
    old = dict(r.state(i)["blocks"][0]["y"])
    if how == "sums":  # the pads cancel over the active set
        Y, y = (lambda k: sum(m["Y"][k] for m in com.values())), lambda k: sum(r.state(j)["blocks"][0]["y"][k] for j in com)
        return gap_of(n, Y(a), Y(b), y(a), y(b))
    again = n.K[i].commit(h=r.h[i], b=0)
    return again and gap_of(n, com[i]["Y"][a], again["Y"][a], old[a], r.state(i)["blocks"][0]["y"][a])


def bare_nonce(n):
    r = Pool(n.start("four", (3, 4)), (2,), edit=dict(names=aim((1, 4, 5))))
    com, a, pd = r.commit(0), r.o["live"][0], r.o["pd"]
    m = draw(PP, n.R.n1, "nonce", n.seed(r.o, (2, 3, 5)), (1, 4), pd, *a) - draw(PP, n.R.n1, "noncepad", n.seed(r.o, (4, 5)), pd, *a) * n.K[4].holds("pad on the nonce mask")
    y = n.R.crt([-m % P1, (com[5]["Y"][a] - m) % P2], (P1, P2))
    return bool(((y + PP // 2) % PP - PP // 2 == r.state(5)["blocks"][0]["y"][a][:n.R.n1]).all())


def one_noncepad(n):
    """The cheaters know the piece that is assigned to signer 5, so only the pad hides its nonces."""
    r = Pool(n.start("four", (3, 4)), (3,), edit=dict(names=aim((1, 4, 5))))
    com, (a, b), pd = r.commit(0), r.o["live"][:2], r.o["pd"]
    theirs = lambda k: draw(PP, n.R.n1, "noncepad", n.seed(r.o, (4, 5)), pd, k[0], k[1] * n.K[4].holds("attempt in noncepad"))
    m = lambda k: draw(PP, n.R.n1, "nonce", n.seed(r.o, (2, 3, 5)), (1, 4), pd, *k) - theirs(k)
    d, y = m(a) - m(b), r.state(5)["blocks"][0]["y"]
    x = n.R.crt([-d % P1, (com[5]["Y"][a] - com[5]["Y"][b] - d) % P2], (P1, P2))
    return bool(((x + PP // 2) % PP - PP // 2 == (y[a] - y[b])[:n.R.n1]).all())


def chosen_sum(n, how):
    """The opened sum is one that the coordinator has picked."""
    r = Pool(n.start("four"), (2,))
    r.commit(0)
    t, A = r.blocks[0], r.o["A"][0]
    if how == "twice":
        r.opens(0)
        sds = t["sds"]
    else:
        sds = {i: n.rng.bytes(48) for i in A}
        t["cms"] = {i: r.eye.seal(r.o, 0, i, x)[0] for i, x in sds.items()}
    t["sum"] = (7 + sum(r.eye.seal(r.o, 0, i, x)[1] for i, x in sds.items())) % 1024
    if not r.opens(0):
        return False
    t["sds"] = sds
    ks = r.sums_of(0)
    return bool(Ask(r, 0, tuple(ks[:1])).line) and all((r.state(i)["blocks"][0]["w"][0, ks[0]] == n.R.opened(7)).all() for i in A)


def cleared_flag(n, skip):
    n.start("four").rng.bytes(skip)
    while True:
        r = Pool(n, (8,))
        r.commit(0)
        t = r.blocks[0]
        hit = [a[1] for e, a in enumerate(r.o["live"]) if any(x[e] for x in t["flags"].values())]
        if hit:
            t["flags"] = {i: [0] * len(x) for i, x in t["flags"].items()}
            return bool(r.opens(0)) and bool(Ask(r, 0, tuple(hit[:1])).line)


def split_content(n, what):
    """Two honest active signers bind different values and hold different opened sums. On another cm all take the coin. On another sum, which differs in an attempt that is not listed, a place opens to the true value too."""
    r = Pool(n.start("four", (3, 4)), (3,), edit=dict(names=aim((1, 4, 5))))
    r.commit(0)
    t, sd = r.blocks[0], n.rng.bytes(48)
    other = dict(sum=(t["sum"] + 100 * (np.arange(len(t["sum"])) >= len(t["sum"]) - n.R.n2)) % 1024, cms={**t["cms"], 4: r.eye.seal(r.o, 0, 4, sd)[0]})
    r.edit["opens"] = lambda m, i, r: {**m, what: other[what]} if i == 5 else m
    ks = r.opens(0)
    q = Ask(r, 0, tuple(ks[:1]), more=lambda i: dict(ct=r.eye.content(r.o, 0, *({**t, what: other[what]}[x] for x in ("cms", "flags", "sum"))), sds={**t["sds"], 4: sd} if what == "cms" else t["sds"]) if i == 5 else {})
    opened = bool(q.two()) and not same(*(r.state(i)["blocks"][0]["w"] for i in (1, 5)))
    return opened and (what == "cms" or bool(q.chain) and q.read(0, {})["v"] == truth(n, r, q.at(0), q.read(0, {})["c"]))
