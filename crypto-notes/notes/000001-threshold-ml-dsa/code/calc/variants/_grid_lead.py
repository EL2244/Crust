"""A group, a coordinator that sees messages only, and the statistics of the plays for glaze_grid_inputs.py."""
from _grid_parties import *


class Group:
    """A key at 3 of 4. The parties of C are corrupt. luck names the range of the leaf sum of party 0 that a play waits for.
    The application names the class of the row named, or else that of the first row of its list."""

    def __init__(g, net, rows=(1,), sets=(13,), real=False, luck=None, bend=1, builds={}, reads={}, most=10**5, C=(2, 3), named=None):
        g.net, g.rows, g.C, g.d = net, list(rows), () if real else C, Dealer(net, "dealer")
        net.honest, g.host = {0, 1, 2, 3} - set(g.C), None
        try:
            for _ in range(40):
                g.d.deal(klass(ROWS[named or rows[0]]), g.rows, list(sets), bend, most)
                if not luck or luck[0] < g.sum() < luck[1]:
                    break
        except Refused as e:
            net.refused.append(("dealer", "deal", e.args[0]))
            return
        g.g, g.disk, g.builds, g.reads = H("g", g.d.public["pk"]), [{} for _ in range(4)], builds, reads
        g.host, net.pk = [g.born(i) for i in range(4)], g.d.public["pk"]
        [g.hand(g.d, i) for i in range(4)]

    def hand(g, d, i): return g.host[i].take(public=d.public, keys=d.keys[i], entries=[e for e in d.entries if e["party"] == i])

    def born(g, i): return Signer(g.net, i, g.disk[i], i in g.C, g.builds.get(i, ROWS), g.reads.get(i, "wrap"))
    def rest(g): return g.d.entries[0]["share"][drawn(ROWS[g.rows[0]])] / D
    def sum(g): return leaf_sum(g.rest(), g.d.entries[0]["kappa"], ROWS[g.rows[0]])
    def broke(g, *claims, but=()): return bool(g.net.bad & set(claims) if g.net.drop else g.net.bad - set(but))

    def restart(g, i):
        g.host[i].end()
        g.host[i] = g.born(i)
        return g.host[i].load()


class Lead:
    def __init__(L, g, S=(0, 2, 3), B=6, row=None, asked=None, file=b"file", **more):
        L.g, L.n, L.S, L.B, L.row, L.file, L.more, L.blocks, L.asked = g, g.net, list(S), B, row or g.rows[0], file, more, {}, asked or B
        L.r, L.T, L.who = ROWS[L.row], len(S), g.host and [g.host[j] for j in S]
        L.counts = more["counts"] if "counts" in more and "numbers from the code" in L.n.drop else L.r["counts"]
        L.mod = np.array(L.counts)[:, None]

    def each(L, step, at=None, **m):
        out = {x: getattr(L.who[x], step)(**{k: v(x) if callable(v) else v for k, v in m.items()}) for x in (range(L.T) if at is None else at)}
        return out if all(v is not None for v in out.values()) else None

    def start(L):
        sn = L.who and L.each("install", row=L.row, file=L.file)
        if sn:
            L.sn, L.pub = sn[L.T - 1], L.n.pub(L.r, L.g.d.public)
            [p.asked.add((tuple(L.S), L.asked, L.sn)) for p in L.who]
            L.task = task(L.g.g, L.S, L.B, L.r, L.sn)
        L.runs = sn and L.each("start", S=L.S, B=L.asked, sn=L.sn, sent=L.task, **L.more)
        return L.runs

    def list(L):
        L.sid = H("sid", L.task, [*L.runs.values()])
        L.head, L.entries = L.sid[:8], L.each("list", run=L.runs.get, nonces=[*L.runs.values()])
        return L.entries

    def toss(L):
        L.secrets = L.each("toss", run=L.runs.get, entries=[*L.entries.values()])
        return L.secrets

    def link(L, shift=0):
        L.l = L.each("link", run=L.runs.get, secrets=[*L.secrets.values()])
        L.seed = H("toss seed", L.g.g, L.sn, H("view", L.sid, [*L.entries.values()]), [*L.secrets.values()])
        L.links = L.l and [(sum(v) + shift * (num(L.seed) % P)) % P for v in zip(*L.l.values())]
        tags = L.l and L.each("check", run=L.runs.get, links=L.links)
        return tags and L.each("ready", run=L.runs.get, tags=lambda x: {L.S[y]: v.get(L.S[x]) for y, v in tags.items() if y != x})

    def pool(L, **k): return L.start() and L.list() and L.toss() and L.link(**k) and L.each("take_pool", sid=L.sid)
    def pad(L, j, b, seed, k): return pad(L.r, L.counts, "uniform pads" not in L.n.drop, "pad", L.sid, j, b, seed, k)

    def commit(L, b):
        out = L.each("commit", head=L.head, b=b)
        cells = out and [[unpack(s, L.counts, L.r["n"]) for s in v[1]] for v in out.values()]
        if not out or any(s is None for v in cells for s in v):
            return None
        L.blocks[b] = dict(cms=[v[0] for v in out.values()], cells=cells, seeds={}, o={}, said={}, z={})
        L.bind(b)
        return out

    def bind(L, b, sums=None):
        x = L.blocks[b]
        x["sums"] = sums or [pack(sum(c[k] for c in x["cells"]) % L.mod, L.counts) for k in range(L.r["K"])]
        x["path"] = [L.n.h("sum", L.sid, b, k, v) for k, v in enumerate(x["sums"])]
        x["pads"] = L.n.h("pads", x["cms"])
        x["e"] = L.n.h("bound", x["pads"], L.n.h("root", x["path"]))

    def reveal(L, b, msg, at=None, approve=True, S=None, key=None, **more):
        x, word = L.blocks[b], (key or L.g.g, tuple(S or L.S), msg)
        [L.who[j].approve(*word) for j in (range(L.T) if at is None else at) if approve]
        x["msg"], x["mu"] = msg, more.get("mu", L.pub.digest(msg))
        out = L.each("reveal", at, head=L.head, b=b, e=x["e"], msg=msg, **more)
        x["seeds"].update(out or {})
        return out

    def steer(L, b, seeds=None, how="refuse"):
        x, by = L.blocks[b], -1 if "row 0 last" in L.n.drop else 0
        x["shown"] = seeds or [x["seeds"].get(j, ZERO) for j in range(L.T)]
        sums = [unpack(v, L.counts, L.r["n"], how) for v in x["sums"]]
        x["picks"] = [v is not None and L.pub.steer(L.file, x["mu"], np.roll(summed((v - sum(L.pad(j, b, s, k) for j, s in zip(L.S, x["shown"]))) % L.mod, L.r, L.counts), by, 0)) for k, v in enumerate(sums)]
        x["cts"] = [v[0] if v else bytes(64) for v in x["picks"]]

    def score(L, b, at=None):
        x = L.blocks[b]
        out = L.each("score", at, head=L.head, b=b, cts=x["cts"])
        x["o"].update(out or {})
        return out

    def find(L, b, good=True): return next((k for k, v in enumerate(L.blocks[b]["picks"]) if v and inside(L.r, [o[k] for o in L.blocks[b]["o"].values()]) == good), None)

    def prove(L, b, k, at=None, scores=None, **more):
        x = L.blocks[b]
        x["k"], x["scores"] = k, scores or [x["o"][j][k] for j in range(L.T)]
        out = L.each("prove", at, **dict(head=L.head, b=b, k=k, sum=x["sums"][k], path=x["path"], seeds=x["shown"], scores=x["scores"]) | more)
        x["said"].update(out or {})
        return out

    def answer(L, b, at=None, links=None):
        x = L.blocks[b]
        out = L.each("answer", at, head=L.head, b=b, links=links or [x["said"][j][0] for j in range(L.T)], proofs=lambda j: [x["said"][(j - d) % L.T][1] for d in range(1, L.r["T"])])
        x["z"].update(out or {})
        return out

    def scored(L, b, msg=b"m", **more): return (b in L.blocks or L.commit(b)) and L.reveal(b, msg, **more) and (L.steer(b) or L.score(b))
    def proved(L, b, msg=b"m", **more): return L.scored(b, msg, **more) and (k := L.find(b)) is not None and L.prove(b, k)

    def sign(L, b, msg=b"m", **more):
        x = L.proved(b, msg, **more) and L.answer(b) and L.blocks[b]
        return bool(x) and L.pub.combine(x["picks"][x["k"]], x["z"].values(), msg)

    def signs(L, **more): return [L.sign(b, b"m%d" % b, **more) for b in range(L.B)]

    def bare(L, b, shares=False):
        """The sum of the responses less the nonces of the cheaters, and with shares less their terms in the key too."""
        x, pools = L.blocks[b], [w.pools[L.head] for w in L.who if w.corrupt]
        z = sum(x["z"].values()) - sum(p["blocks"][b]["y"][x["k"]] + shares * moved(p, x["cts"][x["k"]]) for p in pools)
        return (z + P1 // 2) % P1 - P1 // 2, L.pub.ball(x["cts"][x["k"]])


def rate(net):
    """True if the count of tries, which time shows, leaves its public rate by five deviations."""
    c = np.concatenate([t["count"][t["count"] > 0] for t in net.time] or [[]])
    return len(c) > 0 and abs(len(c) / c.sum() - 4 / 9) > 5 * 4 / 9 * np.sqrt(5 / 9 / len(c))


def off(net):
    """The observer's test of Lemma G2 (c): the kept nonces of honest parties against the true covariance at the row of the pool, at five deviations."""
    for p, y, _, g, _ in net.draws:
        r, K = p["r"], len(y)
        x, l, step = p["t"]["share"][drawn(r)] / D, r["l"], ((Q - 1) // np.array(r["counts"]))[:, None]
        w = words(x, check(x, r), r)
        e = y / w["sig"][:, None] - w["lift"] * np.einsum("iab,kb->kia", w["U"], g[:, :-1])
        acc = np.cumsum(np.einsum("iab,kia->kib", w["U"], e), 1)[:, l - 1:]
        res = np.array([np.linalg.solve(w["walk"][j], (w["sig"][l + j] * e[:, l + j] + acc[:, j] @ w["pull"][j].T)[:, w["order"]].T).T for j in range(r["k"])]).swapaxes(0, 1)
        due = np.exp(-2 * np.pi**2 * w["v"] / step**2)
        phase = (due * (np.cos(2 * np.pi * res / step) - due)).sum() / np.sqrt(K * (due**2).sum() / 2)
        along = [(abs(roots(acc[:, j]))**2 / r["n"] / (w["s"][j] * (1 - w["s"][j]))).mean() - 1 for j in (0, -1)]
        if abs(phase) > 5 or max(map(abs, along)) > 5 / np.sqrt(K * r["n"] / 2) or abs((res**2 / w["v"]).mean(0) - 1).max() > 5 * np.sqrt(2 / K):
            return True
    return False


def line(g, pairs):
    """True if the pairs (a, b) of values at the roots give the line of the first part of the rest of party 0 at each root, as the top eigenvector of the sum of a b*."""
    if not len(pairs[0]):
        return False
    a, b = pairs
    m = np.einsum("kiz,kjz->zij", a, b.conj())
    top, x = np.linalg.eigh(m + m.conj().swapaxes(1, 2))[1][..., -1], roots(g.rest()[:a.shape[1]]).T
    return (abs((top * x.conj()).sum(1)) / np.linalg.norm(x, axis=1)).min() > 0.95
