"""The world and the coordinator for _two_round_parties.py. The coordinator holds public values only. A play may edit each message, and may read the stores of corrupt parties."""
from _two_round_parties import *


class World(Net):
    def start(n, g="four", C=(), most=64, **change):
        """Describes, deals and stores a key. Gives the world, or None if an honest party refuses the description."""
        n.g = g = dict(ROWS[g], **change)
        n.C, n.R, n.bits, n.desc = set(C), ring(g), Bits(n), dict(version="two rounds", row=g, most=most)
        n.K = {i: Signer(n, i, i in n.C) for i in range(1, g["N"] + 1)}
        if not all([x.describe(desc=n.desc) for x in n.K.values()]):
            return None
        seeds, piece, n.rec = dealt(*sorted(g.items()))
        n.kid, n.key, n.piece = Hs("id", n.desc, n.rec["pk"]), sum(piece.values()), piece
        for i, x in n.K.items():
            x.store = dict(desc=n.desc, kid=n.kid, rec=n.rec, seeds={U: y for U, y in seeds.items() if i not in U}, piece={V: y for V, y in piece.items() if i not in V}, kept={}, runs={})
        return n

    def setup(n):
        """The ideal set-up of group keys on a helped row."""
        run, every = n.rng.bytes(32), tuple(n.K)
        keys = {G: n.rng.bytes(32) for G in combinations(every, n.g["T"] - n.g["f"])}
        for i, x in n.K.items():
            x.store["runs"][run] = {G: y for G, y in keys.items() if i in G}
        return run

    def approve(n, who, S, text, kid=None, party=None): [n.K[i].approved.append((kid or n.kid, S, party or i, text)) for i in who]
    def honest(n, S): return [i for i in S if i not in n.C]
    def s1(n, x): return x is not None and bool((np.asarray(x) % PP == n.key[:n.R.n1] % PP).all())

    def seed(n, o, G, keys=None):
        """The seed of a group as the adversary has it, or None."""
        for i in set(G) & n.C:
            return n.K[i].sigma(o, G)
        if keys or not any(not set(U) & set(G) for U in combinations(n.K, n.g["act"] - 1)):
            return keys[G] if keys else Hs("sigma", n.kid, G, root({}, G), size=32)

    def theirs(n, o, make, without=0, keys=None):
        """The pieces of a value that the adversary can form."""
        got = {U: n.seed(o, others(o["S"], U), keys) for U in combinations(o["S"], o["f"]) if without not in U}
        return {U: make(k, U) for U, k in got.items() if k}


class Pool:
    """Steps 1 to 7, and then 8 and 9 for each block that is asked."""

    def __init__(r, n, sizes=(4,), S=None, edit=None, stop=None, **more):
        r.n, r.K, r.R, r.S, r.sizes, r.edit, r.log, r.blocks = n, n.K, n.R, S or tuple(range(1, n.g["T"] + 1)), sizes, edit or {}, {}, {}
        if n.g["kind"] == "helped" and "run" not in more:
            more["run"] = n.setup()
        r.eye = Signer(n, 0, True)  # forms public values only
        r.h = {i: r.K[i].begin(kid=n.kid, S=r.S, sizes=sizes, **more) for i in r.S}
        r.run = more.get("run")
        r.ready = None not in r.h.values() and r.steps(stop, more)

    def ask(r, name, who, make):
        out = {i: getattr(r.K[i], name)(h=r.h[i], **r.edit.get(name, lambda m, i, r: m)(make(i), i, r)) for i in who}
        r.log[name] = {i: x for i, x in out.items() if x is not None}
        return r.log[name] if len(r.log[name]) == len(out) else None

    def steps(r, stop, more):
        S, f = r.S, r.n.g["f"]
        names = r.names = r.edit.get("names", lambda x, r: x)([r.h[j] for j in S], r)
        r.o = o = dict(d=r.n.desc, S=S, f=f, sizes=r.sizes, pid=Hs("pool", r.n.kid, S, r.sizes, names, r.run), keys=next((r.K[i].pools[r.h[i]]["keys"] for i in S if i in r.n.C), None))
        r.eye.roles(o)
        if (own := r.ask("listed", S, lambda i: dict(names=names))) is None or stop == 1:
            return False
        try:
            r.idx = r.edit.get("idx", lambda x, r: x)({a: {g: own[g][a] for g in o["Sp"][a[0]]} for a in o["all"]}, r)
        except KeyError:
            return False
        if not r.ask("indices", S, lambda i: dict(idx=r.idx)) or (sent := r.ask("early", S, lambda i: {})) is None:
            return False
        r.early, r.shat = {i: m["entries"] for i, m in sent.items()}, sum(m["part"] for m in sent.values() if m["part"] is not None) % PP
        if stop == 3 or (tau := r.ask("toss", S, lambda i: dict(early=r.early))) is None:
            return False
        r.line = r.edit.get("line", lambda x, r: x)(through({n + 1: tau[j] for n, j in enumerate(S[:f + 1])}), r)
        return stop != 4 and r.rest(stop)

    def rest(r, stop=None):
        S = r.S
        if (late := r.ask("late", S, lambda i: dict(line=r.line))) is None or stop == 5:
            return False
        r.late = r.edit.get("proofs", lambda x, r: x)({i: m["proof"] for i, m in late.items() if m["proof"]}, r)
        if (sums := r.ask("verdict", S, lambda i: dict(late=r.late))) is None or stop == 6:
            return False
        r.sums = {v: sum(m[v] for j, m in sums.items() if j != v) % P for v in S}
        if (out := r.ask("ready", S, lambda i: dict(reply=r.sums[i]))) is None:
            return False
        seen = r.K[S[0]].pools[r.h[S[0]]]
        r.o.update({x: seen[x] for x in ("pd", "tr", "live")})  # public values, which the coordinator forms from what it relayed
        r.tables = {(a, g): x for g, m in out.items() for a, x in m["tables"].items()}
        r.rows = {a: (sum(m["rows"][a] for m in out.values()) % P).reshape(r.R.G, -1) for a in r.o["live"]}
        return True

    def state(r, i): return r.K[i].pools[r.h[i]]

    def commit(r, b):
        com = r.ask("commit", r.o["A"][b], lambda i: dict(b=b))
        if com:
            r.blocks[b] = dict(com=com, cms={i: m["cm"] for i, m in com.items()}, flags={i: m["flags"] for i, m in com.items()}, sum=sum(m["cells"] for m in com.values()) % 1024)
        return com

    def opens(r, b):
        t, o, R = r.blocks[b], r.o, r.R
        t["sds"] = r.ask("opens", o["A"][b], lambda i: dict(b=b, cms=t["cms"], flags=t["flags"], sum=t["sum"]))
        return t["sds"] and r.sums_of(b)

    def sums_of(r, b):
        t, o, R = r.blocks[b], r.o, r.R
        inside = r.eye.inside(o, b)
        t["ct"] = r.eye.content(o, b, t["cms"], t["flags"], t["sum"])
        t["w"] = dict(zip(inside, R.opened((t["sum"] - sum(r.eye.seal(o, b, i, x)[1] for i, x in t["sds"].items())).reshape(-1, R.n2))))
        t["Y"] = {a: sum(m["Y"][a] for m in t["com"].values()) % P2 * (P1 * pow(P1, -1, P2)) % PP for a in inside}
        t["free"] = [a[1] for n, a in enumerate(inside) if not any(x[n] for x in t["flags"].values())]
        t["opened"] = set()
        return t["free"]

    def block(r, b=0): return r.ready and r.commit(b) and r.opens(b)


class Ask:
    """One request: rounds 1 and 2, the walk along the chain, and the showing."""

    def __init__(q, r, b, ks, msg=b"m", ctx=b"", V=None, approve=True, more=None, mu=None, who=None):
        q.r, q.n, q.R, q.b, q.ks, q.text, q.t, q.o, q.eye = r, r.n, r.R, b, ks, (ctx, msg), r.blocks[b], r.o, r.eye
        if approve:
            q.n.approve(V or r.S, r.S, q.text)
        q.mu, t = mu or q.R.mu(q.n.rec["pk"], ctx, msg), q.t
        q.dg = q.eye.first(q.o, b, t["ct"], ks, q.mu, V)
        make = lambda i: dict(b=b, ct=t["ct"], text=q.text, ks=ks, **(dict(V=V) if V else {}), **(dict(sds=t["sds"]) if i in q.o["A"][b] and i not in t["opened"] else {})) | (more(i) if more else {})
        got = r.ask("ask", who or r.S, make)
        t["opened"] |= set(r.log["ask"])
        q.sent, q.line, q.seen, q.sig, q.won = r.log["ask"], got and [sum(x) % P for x in zip(*got.values())], [], None, None

    def picked(q, line): return [q.R.pick(q.n.rec, q.mu, q.t["w"][q.b, k], q.eye.shift(q.dg, line, k)) for k in q.ks]

    def two(q, line=None, more=None, who=None):
        """Round 2. Gives the request if all who were asked have answered."""
        q.line = line or q.line
        if not q.line:
            return None
        q.picks = q.picked(q.line)
        cts = [x and x["ct"] for x in q.picks]
        q.d2, q.chain = q.eye.second(q.dg, q.line, cts), [n for n, x in enumerate(cts) if x]
        q.bodies = q.r.ask("answer", who or q.r.S, lambda i: dict(dg=q.dg, line=q.line, **({} if i in q.o["A"][q.b] else dict(picks=cts))) | (more(i) if more else {}))
        return q.bodies and q

    def cut(q, raw):
        """The parts of a body with no lock on it: terms for each prime, and the tail."""
        ends = np.cumsum([0] + [1 + (q.o["f"] + 1) * n for n in q.R.lanes])
        return [np.frombuffer(raw[a:b], np.uint8).astype(np.int64) for a, b in zip(ends, ends[1:])], raw[ends[-1]:]

    def at(q, place): return q.b, q.ks[q.chain[place]]
    def bare(q, place, locks): return {j: q.cut(q.eye.shut(x[place], q.d2, q.at(place), j, locks.get(j))) for j, x in q.bodies.items()}

    def read(q, place, locks):
        """The walk at one place: v, digit, labels, seeds and the kind of each seed."""
        a, R, Sp = q.at(place), q.R, q.o["Sp"][q.b]
        parts = q.bare(place, locks)
        tot = [sum(x[0][n] for x in parts.values()) % p for n, p in enumerate(R.pr)]
        v = int(R.crt([x[:1] for x in tot])[0])
        lab = {g: [x[1 + e * n:1 + (e + 1) * n] for x, n in zip(tot, R.lanes)] for e, g in enumerate(Sp)}
        keys, d = {g: R.walk((q.o["pid"], a, g), q.r.tables[a, g][0], v, lab[g])[0] for g in Sp}, v // R.w
        seeds = {g: int(q.r.rows[a][d, e] - sum(q.eye.over(q.o, a, j, d, g, keys[j]) for j in Sp)) % P for e, g in enumerate(Sp)}
        return dict(a=a, v=v, d=d, lab=lab, seeds=seeds, parts=parts, c=R.ball(q.picks[q.chain[place]]["ct"]), miss={g: Hs("check", q.o["pid"], a, g, x, size=32) == q.r.tables[a, g][1] for g, x in seeds.items()})

    def points(q, got, seeds):
        """The packed points of all signers, and the seeds in the boxes, under these accept seeds."""
        a, Sp, n = got["a"], q.o["Sp"][q.b], -(-q.R.n1 // (q.o["f"] + 1))
        tail = {j: q.eye.inner(x[1], q.d2, a, j, seeds[j]) if j in Sp else x[1] for j, x in got["parts"].items()}
        rest = others(q.r.S, Sp)
        box = {(j, g): tail[g][4 * n + 32 * e:4 * n + 32 * e + 32] for g in Sp for e, j in enumerate(rest)}
        pts = {j: np.frombuffer(x[:4 * n], "<u2").astype(np.int64).reshape(2, n) for j, x in tail.items()}
        return {j: [(x[e] - (sum(q.eye.stream(q.d2, a, j, g, box[j, g], p, n) for g in q.eye.covering(q.o, q.b)) if j in rest else 0)) % p for e, p in enumerate((P1, P2))] for j, x in pts.items()}, box

    def response(q, got, seeds):
        """The sum of the nonces plus c times the key, modulo p', as the points give it."""
        pts, S, f = q.points(got, seeds)[0], q.r.S, q.o["f"]
        at = lambda e, p: np.stack([sum(weight(others(range(1, len(S) + 1), (x,)), x, -1 - t, p) * pts[j][e] for x, j in enumerate(S, 1)) % p for t in range(f + 1)], 1).ravel()[:q.R.n1]
        return (q.R.crt([at(0, P1), at(1, P2)], (P1, P2)).astype(np.int64) + q.t["Y"][got["a"]] + q.R.times(got["c"], q.r.shat) + PP // 2) % PP - PP // 2

    def onward(q, place, locks, seeds): return {g: q.eye.lock(q.d2, g, place, locks.get(g, b""), x) for g, x in seeds.items()}

    def walk(q, show=True):
        """The honest walk. It keeps what it read at each place, and shows accept seeds."""
        locks = {}
        for place in range(len(q.chain)):
            got = q.read(place, locks)
            q.seen.append(dict(got, locks=locks))
            if not all(got["miss"].values()):
                if not any(got["miss"].values()):
                    q.won, pick = place, q.picks[q.chain[place]]
                    q.z = q.response(got, got["seeds"])
                    sig = q.R.combine(q.n.rec, pick, q.z + pick["plus"])
                    q.sig = sig if q.R.verify(q.n.rec, *q.text, sig) else None
                    q.raw = sig
                    if show and q.r.ask("show", got["seeds"], lambda g: dict(dg=q.dg, place=place, seed=got["seeds"][g])):
                        q.t["free"] = list(q.ks[q.chain[place] + 1:]) + q.t["free"]
                break
            locks = q.onward(place, locks, got["seeds"])
        return q


def request(r, b, count, msg=b"m", **more):
    """A request on the next free attempts of the coordinator's own list."""
    t = r.blocks[b]
    ks, t["free"] = tuple(t["free"][:count]), t["free"][count:]
    return Ask(r, b, ks, msg, **more)


def truth(n, r, a, c):
    """For the checks of the toy only: the value v that the test should read."""
    R, o = n.R, r.o
    u, G = sum(r.state(i)["u"][a] for i in o["A"][a[0]]), sum(r.state(i)["aux"][o["A"][a[0]]]["g"] for i in o["A"][a[0]])
    return int(run_of(n, r)["R"][a] - c @ u - R.form(c) @ np.append(G[0] // 2, G[1:])) % R.M


def run_of(n, r): return n.bits.runs[r.state(n.honest(r.S)[0])["rid"]]


def signs(n, want, sizes, count, **more):
    """Honest pools and requests. True if each release is the true one, and the verifier accepts the signatures on their messages only."""
    done, lists = 0, 0
    while done < want and not n.refused:
        S = list(combinations(n.K, n.g["T"]))[5 * lists % comb(n.g["N"], n.g["T"])]
        r = Pool(n, sizes, S)
        for b in range(len(sizes)):
            r.block(b)
            while r.ready and r.blocks[b]["free"] and done < want and not n.refused:
                lists += 1
                q = request(r, b, count, b"%d" % lists, **(dict(V=S[lists % 3:][:3]) if n.g["kind"] == "helped" else {}))
                q.two()
                q.walk()
                if not all(x["v"] == truth(n, r, x["a"], x["c"]) and all(x["miss"].values()) == (not run_of(n, r)["b"][x["a"]][x["d"]]) for x in q.seen):
                    return False
                done += bool(q.sig) and not n.R.verify(n.rec, b"", q.text[1] + b"x", q.sig)
    return done == want and not n.refused
