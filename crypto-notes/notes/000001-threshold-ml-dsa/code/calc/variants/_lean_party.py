"""The signer of glaze_lean_inputs.py. Each method marked as a step takes one message and makes the tests of Tables A to C in proofs/glaze-lean.md."""
from _lean_relation import *

BUILD = [("hash", 4, 64, 300, 2000, 6), ("hash", 1, 64, 300, 2000, 6), ("pairwise", 4, 64, 300, 2000, 6), ("pairwise", 1, 64, 300, 2000, 6), ("shared", 4, 64, 300, 2000, 6), ("shared", 1, 64, 300, 2000, 6),
         ("own", 1, 64, 300, 2000, 6), ("hash", 4, 64, 256, 2000, 6), ("hash", 4, 64, 300, 2000, 2), ("pairwise", 4, 64, 300, 2000, 2)]
BUILD = [x + (ring,) for ring in (False, True) for x in BUILD]      # ring: the mark for fewer verifiers
NM, TRIES = 2 * (DEG - 1), 200
def numbers(row): return row.name + (row.m0, row.b)
def rng(*name): return np.random.default_rng(list(flow(16, name)))
def seed(pk, pid, entries, secrets): return H("toss", pk, pid, [(j, x[:2]) for j, x in entries.items()], list(secrets.values()))
def kpow(d, e): return functools.reduce(kmul, [d] * e, np.array([1, 0], I8))
def at_point(U, d): return sum((kmul(y, kpow(d, e)) for e, y in enumerate(U)), np.zeros(2, I8)) % P
def pack(x): return (x[0::2] + kmul(x[1::2], np.array([0, 1], I8))) % P
def inside(row, v): return row.level <= v % P < row.level + WIDE
NEWTON = np.array([[int(x) * inv(6) % P for x in r] for r in ((6, 0, 0, 0), (-11, 18, -9, 2), (6, -15, 12, -3), (-1, 3, -3, 1))], I8)      # values at 0, 1, 2, 3 to coefficients


@functools.lru_cache(4096)
def pick(content, k):
    """Steering is ideal: an admissible challenge from a hash."""
    r = rng("pick", content, k)
    while True:
        c = np.zeros(NR, I8)
        c[r.choice(NR, TAU, replace=False)] = r.choice([-1, 1], TAU)
        if admissible(c):
            return c


class Signer(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.key, s.runs, s.pools, s.approved, s.lie, s.host, s.m0, s.lasting = None, {}, {}, set(), {}, net.rng.bytes(32), None, net.rng.bytes(32)

    def forms(s, rule):
        """For a rule on how a value is formed, which cheaters follow to stay in step."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def does(s, rule): return s.forms(rule) or s.corrupt      # a rule that guards the own secrets, which cheaters keep too

    def must(s, *tests):
        """Tests of a base file, with no play."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def bend(s, at, value, *more): return s.lie[at](value, *more) if at in s.lie else value

    def row(s, name):
        """A row of the own code. m0: a number that a later build has changed."""
        row = make(*name, wide=tuple(x for x in ("cut", "slack") if not s.forms(x + " range")))
        if s.m0:
            row = NS(**vars(row) | dict(m0=s.m0, S=row.S * row.m0 / s.m0, b=row.b * row.m0 // s.m0))
        return row

    # Table A.
    @step("pk", "row", "rest", "kappa", "pairs")
    def take(s, **entry):
        s.must(entry["row"][:7] in BUILD)
        s.need(numbers_at_take=numbers(s.row(entry["row"][:7])) == entry["row"])
        s.key, s.disk = entry, dict(key=entry, tag=s.seal(entry))
        return True

    def seal(s, key): return H(s.host, {k: v.tolist() if k == "rest" else v for k, v in key.items() if k != "row" or s.keeps("row tag")})

    def load(s):
        key, s.key, s.runs, s.pools, s.approved = s.disk["key"], None, {}, {}, set()
        for rule, ok in (("row tag", s.disk["tag"] == s.seal(key)), ("numbers at load", key["row"][:7] in BUILD and (numbers(s.row(key["row"][:7])) == key["row"] or not s.keeps("numbers at load")))):
            if not ok:
                return s.net.refused.append((s.name, "load", rule))
        s.key = key

    # Table B.
    @step("S", "B", "comb?", "row?")
    def start(s, S, B, comb=None, row=None):
        s.must(s.key, s.name in S)
        name, kappa = s.key["row"][:7], s.key["kappa"]
        if row and not s.keeps("one row"):      # a second row of the code, with a check of its own
            name, kappa = row, key_check(s.key["rest"], s.row(row))
            s.must(row in BUILD, kappa is not None)
        run = s.fresh(8)
        s.runs[run] = NS(row=s.row(name), kappa=kappa, S=S, B=B, comb=name[2] if s.forms("comb of row") or not comb else comb)
        return run

    def pool(s, pid, now, then):
        p = s.pools.get(pid)
        s.must(p, p and p.at == now)
        p.at, p.then = then if s.corrupt else None, then      # a failed test ends the pool
        return p

    def done(s, p, out):
        p.at = p.then
        return out

    def provers(s, p, way=-1): return sorted(p.S[(p.S.index(s.name) + way * t) % len(p.S)] for t in range(1, s.net.T)) if p.row.ring else [j for j in p.S if j != s.name]
    def zero(s, p, shape, *label): return sum((1 if s.name < j else -1) * below(int(np.prod(shape)), s.key["pairs"][j], label).reshape(shape) for j in p.S if j != s.name)
    def tag(s, p, a, b, *x): return H(s.key["pairs"][b if a == s.name else a], "tag", p.pid, a, b, x)

    @step("run", "pid")
    def list1(s, run, pid):
        p, coin = s.runs.pop(run, None), s.net.handed.pop((pid, s.name), None)
        s.must(p, coin, coin and coin.run == run)
        row, i, q = p.row, s.name, p.row.link
        p.gone, p.pid, p.count, p.at, p.blocks, p.frm, p.to = set(), pid, p.B * row.K, "list2", {}, s.provers(p), s.provers(p, 1)
        p.G, p.scale = -(-p.count // q), row.S      # the judge reads kappa on this scale, since nonces are ideal
        s.need(numbers_at_list=s.key["row"][7:] == (row.m0, row.b), coins_named=(coin.link, coin.comb) == (q, row.comb))
        s.must(len(coin.x) * q == (p.G * q if s.keeps("count of coins") else p.count))
        pads = s.zero(p, coin.x.shape, "pads", pid)
        if not s.forms("all pads"):      # no pads on the shares of E at the places after the first
            pads[:, 1:q] = 0
        p.coin, call = (coin.x + pads) % P, s.fresh()
        r, g = rng(call, "list"), np.arange(p.count) // q
        x = r.standard_normal((p.count, DIM))
        j = r.integers(0, 4, (p.count, 1))
        leaf = np.concatenate([np.rint(128 * x / np.linalg.norm(x, axis=1)[:, None]).astype(I8), j if row.hash else np.concatenate([j & 1, j >> 1], 1), p.coin[g, :q + LINK]], 1)
        p.w, p.kappa = s.bend("leaves", leaf % P, p), s.bend("kappa", p.kappa % P, p)
        p.secret, p.salt = [r.bytes(32), r.bytes(32)], [r.bytes(32) for _ in range(p.count)]
        cms = tuple(H("secret", n, pid, i, y) for n, y in enumerate(p.secret))
        s.pools[pid], n = p, s.net
        if row.hash:
            p.nu = below(TIE, call if s.forms("new nu") else s.lasting, "nu") if s.forms("nu apart") else coin.spare
            p.khat = s.bend("khat", lin(HAT, p.kappa), p)
            p.u = [s.bend("mask", np.concatenate([p.khat, p.nu, below(row.n2 - row.n0, call, "mask", b)]), p, b) for b in range(p.B)]
            p.kw = [np.concatenate([p.nu, x]) % P for x in s.bend("digits", [digits(row, p.kappa)], p)]
            p.tree = [n.commit(s, (pid, i, b), u) for b, u in enumerate(p.u)] + [s.leaf(p, 0, k, p.u[k // row.K][row.n0:row.n1]) for k in range(p.count)] + [n.commit(s, (pid, i, "key"), x) for x in p.kw]
            p.entry = (H("root", p.tree),) + cms
            return dict(entry=p.entry, to={})
        size, p.mine, p.trees, out = row.n2 - row.n0 + NM * (row.form == "pairwise"), {}, {}, {}
        p.entry, p.kd = (b"",) + cms, s.bend("digits", [digits(row, p.kappa)], p)[0] % P
        for j in p.to:
            p.mine[j] = names = n.positions(i, j, [row.n0] + [size] * p.B, pid if row.form == "shared" else None)
            u = [n.held(i, j, y)[0] for y in names]
            p.trees[j] = [[s.leaf(p, j, k, u[1 + b][:row.n1 - row.n0]) for k in range(b * row.K, (b + 1) * row.K)] for b in range(p.B)]
            msg = dict(names=names, dk=(p.kd - u[0]) % P, roots=[H("root", y) for y in p.trees[j]])
            out[j] = dict(msg, tag=s.tag(p, i, j, "list", msg))
        return dict(entry=p.entry, to=out)

    def leaf(s, p, j, k, u): return H("leaf", p.pid, s.name, j * (p.row.form == "pairwise"), k, p.salt[k], (p.w[k] - u) % P)

    @step("pid", "entries", "msgs")
    def list2(s, pid, entries, msgs):
        p = s.pool(pid, "list2", "tossed")
        row = p.row
        s.must(tuple(entries) == p.S, entries[s.name] == p.entry, set(msgs) == set([] if row.hash else p.frm))
        for i, x in msgs.items():
            size = [row.n0] + [row.n2 - row.n0 + NM * (row.form == "pairwise")] * p.B
            s.must(set(x) == {"names", "dk", "roots", "tag"})
            s.must(x["tag"] == s.tag(p, i, s.name, "list", {a: x[a] for a in ("names", "dk", "roots")}), residues(x["dk"], row.n0), len(x["roots"]) == p.B, [y[2] for y in x["names"]] == size)
            x["keys"] = [s.net.keys(i, s.name, y) for y in x["names"]]      # batches that have ended by now
        p.list, p.heard = entries, msgs
        return s.done(p, p.secret[0])

    def toss(s, p, secrets):
        p.toss = seed(s.key["pk"], p.pid, p.list, secrets)
        lam = below(p.row.link * LINK, "link", p.toss).reshape(-1, LINK)
        lam %= s.net.columns
        p.lam, p.Y = lam if s.forms("columns") else np.repeat(lam[:1], len(lam), 0), below(TIE * 32, "tie", p.toss).reshape(TIE, 32)

    def link(s, p, x): return (x[..., -LINK:] + lin(p.lam.T, x[..., -LINK - p.row.link:-LINK].T).T) % P
    def binding(s, p, i, digest, t): return H("key proof", p.pid, i, digest, p.toss, t if s.forms("t hashed") else 0)

    @step("pid", "secrets")
    def tossed(s, pid, secrets):
        p = s.pool(pid, "tossed", "links")
        s.must(tuple(secrets) == p.S, *(H("secret", 0, pid, j, x) == p.list[j][1] for j, x in secrets.items()))
        s.toss(p, secrets)
        p.share = s.bend("shares", s.link(p, p.w[::p.row.link]), p)
        out = dict(share=p.share)
        if p.row.hash:
            place = p.B + p.count
            p.t = (p.nu + lin(p.Y, lin(HAT, p.kappa))) % P
            out["key"] = dict(t=s.bend("t", p.t, p), tree=p.tree, proof=s.net.prove(s, p.tree[place], s.binding(p, s.name, p.tree[place], p.t)))
            s.does("sends path") or out["key"].pop("tree")
        return s.done(p, out)

    @step("pid", "links", "keys")
    def links(s, pid, links, keys):
        p = s.pool(pid, "links", "ready" if s.pools.get(pid) and s.pools[pid].row.form == "own" else "check1")
        row, n = p.row, s.net
        if row.form == "own":      # each member sends links of its own, and an ideal tie finds them true
            s.must(tuple(links) == p.S, n.tied(p, links))
        else:
            s.must(residues(links, p.G if s.keeps("count of links") else p.count, LINK))
        s.must(s.keeps("entries of provers") or not row.hash or tuple(keys) == p.S)      # without the rule, the base asks for one entry for each member
        s.need(all_keys=list(keys) == (p.frm if row.hash else []))
        p.ts = {}
        for i, x in keys.items():
            place = p.B + p.count if s.keeps("key place") else x.get("place", p.B + p.count)
            s.need(key_place=set(x) <= {"t", "tree", "proof"})
            s.must(residues(x["t"], TIE), len(x.get("tree", ())) > place)
            good = H("root", x.get("tree")) == p.list[i][0] and n.holds((pid, i, "key"), x["tree"][place], s.binding(p, i, x["tree"][place], x["t"]), x["proof"], lambda w: key_relation(row, w, p.Y, x["t"]))
            if not good and not s.corrupt and not s.keeps("names nobody"):
                n.named.add(i)
            s.need(key_proof=good)
            p.ts[i] = x["t"]
        p.links = links
        return s.done(p, p.secret[1])

    @step("pid", "secrets")
    def check1(s, pid, secrets):
        p = s.pool(pid, "check1", "check2")
        s.must(tuple(secrets) == p.S, *(H("secret", 1, pid, j, x) == p.list[j][2] for j, x in secrets.items()))
        q, coin = p.row.link, H("check", p.toss, [x[2] for x in p.list.values()], list(secrets.values()))
        rho = below(p.G * LINK, coin).reshape(p.G, LINK)
        rho = rho if s.forms("coefficients") else np.repeat(rho[:, :1], LINK, 1)
        key, macs = p.coin[:, q + LINK], p.coin[:, q + LINK + 1:]
        x = (int((rho * ((s.link(p, macs) - p.links * key[:, None]) % P) % P).sum()) + int(s.zero(p, (1,), "view", pid, p.toss, coin, p.links)[0])) % P
        p.open = (x, s.fresh())
        return s.done(p, H("share", pid, s.name, *p.open))

    @step("pid", "cms")
    def check2(s, pid, cms):
        p = s.pool(pid, "check2", "check3")
        s.must(tuple(cms) == p.S, cms[s.name] == H("share", pid, s.name, *p.open))
        p.cms = cms
        return s.done(p, p.open)

    @step("pid", "opens")
    def check3(s, pid, opens):
        p = s.pool(pid, "check3", "ready")
        s.must(tuple(opens) == p.S, *(H("share", pid, j, *x) == p.cms[j] for j, x in opens.items()), sum(x[0] for x in opens.values()) % P == 0)
        return s.done(p, True)

    def wipe(s, p, b):
        """Shares of a quartet go once each block that holds one of its attempts is taken."""
        q, K = p.row.link, p.row.K
        for g in range(b * K // q, ((b + 1) * K - 1) // q + 1):
            ks = range(g * q, min(g * q + q, p.count))
            done = all(p.blocks.get(k // K, NS(at=0)).at in ("proved", "used") for k in ks) if s.does("wipe by state") else ks[-1] // K == b
            if (done or not s.does("late wipe")) and not s.corrupt:
                p.w[ks.start:ks.stop, -q - LINK:] = 0
                p.gone.add(g)

    def holds(s, p, *ks):
        if p.gone & {k // p.row.link for k in ks}:
            raise Refused("not held")

    # Table C.
    def block(s, pid, b, now, then):
        p = s.pools.get(pid)
        s.must(p, p and p.at == "ready" and 0 <= b < p.B)
        x = p.blocks.setdefault(b, NS(at="fresh"))
        s.must(x.at == now)
        x.at = then
        return p, x, range(b * p.row.K, (b + 1) * p.row.K)

    def kap(s, p): return p.khat if p.row.hash else p.kappa

    def public(s, p, x, i, k):
        O, u, shift = turn(p.toss, i, k)
        return dict(mats=cuts(p.row, O, u), shift=shift, c=pick(x.content, k), lam=p.lam, Y=p.Y, place=k % p.row.link)

    def witness(s, p, x, k, radius, slack, n1=None):
        pub = s.public(p, x, s.name, k)
        return later(p.row, s.kap(p), p.w[k], pub["c"], pub["mats"], pub["shift"], radius, slack, n1)

    @step("pid", "b", "msg")
    def score(s, pid, b, msg):
        """Commit, Reveal and Score of the base in one step."""
        s.must((pid in s.pools and s.pools[pid].S, msg) in s.approved)
        p, x, ks = s.block(pid, b, "fresh", "scored")
        r, row = rng(s.fresh(), "score"), p.row
        s.holds(p, *ks)
        x.content, x.late, x.o = H("content", pid, p.toss, b, p.S, s.key["pk"], msg), {}, {}
        for k in ks if not s.corrupt else ():
            shell = (int(p.w[k, DIM] + (0 if row.hash else 2 * p.w[k, DIM + 1])) + turn(p.toss, s.name, k)[2]) % 4
            radius = next(y for y in np.rint(16 * np.sqrt(r.chisquare(DIM, 200))).astype(int) if LOW[shell] < y < HIGH[shell])
            x.late[k], theta = s.witness(p, x, k, int(radius), int(r.integers(-row.slack // 2, row.slack // 2)))
            at = k if s.keeps("k in pool") else k % row.K
            x.o[k] = (int(p.w[at, -LINK - row.link + at % row.link]) + theta) % P
            s.net.scores[pid, k, s.name] = theta
        return x.o

    def statement(s, p, x, i, j, k, o, share, t, digest): return (p.pid, p.toss, x.content, k, i, j, o, share, t, digest)
    def prefix(s, said, d0): return H("matrix", said if s.forms("G reads statement") else said[:1] + said[3:6], d0 if s.forms("G reads leaf") else 0)
    def read(s, row, prefix, d, m=None): return matrix(row, prefix, d if s.forms("G reads d") else 0, m)
    def coins(s, said, d, z, count): return below(2 * count, "coins", said, d, z if s.forms("coins read z") else 0).reshape(-1, 2)

    def test(s, p, k, j, call, prefix, u):
        """Steps 1 to 3, toward j. It gives y and e, the matrix and z."""
        row, a, call = p.row, cent(p.w[k, :DIM]), (call, (p.pid, s.name, k) if s.does("stream names call") else 0)
        for n in range(TRIES):
            r = rng(call, "trial", n * s.does("new trial"), j * s.does("own draws"))
            y, e = np.rint(r.standard_normal(row.m) * row.sigma).astype(I8), 1 if row.hash or not s.does("fair sign") else int(r.choice([-1, 1]))
            ye = np.concatenate([y, [e]])[:row.nd]
            G = s.read(row, prefix, (ye - u) % P)
            if keep(row, y, G @ a, e, rng(call, "coin", n, j).random(), s.does("rejection")):
                s.net.trials[p.pid, k, s.name, j] = n
                return ye % P, G, y + e * G @ a
            s.does("erased") or s.net.logs.setdefault((p.pid, k, s.name, j), []).append((ye - u) % P)
        raise Refused("trials")

    def places(s, p, b, j):
        if p.row.hash:
            return p.u[b], None
        (uk, mk), (u, m) = (s.net.held(s.name, j, y) for y in (p.mine[j][0], p.mine[j][1 + b]))
        return np.concatenate([uk, u]), np.concatenate([mk, m])

    def opening(s, p, x, k, j, o, share):
        row, b = p.row, k // p.row.K
        u, m = s.places(p, b, j)
        said = s.statement(p, x, s.name, j * (row.form == "pairwise"), k, o, share, p.t if row.hash else 0, p.tree[b] if row.hash else 0)
        d0 = (p.w[k] - u[row.n0:row.n1]) % P
        return u, m, said, d0

    def message(s, p, x, k, j, o, share, late, ye, G, z, off=(), more=()):
        """The message toward j on this witness. It gives the message and the polynomial of the check."""
        row, b, n = p.row, k // p.row.K, s.net
        u, m, said, d0 = s.opening(p, x, k, j, o, share)
        d1 = (np.concatenate([ye, late]) - u[row.n1:row.n2]) % P
        msg = dict(salt=p.salt[k], d0=d0, d1=d1, z=z, share=share)
        if row.hash:
            return dict(msg, tree=p.tree, proof=n.prove(s, p.tree[b], H(said, d0, d1, z if s.forms("coins read z") else 0))), None
        w, pts = np.concatenate([p.kd, p.w[k], ye, late]) % P, lift(np.arange(4))
        f = relation(row, s.public(p, x, s.name, k) | dict(more, G=G, z=z, o=o, share=share), (m[:row.n2, None] + scal(w, np.broadcast_to(pts, (row.n2, 4, 2)))) % P, pts, off)
        said += (j,)
        g = lin(NEWTON, kmul(f, s.coins(said, ((p.kd - u[:row.n0]) % P, d0, d1), z, len(f))[:, None]).sum(0) % P)
        if row.form == "shared":
            msg["masks"] = n.positions(s.name, j, [NM])[0]
        um, mm = n.held(s.name, j, msg["masks"]) if row.form == "shared" else (u[row.n2:], m[row.n2:])
        U = g[:DEG].copy()
        U[:-1] += pack(mm)
        U[1:] += um.reshape(-1, 2)
        msg |= dict(tree=p.trees[j][b], U=U % P)
        return dict(msg, tag=s.tag(p, s.name, j, "prove", msg, said)), g

    @step("pid", "b", "k", "scores")
    def prove(s, pid, b, k, scores):
        p, x, ks = s.block(pid, b, "scored", "used")
        s.does("wipe at end") or s.wipe(p, b)
        try:
            return s.call(p, x, ks, k, scores)
        finally:
            s.wipe(p, b)

    def call(s, p, x, ks, k, scores):
        i, row, call = s.name, p.row, s.fresh()
        s.must(k in ks, tuple(scores) == p.S, scores[i] == x.o.get(k), inside(row, sum(scores.values())))
        s.holds(p, k)
        x.k, x.list, x.share, out, kept = k, scores, s.link(p, p.w[k]), {}, None
        for j in p.to[:1] if row.hash else p.to:
            if kept is None or row.form == "pairwise" or not s.does("one test"):
                u, _, said, d0 = s.opening(p, x, k, j, x.o[k], x.share)
                kept = s.test(p, k, j, call, s.prefix(said, d0), u[row.n1:row.n1 + row.nd])
            out[j] = s.message(p, x, k, j, x.o[k], x.share, x.late[k], *kept, off=s.off())[0]
        x.at = "proved"
        return dict.fromkeys(p.to, out[p.to[0]]) if row.hash else out

    def off(s): return tuple(x for x in ("digits", "tie", "sign") if not s.forms(x))

    def verify(s, p, x, i, y, o):
        row, n, k, j = p.row, s.net, x.k, s.name
        b, z = k // row.K, y["z"]

        def own(rule, name, value):
            s.need(**{rule: name not in y})
            return y.get(name, value)
        s.must(set(y) <= {"salt", "d0", "d1", "z", "share", "tree", "d", "zr", "place", "rows"} | ({"proof", "t", "held", "digest"} if row.hash else {"U", "tag", "late"} | ({"masks"} if row.form == "shared" else set())))
        s.must(residues(y["d0"], row.n1 - row.n0), residues(y["d1"], row.n2 - row.n1), residues(y["share"], LINK), z.dtype == I8, z.ndim == 1, len(z) <= row.m)
        s.need(count_of_z=len(z) == row.m, width=bool((abs(z) < 2 ** 16).all()))
        s.need(bound=int((z.astype(object) ** 2).sum()) % 2 ** 40 <= bound(row))      # words of 40 bits, which hold each sum within the width
        if row.hash and i not in p.ts and s.keeps("kept t"):
            raise Refused("not held")
        t, place = own("kept t", "t", p.ts.get(i)) if row.hash else 0, p.B + k if row.hash else k % row.K
        s.must(H("root", y["tree"]) == (p.list[i][0] if row.hash else p.heard[i]["roots"][b]), y["tree"][place] == H("leaf", p.pid, i, j * (row.form == "pairwise"), k, y["salt"], y["d0"]))
        digest = own("block path", "digest", y["tree"][b]) if row.hash else 0
        said = s.statement(p, x, i, j * (row.form == "pairwise"), k, o, y["share"], t, digest)
        m = own("all equations", "rows", row.m if s.keeps("all equations") else len(z))      # under this rule, an entry of z that is missing reads as zero
        G = s.read(row, s.prefix(said, y["d0"]), own("d once", "d", y["d1"][:row.nd]), m)
        z = own("z once", "zr", z)
        pub = s.public(p, x, i, k) | dict(G=G, z=np.append(z, np.zeros(row.m, I8))[:m], o=o, share=y["share"], t=t)
        pub["place"] = own("place", "place", pub["place"])
        if row.hash:
            diff = np.concatenate([own("held", "held", np.zeros(row.n0, I8)), y["d0"], y["d1"]])
            good = n.holds((p.pid, i, b), digest, H(said, y["d0"], y["d1"], z if s.forms("coins read z") else 0), y["proof"], lambda u: plainly(row, pub, (u + diff) % P, s.off()))
            if row.ring and not good and not s.keeps("no name in ring"):
                n.named.add(i)
            return s.need(proof=good)
        h, said = p.heard[i], said + (j,)
        s.must(y["tag"] == s.tag(p, i, j, "prove", {a: v for a, v in y.items() if a != "tag"}, said), residues(y["U"], len(y["U"]), 2))
        keys, delta = np.concatenate([h["keys"][0], h["keys"][1 + b]]), n.delta[i, j]
        if own("no late names", "late", None):
            keys[row.n1:row.n1 + row.nd] = n.keys(i, j, y["late"])
        km = n.keys(i, j, y["masks"]) if row.form == "shared" else keys[row.n2:]
        s.need(count_of_U=len(y["U"]) == DEG, count_of_masks=len(km) == NM)
        d = np.concatenate([h["dk"], y["d0"], y["d1"]])
        f = relation(row, pub, (keys[:row.n2] + scal(d, np.broadcast_to(delta, (row.n2, 2))))[:, None] % P, delta[None], s.off())[:, 0]
        km, U = (km[:NM], y["U"][:DEG]) if s.keeps("end of sums") else (km, y["U"])
        total = kmul(f, s.coins(said, (h["dk"], y["d0"], y["d1"]), z, len(f))).sum(0) + at_point(pack(km), delta) - at_point(U, delta)
        s.need(equation=not (total % P).any())

    @step("pid", "b", "msgs", "pairs?", "g?", "mine?")
    def answer(s, pid, b, msgs, pairs=None, g=None, mine=None):
        p, x, ks = s.block(pid, b, "proved", "used")
        i, k, row = s.name, x.k, p.row
        s.must(list(msgs) == p.frm)
        s.need(quartet=g is None, own_share=mine is None)
        mine, g = x.share if mine is None else mine, k // row.link if g is None else g
        s.must(tuple(pairs or ()) == (p.S if row.ring else ()))
        if row.ring:      # rule V2
            s.must(pairs[i][0] == x.o[k], (pairs[i][1] == mine).all(), inside(row, sum(y[0] for y in pairs.values())), *(residues(y[1], LINK) for y in pairs.values()))
            if row.hash:
                msgs = {j: dict(y, share=pairs[j][1]) if s.keeps("listed share") else y for j, y in msgs.items()}
            else:
                s.must(*((pairs[j][1] == y["share"]).all() for j, y in msgs.items()))
        scores, shares = ({j: y[0] for j, y in pairs.items()}, [y[1] for y in pairs.values()]) if row.ring else (x.list, [y["share"] for y in msgs.values()] + [mine])
        for j, y in msgs.items():
            s.verify(p, x, j, y, scores[j])
        if row.form == "own":
            s.must(*((y["share"] == p.links[j][k]).all() for j, y in msgs.items()))
        else:
            s.must(not ((sum(shares) - p.links[g]) % P).any())
        s.corrupt or s.net.answers.append(NS(i=i, p=p, k=k, x=x, label=H(x.content, k, (p.toss, p.links, pairs) if row.ring and s.keeps("label of ring") else 0)))
        return True
