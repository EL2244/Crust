"""A lying coordinator and what it computes from its view, for the plays of stateless_gyre_inputs.py."""
from _stateless_gyre_lead import *


class Run:
    """One attempt. back[j] is the transcript of party j. Steps count from 1: rounds at 1, 2, 4 and 6 to 11, checks at 3, 5 and 12, openings at 13 and 14."""

    def __init__(r, n, msg=M, a=0, ctx=b"", say=None, key=None):
        r.n, r.msg, r.a, r.ctx, r.say, r.key, r.c = n, msg, a, ctx, say or {}, key or n.key, n.C[0]
        r.back, r.known, r.cook, r.pts, r.vecs, r.rej, r.force = {j: [] for j in n.all}, {}, {}, {}, {}, {}, {}

    @property
    def at(r): return len(r.back[r.c])

    def fork(r, k, **kw):
        """A copy that is rewound to the end of step k."""
        o = copy.copy(r)
        o.back, o.known = {j: x[:k] for j, x in r.back.items()}, {}
        o.cook, o.pts, o.vecs = ({q: x for q, x in d.items() if q <= k} for d in (r.cook, r.pts, r.vecs))
        o.__dict__.update(kw)
        return o

    def ask(r, j, *do, **kw):
        k, V = r.known.get(j, (0, None))
        req = dict(kd=r.key["kd"], ctx=r.ctx, msg=r.msg, a=r.a, lead=r.c, start=(k, V) if k else None, rounds=r.back[j][k:], cookie=None, rejections=r.rej.get(j, {}), do=do, say=r.say) | r.force.get(j, {}) | kw
        o = r.n.P[j].ask(**req)
        if o and "cookie" in o:
            r.known[j] = o["cookie"][:2]
            r.cook.setdefault(o["cookie"][0], {})[j] = o["cookie"]
            r.force = {i: x for i, x in r.force.items() if i != j}
        return o

    def ctx_(r, c=None): return r.n.P[c or r.c].setting(r.key["kd"], r.ctx, r.msg, r.say)
    def state(r, c=None, j=None): return r.n.P[c or r.c].replay(r.ctx_(c), r.a, None, r.back[j or c or r.c], None)      # what a corrupt party forms on the transcript of j
    def put(r, b): r.back = {j: x + [b(j) if callable(b) else b] for j, x in r.back.items()}; return True
    def o(r, k): return r.back[r.c][k - 1]["o"]
    def sizes(r): return [(x["wide"], len(x["o"])) for x in r.state()["phase"]]

    def calm(r, who=None):
        W, base = [], 0
        for wide, n in r.sizes():
            W, base = W + windows(who or r.n.all, wide, n, r.n.d, base), base + n
        return W

    def round(r, values=None):
        wide, n = (lambda m, b, pl: (m + b, m + b + pl))(*shape(r.n.p, r.state()["plan"][0][1]))
        ans = {j: o["points"] for j in r.n.all for o in [r.ask(j, "points", np.arange(n))] if o and "points" in o}
        r.pts[r.at + 1] = ans
        if len(ans) <= 2 * r.n.d:
            return False
        o = through(ans, windows(list(ans)[:2 * r.n.d + 1], wide, n, r.n.d), n)
        return r.put(dict(o=values(o) if values else o))

    def gap(r, W):
        """The weighted sum of what the replies differ by from the points."""
        st = r.state()
        ks = range(r.at - len(st["phase"]) + 1, r.at + 1)
        o, pts = np.concatenate([r.o(k) for k in ks]), {j: np.concatenate([r.pts[k][j] for k in ks]) for j in provers(W)}
        return (r.n.P[r.c].lists(r.ctx_(), st, W) * ((o - through(pts, W, len(o))) % Q)[:, None] % Q).sum(0) % Q

    def own(r, W, lie, c=None):
        """A proof of a corrupt party, with its tags."""
        x, C, st = r.n.P[c or r.c], r.ctx_(c), r.state(c)
        proof = lie if isinstance(lie, tuple) else x.prove(C, st, W, x.lists(C, st, W), lie)
        return dict(proof=proof, tags=x.tags(C, "proof", st["V"], x.form("tag lists", W), proof))

    def proofs(r, W): return {h: r.ask(h, "prove", W, True) for h in provers(W)}
    def ends(r, j, W, pr, sigs={}): return r.ask(j, "ends", W, [(h, *pr[h]["proof"]) for h in sorted(pr)], {h: pr[h]["tags"].get(j) for h in pr}, sigs)
    def retag(r, W, pr, v): x = r.n.P[r.c]; return v, x.tags(r.ctx_(), "ends", r.state()["V"], W, x.form("ends proofs", [(h, *pr[h]["proof"]) for h in sorted(pr)]), v)

    def check(r, W=None, proofs=None, give=None, skip=False):
        """give(j, W, pr, got) is what party j is shown as ends."""
        if skip:
            return r.put(None)
        W = W or r.calm()
        pr = r.proofs(W)
        if not all(x and "proof" in x for x in pr.values()):
            return False
        pr.update(proofs(W) if proofs else {})
        got = {j: (o["ends"], o["tags"]) for j in r.n.all for o in [r.ends(j, W, pr)] if o and "ends" in o}
        shown = lambda j: (give(j, W, pr, got) if give and j in got else got).items()
        return r.put(lambda j: dict(W=W, proofs=[(h, *pr[h]["proof"]) for h in sorted(pr)], ends={i: (v, t.get(j)) for i, (v, t) in shown(j) if i != j}))

    def open(r, give=None):
        """give(j, got) is the pair of vectors and tags that party j is shown."""
        got = {j: o for j in r.n.all for o in [r.ask(j, "open")] if o and "vec" in o}
        r.vecs[r.at + 1] = got
        if len(got) <= r.n.d:
            return False

        def entry(j):
            vecs, tags = give(j, got) if give and j in got else ({i: got[i]["vec"] for i in [i for i in got if i != j][:r.n.d]}, {i: x["tags"].get(j) for i, x in got.items() if i != j})
            return dict(v=at(({j: got[j]["vec"]} if j in got else {i: x["vec"] for i, x in list(got.items())[:r.n.d + 1]}) | vecs, 0), vecs=vecs, tags=tags)
        return r.put(entry)

    def to(r, k, lies={}):
        while r.at < k:
            kind = r.state()["plan"][0][0]
            if kind == "end" or not getattr(r, kind)(**lies.get(r.at + 1, {})):
                return False
        return True

    def end(r, lies={}):
        """Runs to the end. Gives "rejected", a signature or None."""
        r.to(20, lies)
        r.last = {j: r.ask(j, "end") for j in r.n.all} if r.state()["plan"][0] == ("end",) else {}
        if r.last and all(r.last[j] and "rejected" in r.last[j] for j in r.n.good):
            return "rejected"
        m, st, c = {j: x["m"] for j, x in r.last.items() if x and "m" in x}, r.state(), r.ctx_()
        if len(m) > r.n.d:
            return r.n.p.sign(c["rho"], c["t"], challenge(c["mu"], st["w1"]), st["w1"], st["psi"], at(dict(list(m.items())[:r.n.d + 1]), 0), r.n.p.off)


def true(n, upto, **kw):
    r = Run(n, **kw)
    return r if r.to(upto) else None


def live(n, upto, **kw): return next(r for a in range(30) for r in [true(n, upto, a=a, **kw)] if r)      # the first attempt that is not void
def shares(n): return {c: n.P[c].disk[n.key["kd"]][0]["s1"] for c in n.C}
def eighth(n, c, y): return n.p.undo(c, y[:n.p.nl] * pow(8, -1, Q) % Q)


def two_challenges(r, s):
    """The key from points of psi under two challenges on one nonce. r is a true run up to step 14, and s another one up to step 13."""
    n, pts = r.n, shares(r.n)
    for j in n.good:
        o, c, d = s.ask(j, "open"), r.state(j=j)["c"], s.state(j=j).get("c")
        if o and "vec" in o and len(o["vec"]) == n.p.nl + n.p.nk and (c != d).any():
            pts[j] = eighth(n, c - d, r.vecs[14][j]["vec"] - o["vec"])
    return len(pts) > n.d and n.falls(at(dict(list(pts.items())[:n.d + 1]), 0))


def key_from(r, a):
    """The key from the inputs for the bits of the first pool and a true run up to step 14."""
    p, st = r.n.p, r.state()
    g = r.o(1)[p.trits:][:23 * p.sy]
    bit = (1 + a * inv(roots()[g].astype(np.int64))) % Q * HALF % Q
    return r.n.falls(eighth(r.n, st["c"], st["psi"] - number(bit.reshape(-1, 23)[st["ky"]])))


def signs(r):
    """For each input of a bit, its two candidates at 0, and a function that gives a candidate's point at an honest party."""
    g, mine = roots()[r.o(1)[r.n.p.trits:]].astype(np.int64), {c: r.state(c)["a"] for c in r.n.C}
    return np.stack([g, Q - g], 1), lambda s, v, h: int(at({0: np.int64(v)} | {c: x[s] for c, x in mine.items()}, h))


def pick(pairs, test):
    """The one tuple of candidates that passes the test, or None."""
    hit = [x for x in pairs if test(*x)]
    return hit[0] if len(hit) == 1 else None


def few(r, hs, *idx):
    """A list in which the parties hs lie only in the windows of these squares."""
    n, W, base = r.n, [], 0
    rest, idx = [j for j in n.all if j not in hs], np.array(idx) + n.p.trits
    W = [(w, np.setdiff1d(i, idx)) for w, i in r.calm(rest[:2 * n.d + 1])]
    return [(w, i) for w, i in W if len(i)] + [(tuple(sorted(list(hs) + rest[:2 * n.d + 1 - len(hs)])), idx)]


def solved(A, y, k):
    """Unknown k of A x = y modulo q, if the system fixes it."""
    T, row = np.concatenate([A, y[:, None]], 1) % Q, 0
    for q in [i for i in range(A.shape[1]) if i != k] + [k]:
        hit = np.flatnonzero(T[row:, q])
        if len(hit):
            T[[row, row + hit[0]]] = T[[row + hit[0], row]]
            T[row] = T[row] * pow(int(T[row, q]), -1, Q) % Q
            T[row + 1:] = (T[row + 1:] - T[row + 1:, q:q + 1] * T[row]) % Q
            if q == k:
                return int(T[row, -1])
            row += 1
            if row == len(T):
                return None


def judge(r, k, what):
    """A true value, from the states of all parties after step k. Only the judge of a play reads it."""
    V = r.fork(k).state()["V"]
    st = {j: next(s for (_, q, v), s in r.n.P[j].mem.items() if (q, v) == (k, V)) for j in r.n.all[:r.n.d + 1]}
    return at({j: what(s) for j, s in st.items()}, 0)
