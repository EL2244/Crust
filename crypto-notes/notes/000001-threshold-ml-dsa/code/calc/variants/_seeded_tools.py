"""What a lying coordinator computes from its view, for the plays of stateless_seeded_inputs.py."""
from _seeded_lead import *


def solved(A, y):
    """The unknowns that A x = y fixes modulo q, as a dict. y may have several columns."""
    T, n, row, piv = np.concatenate([A, y], 1) % Q, A.shape[1], 0, []
    for k in range(n):
        hit = np.flatnonzero(T[row:, k])
        if not len(hit):
            continue
        T[[row, row + hit[0]]] = T[[row + hit[0], row]]
        T[row] = T[row] * pow(int(T[row, k]), -1, Q) % Q
        f = T[:, k].copy()
        f[row] = 0
        T = (T - f[:, None] * T[row]) % Q
        piv.append(k)
        row += 1
        if row == len(T):
            break
    return {k: T[r, n:] for r, k in enumerate(piv) if np.count_nonzero(T[r, :n]) == 1}


def true(n, upto=30, **kw):
    r = Run(n, **kw)
    assert r.to(upto), n.refused
    return r


def squares(r, k=5): return r.vals[k][r.n.p.trits:]
def root_of(g, g2, d): return (g - g2 + d * d) % Q * inv(2 * d % Q) % Q      # a from a^2, (a - d)^2 and d


def key_from(r, a, sq=5, tests=11):
    """s1 from the inputs for bits and a true run up to psi."""
    p, g = r.n.p, squares(r, sq)
    keep = np.flatnonzero(g)[:p.nb]
    bit = (1 + a[:p.bits][keep] * inv(roots()[g[keep]].astype(np.int64))) % Q * HALF % Q
    slot = bit[:23 * p.ns].reshape(-1, 23)[np.flatnonzero((r.vals[tests] != 0) & ~residue(r.vals[tests]))[:p.nl]]
    _, _, c, v = r.public()
    return r.n.falls(p.undo(c, (v[:p.nl] - number(slot)) * pow(8, -1, Q) % Q))


def two_challenges(r, s):
    """s1 from psi under two challenges on one nonce."""
    (_, _, c, v), (_, _, d, w), p = r.public(), s.public(), r.n.p
    return v is not None and w is not None and (c != d).any() and r.n.falls(p.undo(c - d, (v - w)[:p.nl] * pow(8, -1, Q) % Q))


def mine(r, k):
    """The states of the corrupt parties after round k of the run r."""
    return {c: next(st for (_, V), st in r.P[c].mem.items() if V == r.cook[k + 1][c][1]) for c in r.n.C}


def seen(r): return {B: x for st in mine(r, 1).values() for B, x in st["streams"].items()}      # the streams of the seeds that the cheaters hold


def from_points(r, pts, known=None):
    """The inputs from 2f + 1 points of each sharing of degree 2f less one of degree f, where one seed is hidden."""
    known = known or seen(r)
    B0, xs = next(B for B in COVER if B not in known), tuple(pts)
    top = mix([pow(int(np.prod([x - y for y in xs if y != x])), -1, Q) for x in xs], pts.values())
    lead = lambda B: pow(int(np.prod(B)), -1, Q)
    return ((top - sum(x * lead(B) % Q for B, x in known.items())) * int(np.prod(B0)) + sum(known.values())) % Q


def judge(r, level):
    """The true values of a level, from the states of all parties. Only the judge of a play reads these."""
    k = R_["open", level]
    st = {j: next(s for (_, V), s in r.P[j].mem.items() if V == r.cook[k + 1][j][1]) for j in ALL}
    return at({j: st[j][level] for j in ALL[:F + 1]}, 0)


def extract(n, P0, count): return np.stack([mix([pow(i, g, Q) for i in ALL], [P0[i] for i in ALL]) for g in range(N - F)], 1).ravel()[:count]
def swap(b, kind, i, body, tag=None): return dict(b, lists=dict(b["lists"], **{kind: [(x, body, t if tag is None else tag) if x == i else (x, y, t) for x, y, t in b["lists"][kind]]}))
def pt(a, k): return np.split(a["C"]["body"], 2)["WQ".index(k)]      # the point of W or Q in an answer
def e_(n): return np.eye(n.p.e, dtype=np.int64)


def redeal(r, k, salt, kind="mask", c=None, poly=None):
    """A fork in which a corrupt dealer deals again in round k under a new header. Unless poly gives other shifts, it moves the masking values at one receiver of a correction, so its points fit no polynomial of the right degree."""
    c = c or r.n.C[0]
    o, x = r.fork(k - 1), r.P[c]
    fix = x.fixers(dict(say=r.say), c, kind)
    n = x.rows(PLAN[k - 1][1]) if kind == "mask" else r.n.p.e
    x.lie = {(k - 1, kind): poly or (lambda j: np.append(zeros(n), vals(b"", r.n.p.e, salt, j)) * (j == x.takers(dict(say=r.say), c, kind)[0]))}
    ok = o.step()
    return o if ok else None


class Dealt:
    """Equations on the points of honest dealers, from points of the test of the dealing of round k."""

    def __init__(d, r, k, kind="mask"):
        d.r, d.k, d.kind, d.var, d.rows = r, k, kind, {}, []
        d.n, d.V = r.P[1].rows(PLAN[k - 1][1]) if kind == "mask" else r.n.p.e, mine(r, k - 1)[r.n.C[0]]["V"]

    def one(d, run, j, back): return run.P[j].ask(kid=run.key["kid"], ctx=run.ctx, msg=run.msg, a=run.a, start=run.cook[d.k][j][1], rounds=[back], cookie=None, rejections={}, say=run.say)
    def stream(d, i, j): return d.r.P[i].draw(d.r.ctxof(i), i, j, d.V, d.kind, d.n)

    def hear(d, run, j, back, own=0):
        """Asks j for its point on another list. Its points are streams, which are the unknowns, plus corrections. own names the polynomial that j itself deals."""
        o, n, key = d.one(run, j, back), d.r.n, "T" if d.kind == "mask" else "C"
        if not o or key not in o:
            return False
        c = n.C[0]
        V = d.one(run, c, dict(run.back[c][d.k - 1], lists=back["lists"]))["cookie"][1]
        theta, gam = next(st for (_, v), st in n.P[c].mem.items() if v == V)["coins", d.kind]
        y, row = o[key]["body"][:n.p.e], {}
        for i in gam:
            first = powers(gam[i], d.n) if d.kind == "mask" else kmul(gam[i], e_(n))
            co = np.concatenate([kmul(theta[i - 1], first), kmul(theta[i - 1], e_(n)) * ("masking " + d.kind not in n.drop)])      # e values for each unknown
            known = (back["corr"].get(i, (0, 0, {}))[2].get(d.kind, 0) + (d.stream(i, j) if i in n.C else zeros(len(co)))) % Q
            y = (y - (co * known[:, None] % Q).sum(0)) % Q
            if i not in n.C:
                row.update({d.var.setdefault((i, j, own if i == j else 0, t), len(d.var)): co[t] for t in range(len(co))})
        d.rows.append((row, y))
        return True

    def points(d):
        """For each dealer, the points of its rows in the run r that the view gives."""
        e, n = d.r.n.p.e, d.r.n
        A = zeros(e * len(d.rows), len(d.var))
        for q, (row, _) in enumerate(d.rows):
            for v, co in row.items():
                A[e * q:e * q + e, v] = co
        got, out = solved(A, np.concatenate([y for _, y in d.rows])[:, None]) if d.rows else {}, {}
        for i in ALL:
            out[i] = {c: st["pts", d.kind][i][:d.n] for c, st in mine(d.r, d.k).items()}
            for j in n.good:
                idx, cor = [d.var.get((i, j, 0, t)) for t in range(d.n)], d.r.cor(d.k, i, j, d.kind, d.n)
                if i in n.C or all(v in got for v in idx):
                    out[i][j] = ((d.stream(i, j)[:d.n] if i in n.C else np.array([got[v][0] for v in idx])) + cor[:d.n]) % Q
        return out

    def masks(d):
        P = d.points()
        return extract(d.r.n, {i: at(dict(list(x.items())[:F + 1]), 0) for i, x in P.items()}, counts(d.r.n.p, PLAN[d.k - 1][1])[0]) if all(len(x) > F for x in P.values()) else None

    def shown(d):
        """The key at the moves, the true values of a later level, or the zero of a check."""
        if d.kind == "zero":
            P = {i: dict(list({0: zeros(d.n), **x}.items())[:2 * F + 1]) for i, x in d.points().items()}
            h = d.r.n.good[0]
            Z = next(st for (_, V), st in d.r.P[h].mem.items() if V == d.r.cook[d.k + 1][h][1])["Z"]
            return all(len(x) > 2 * F for x in P.values()) and np.array_equal(sum(at(x, h) for x in P.values()) % Q, Z)
        m = d.masks()
        if m is None:
            return False
        v = (m + d.r.vals[d.k + 1][:len(m)]) % Q
        return key_from(d.r, v) if d.k == 1 else np.array_equal(v, judge(d.r, PLAN[d.k - 1][1]))
