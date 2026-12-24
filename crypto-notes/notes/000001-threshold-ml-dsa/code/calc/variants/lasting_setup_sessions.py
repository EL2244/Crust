#!/usr/bin/env python3
"""What a session gives on a store that the set-up left with an error (proofs/glaze-lasting-pool-setup.md, section 6), at the constants of the late form at degree 256.
Run: python3 lasting_setup_sessions.py   (from code/calc/variants; needs numpy and numba; under ten minutes, 2 GB)

1. An offset in a committed share of sk. lasting_setup_toy.py stores any offset where the sum of step 10 or the dual word is dropped. Party 0 is honest, and 16 cheaters follow the steps of the session
   on their committed shares, under all tests of party 0. They read their own stores and the messages of party 0, and only the judge reads its state.
   The sample misses by e = <a, xi>. Q is 1 modulo 512, so X^256 + 1 has 64 factors X^4 - eta. If xi is the cofactor of one of them, 64 coefficients of e times the phase are known multiples
   of one residue, which their top bits fix by a lattice of dimension 64. Then 32 samples give sk modulo this factor, and a second lattice of dimension 64 gives its entries.
2. An error in the shares of tr, which no test of the late form reads. All 17 signers follow the steps, and the judge counts the slots at which the decoded square is false.
Real: steps 0 to 6 of proofs/glaze-lasting-pool.md on _lasting_full.py, with rows, column tests, K2, K3, K4 and Decode. Ideal: the store is dealt with its error, and digits have 3 bits in place of 11.
All slots are hidden. So the plays read only the four bits of a product share that lie above its class modulo P.
"""
import copy
from math import log2

from numba import njit

from _inputs_kit import Net
from _lasting_full import *

T, N, R, M = 17, 25, 4, 64  # signers; parties; the degree of a factor; multiples of one residue
F = Form("late 256")
Q, DEG, RANK, CUT, ring = F.Q, F.deg, F.rank, F.t, F.ring
PSI = next(y for y in (pow(a, (Q - 1) // (2 * DEG), Q) for a in range(2, 99)) if pow(y, DEG, Q) == Q - 1)  # a root of X^256 + 1
ETA = pow(PSI, R, Q)
ROOTS = [pow(PSI, 1 + 2 * M * k, Q) for k in range(R)]  # the roots of X^4 - ETA
COFACTOR = obj(pow(ETA, M - 1 - i // R, Q) * (i % R == 0) for i in range(DEG))


def times(x, y): return ring.back(ring.mul(ring.to(F.cut(x % Q)), ring.to(F.cut(y % Q))), Q).reshape(-1)
def inner(a, x): return ring.back(ring.add(ring.mul(a, x[:, None, :RANK]), 2), Q).reshape(-1)
def quad(p, x): return ring.back(ring.add(ring.mul(F.squares(p.disk.name, p.sid, p.n), x[:, None, RANK:]), 2), Q).reshape(-1)
def placed(x, at): return np.concatenate([obj([0] * at), x, obj([0] * (len(DISK.co[0]) - at - len(x)))])


def moved(by):
    """The store in which the share of party j, with the rows that commit to it, has moved by the vector by[j]."""
    def share(j):
        x = copy.copy(DISK)
        x.co = [DISK.co[0] + by[j]] + DISK.co[1:] if j in by else None
        return Disk.share(x, j) if j in by else DISK.share(j)
    out = copy.copy(DISK)
    out.share = functools.cache(share)
    return out


class Session:
    """Steps 0 to 6. Cheaters pad and commit toward the honest parties only."""

    def __init__(x, disk, S, samples, seed, bad=()):
        F.memo.clear()
        x.net = Net(seed)
        x.net.room, x.p, x.good = {}, {i: Engine(x.net, i, disk) for i in S}, [i for i in S if i not in bad]
        for i, p in x.p.items():
            p.task, p.n, p.G, p.opened, p.corrupt = ("late", samples), samples * DEG, 1, [], i in bad
        nonces = {i: p.start(S=S, task=p.task) for i, p in x.p.items()}
        for i in bad:
            x.p[i].o = x.good
        x.up = {i: p.upload(nonces=nonces) for i, p in x.p.items()}

    def products(x):
        """The product shares of the honest parties, or None."""
        def each(name, msg, who=x.p):
            out = {i: getattr(x.p[i], name)(**msg(i)) for i in who}
            return None if any(v is None for v in out.values()) else out
        echo = lambda out: lambda i: dict(got={j: (o[0], o[1], o[2].get(i)) for j, o in out.items()})
        out = each("toss1", lambda i: dict(ct=sum(u["ct"] for u in x.up.values()), cm={j: u["cm"] for j, u in x.up.items()}, hand={j: u["hand"][i] for j, u in x.up.items() if i in u["hand"]}, more=None))
        out = out and each("project", echo(out))
        out = out and each("toss2", lambda i: dict(z=sum(out.values())))
        out = out and each("early", echo(out))
        return out and each("multiply", lambda i: dict(hand={j: m[i] for j, m in out.items() if j != i}), x.good)

    def why(x): return x.net.refused[-1][2] + (", with a mark" if any(p.marks for p in x.p.values()) else ", with no mark")


@njit
def lll(b):
    """The transformation that reduces the rows, in double precision."""
    n = b.shape[0]
    u, mu, r, c, k = np.eye(n), np.zeros((n, n)), np.zeros(n), np.zeros(n), 1
    c[0] = b[0] @ b[0]
    while k < n:
        again = True
        while again:
            again = False
            for j in range(k):
                r[j] = b[k] @ b[j] - mu[j, :j] @ r[:j]
                mu[k, j] = r[j] / c[j]
            for j in range(k - 1, -1, -1):
                if abs(mu[k, j]) > 0.51:
                    x, again = np.rint(mu[k, j]), True
                    b[k] -= x * b[j]
                    u[k] -= x * u[j]
                    mu[k, :j] -= x * mu[j, :j]
                    mu[k, j] -= x
        c[k] = b[k] @ b[k] - mu[k, :k] @ r[:k]
        if c[k] + mu[k, k - 1] ** 2 * c[k - 1] < 0.99 * c[k - 1]:
            for a in (b, u):
                t = a[k].copy()
                a[k] = a[k - 1]
                a[k - 1] = t
            k = max(k - 1, 1)
            c[0] = b[0] @ b[0]
        else:
            k += 1
    return u


@njit
def search(r, y, bound):
    """Integers c such that y - r c is short: the squares of its last k entries sum to at most bound[k], for each k. r is upper triangular. The first hit, or an empty list."""
    n = len(y)
    c, mid, far, part, i = np.zeros(n), np.zeros(n), np.zeros(n), np.zeros(n + 1), n - 1
    mid[i] = y[i] / r[i, i]
    c[i] = np.rint(mid[i])
    while True:
        d = part[i + 1] + ((c[i] - mid[i]) * r[i, i]) ** 2
        if d <= bound[n - i]:
            if i == 0:
                return c
            part[i] = d
            i -= 1
            s = y[i]
            for j in range(i + 1, n):
                s -= r[i, j] * c[j]
            mid[i], far[i] = s / r[i, i], 0
            c[i] = np.rint(mid[i])
        else:
            i += 1
            if i == n:
                return c[:0]
            far[i] += 1
            side = 1.0 if mid[i] >= np.rint(mid[i]) else -1.0
            c[i] = np.rint(mid[i]) + side * ((far[i] + 1) // 2) * (1 if far[i] % 2 else -1)


def lattices():
    """Reduced bases of the vectors (v / ETA^k modulo Q, k < 64), and of the integer vectors z with sum z_k / ETA^k = 0 modulo Q. The weight of the first entry falls in steps, so that doubles serve."""
    B = np.zeros((M, M), object)
    B[range(M - 1), range(1, M)] = Q
    B[-1] = [pow(ETA, -k, Q) for k in range(M)]
    for up in range(130, -1, -10):
        B = np.array([obj(row) for row in lll(np.array([[(int(v) << up * (j == 0)) / Q for j, v in enumerate(row)] for row in B]))]).dot(B)
    dual = np.array([obj(row) for row in np.rint(np.linalg.inv((B / Q).astype(float)).T)])
    assert (dual.dot(B.T) == Q * np.eye(M, dtype=int).astype(object)).all()
    Z = dual[::-1].astype(float)
    return B, dual, lll(Z.copy()) @ Z


def turned(t, turn): return np.concatenate([t[turn:], -t[:turn]])


def nearest(basis, t, width, test):
    """A lattice vector near t, as coefficients and a turn. A turn of the entries keeps both lattices, so a search that misses is made again on the turned target."""
    q, r = np.linalg.qr(basis.T)
    k = np.arange(M + 1)
    for turn in range(M):
        c = search(np.ascontiguousarray(r), turned(t, turn) @ q, width**2 * (k + 2 * np.sqrt(k) + 2))
        if len(c) and test(turned(t, turn) - c @ basis):
            return c, turn


def residue_of(t):
    """t lies near (v / ETA^k modulo Q) / Q. It gives v, or None."""
    got = nearest((WIDE / Q).astype(float), t, 0.022, lambda rest: True)
    return got and obj(got[0]).dot(WIDE[:, 0]) * pow(ETA, got[1], Q) % Q


def entries(s):
    """The vector x on -1, 0 and 1 with sum x_q ETA^q = s modulo Q, or None."""
    s = s * pow(ETA, 1 - M, Q) % Q
    t = -obj((2 * s * b + Q) // (2 * Q) for b in WIDE[:, 0]).dot(DUAL)
    t[0] += s
    t = t.astype(float)
    got = nearest(SMALL, t, 0.72, lambda rest: abs(rest).max() <= 1)
    return got and -turned(turned(t, got[1]) - got[0] @ SMALL, M - got[1])[::-1]


def solve(A, b):
    rows = [list(a) + [y] for a, y in zip(A, b)]
    for c in range(len(rows)):
        inv = pow(int(rows[c][c]), -1, Q)
        rows[c] = [v * inv % Q for v in rows[c]]
        rows = [r if r is rows[c] else [(v - r[c] * w) % Q for v, w in zip(r, rows[c])] for r in rows]
    return obj(r[-1] for r in rows)


def values(x): return x.reshape(-1, x.shape[-1]).dot(np.array([[pow(z, i, Q) for z in ROOTS] for i in range(x.shape[-1])], object)) % Q


def offset(xi, samples, seed, stored=True):
    """The cheaters have committed to their shares plus xi times a polynomial that is 1 at 0 and 0 at the nine honest points. With stored false the store is true, and party 1 adds <a, xi> to its samples.
    It gives the session, e, the sample of party 0 less its pad, and what the product share of party 0 holds beside known terms, over Q."""
    S = list(range(T))
    bump = lambda j: (lambda a, b: a * pow(b, -1, Q))(*lag([0, 1] + list(range(T + 1, N + 1)), j + 1)[0])
    x = Session(moved({j: placed(xi * bump(j) % Q, 0) for j in S[1:]}) if stored else DISK, S, samples, seed, S[1:])
    one, bad = x.p[1], [x.p[j] for j in S[1:]]
    e = inner(one.a, ring.to(F.cut(placed(xi % Q, 0)[:F.nx])))
    if not stored:
        x.up[1]["ct"] = (one.ct + e) % Q >> CUT
    got = x.products()
    if got is None:
        return x.why()
    delta, true = (e + sum(p.ph for p in bad)) % Q, inner(one.a, JOINT)
    known = times(delta, delta) - quad(one, JOINT) + 2 * times(one.sum, true) - sum(p.zs(p.n, "product", p.dg) for p in bad)
    return x, e, ((x.up[0]["ct"] << CUT) + (1 << CUT - 1) + sum(p.pad for p in bad)) % Q, (cen((P * got[0] * Q >> bt(T)) - known, Q) / Q).astype(float)


def key_from(x, bare, seen):
    """sk modulo X^4 - ETA, as 32 times 4 residues, or None."""
    v = [residue_of(row) for row in seen.reshape(-1, M, R).transpose(0, 2, 1).reshape(-1, M)]
    if None in v:
        return None
    a = values(F.res(x.p[1].n * RANK, "vec", DISK.name, x.p[1].sid).reshape(-1, DEG)).reshape(-1, RANK, R)
    both = values(obj(v).reshape(-1, R) * pow(2 * pow(ETA, M - 1, Q), -1, Q) % Q)  # the first entry of a times the phase
    phase = np.array([[b * pow(int(c), -1, Q) % Q for b, c in zip(u, w)] for u, w in zip(both, a[:, 0])], object)
    at = np.array([solve(a[:, :, k], (values(F.cut(bare)) - phase)[:, k]) for k in range(R)], object).T + values(F.cut(OTHERS))
    return at.dot(np.array([[pow(z, -i, Q) * pow(R, -1, Q) % Q for i in range(R)] for z in ROOTS], object)) % Q


def false_slots(by, S, seed, mend=False):
    """One sample. by holds the errors in the shares of tr. With mend, one who knows them takes their weighted sum out of the sum of product shares."""
    x = Session(moved(by), S, 1, seed)
    got = list(x.products().values())
    if mend:
        error = quad(x.p[S[0]], ring.to(F.cut(sum(F.weight(S, j) * by[j] for j in S if j in by) % Q)))
        got.append(-((error * pow(P, -1, Q) % Q << bt(T)) // Q))
        got[0] = got[0] + got.pop()
    return int(sum((decode(F, got)[0] + sum(p.sq for p in x.p.values()) - sum(p.sh for p in x.p.values()) ** 2) % P != 0))


DISK = Disk(F, Net(1), T, N)
SUM = sum(F.weight(list(range(T)), j) * ring.back(DISK.share(j)[0], Q) for j in range(1, T)) % Q  # the true shares of the 16 cheaters, under their weights
JOINT, OTHERS = ring.to(SUM), SUM[:RANK].reshape(-1)
WIDE, DUAL, SMALL = lattices()


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    size = lambda v: log2(cen(v % Q, Q).astype(float).std())
    why = offset(COFACTOR, 1, 2, False)
    check("control, a true store and samples that move by <a, xi>: refused at %s" % why, why == "K4, with no mark")
    for name, xi in (("an offset of 1 in one entry", obj([1])), ("an offset by the cofactor", COFACTOR)):
        x, e, bare, seen = offset(xi, RANK, 3)
        true = (cen(times(2 * e, x.p[0].ph), Q) / Q).astype(float)
        near_ = int(sum(abs((seen - true + 0.5) % 1 - 0.5) < 1 / 16))
        check("%s: 32 samples pass K3 and K4 with no mark; the deviation of the true noise is 2^%.0f, that of the honest phase 2^%.0f; the product share gives 2 e ph / Q within 1/16 at %d of %d coefficients"
              % (name, size(e), size(x.p[0].ph), near_, len(seen)), near_ == len(seen) and not x.p[0].marks)
        if len(xi) == 1:
            found = sum(residue_of(row) is not None for row in seen.reshape(-1, M, R).transpose(0, 2, 1).reshape(-1, M)[:16])
            check("control, the search of the next lines gives no false hit: on the offset of 1, where e is dense and lies in no ideal, it fixes %d of 16 residues" % found, found == 0)
            continue
        low = key_from(x, bare, seen)
        want = F.cut(DISK.sk).reshape(RANK, M, R).transpose(0, 2, 1).dot(obj(pow(ETA, q, Q) for q in range(M))) % Q
        check("the cofactor: this one session gives sk modulo X^4 - eta, 128 exact equations", low is not None and (low == want).all())
        found = [entries(s) for s in low.reshape(-1)]
        key = None if any(v is None for v in found) else np.array(found).reshape(RANK, R, M).transpose(0, 2, 1).reshape(-1)
        check("the cofactor: each equation fixes 64 entries, which gives all 8,192 entries of sk", key is not None and (key == DISK.sk).all())
    rng, first, dealer = np.random.default_rng(5), list(range(T)), T - 1
    error = lambda size: placed(obj([int.from_bytes(rng.bytes(size), "little")]), F.nx + 9)
    same, apart = dict.fromkeys(first, error(5)), {(dealer - u) % N: error(16) for u in range(1, N - T + 1)}
    lacks = first[:-1] + [T]
    for text, got, want in (("control, a true store: %d of 256 slots are false", false_slots({}, first, 6), 0),
                            ("limit, one error of the coordinator in o, so in all shares of tr: %d of 256 slots are false", false_slots(same, first, 7), DEG),
                            ("limit, the same where the coordinator takes its error out before Decode: %d", false_slots(same, first, 7, True), 0),
                            ("limit, false points of one dealer at eight parties, in a set that lacks it: %d of 256 slots are false", false_slots(apart, lacks, 8), DEG),
                            ("limit, the same store in a set where the dealer takes the errors out of its product share: %d", false_slots(apart, first, 9, True), 0)):
        check(text % got, got == want)
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
