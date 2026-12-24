"""Plays on key generation. A play gives True if its move worked."""
import itertools

from _smooth_keygen_lead import *

Q0, ONE, TWO, NONE = 1048573, (2, 4, (1,)), (3, 4, (1, 2)), (2, 3, ())
FIVE = (3, 5, (2,))
PICK = np.array([1, 2, 3])      # a coin of the coordinator's choice
def ok_of(r): return part(r.net.truth[r.sid], "ok")
def found(r, A, b, p=PR[0]): return (centred(solve(A, b, p)[0], p) == ok_of(r)).all()
def put(m, **f): return m | f


def spoil(r, m, row, delta, prime=None):
    """Adds delta to a row of the sums, at one prime or at all."""
    for n, p in enumerate(rows(Q0)[row][2]):
        m["ct0"][row][n] = (m["ct0"][row][n] + delta * (prime in (None, p))) % p
    return m


def noise(r, n, top): return r.net.rng.integers(-top, top, n)
def flip(r, m): return put(m, open=np.r_[m["open"][:NX], 1, 1, m["open"][NX + 2:]])


def fitted(r, m, coin=None, J=None):
    """Digit sums that meet each public total."""
    J, at = (m["J"] if J is None else J).copy(), 0
    for kind, p, V, total, _ in r.weights(r.c3 if coin is None else coin):
        if total is not None:
            J[at:at + len(V)] += digits(np.array(centred(total - sum(3**k * int(x) for k, x in enumerate(centred(J[at:at + len(V)], PM))), p)), len(V))
        at += len(V)
    return put(m, J=J % PM)


def simple(shape, want, net, until=None, make={}, **hook):
    r = Gen(net, *shape, **make)
    r.run(until=until, **hook)
    return want in harm(r)


def unequal(shape, net):
    """Two builds with other constants. The pads cancel on digit sums with unequal weights. The test reads the shares of all parties, and no secret is solved for."""
    r, seen = Gen(net, *shape, builds={shape[1]: dict(q0=1048571)}), []
    def look(r, m):
        bare = sum(p.run["V"] @ p.shared("value")[0] + p.shared("value")[2] for p in r.who.values()) % PM
        seen.append((bare == m["J"]).all() and (r.honest[0].run["V"] != r.honest[-1].run["V"]).any())
        return m
    r.run(r28=look)
    return any(seen)


def untied(name, shape, net):
    """The ideal engine lets a cheater shift an untied value together with its MAC. The play works if the stored rows are false, and true on the shifted value."""
    delta, x = np.r_[np.ones(8, int), np.zeros(8, int)] if name == "k" else 5000 * np.eye(1, SIZE[name], dtype=int)[0], np.zeros(NX + NR * KR, np.int64)
    part(x, name)[:] = delta
    def last(r, m):
        e = r.who[min(r.C)].run["e"]
        e["mac"][:NX] = (e["mac"][:NX] + net.untied(r.sid, name, delta)) % PM
        return m
    r = Gen(net, *shape)
    r.run(r23=lambda r, m: put(m, open=(m["open"] + np.r_[x[:NX], np.zeros(len(m["open"]) - NX, int)]) % PM), r28=lambda r, m: put(m, J=(m["J"] + r.who[min(r.C)].run["V"] @ x) % PM), r29=last)
    return "row" in harm(r) and all(e is not None and int(e @ e) <= error2(len(e), r.T) for rec in r.stored() for e in net.errors(net.truth[r.sid] + x[:NX], rec["table"]))


def hints(net):
    """The best estimate of the honest uploader's errors from its projections leaves less than width 3.2, in the directions that a projection reads. An estimate is tried for each width of a mask."""
    r, rest = Gen(net, *TWO), {tau: [] for tau in WIDTH.values()}
    def look(r, m):
        U, s, Vt = np.linalg.svd(r.Pi[:, :256].astype(float), full_matrices=False)
        for tau in rest:
            rest[tau].extend((Vt @ r.who[3].run["err"][n] - U.T @ r.out26[3]["pr"][n] * s / (s**2 + tau**2 / SIG**2)) for n, v in enumerate(VALUES) if v == 256)
        return m
    return r.run(r26=look) and min(np.sqrt(np.mean(np.square(x))) for x in rest.values()) < 3.2


def one_mask(net):
    r, got = Gen(net, *TWO), []
    def look(r, m):
        e = np.rint(np.linalg.lstsq(r.Pi[:, :16].astype(float), r.out26[3]["pr"][15] - r.out26[3]["pr"][16], rcond=None)[0]).astype(np.int64)
        a = solve(r.M[16, PR[0]] - r.M[15, PR[0]], r.up[3]["ct0"][15][0] - r.up[3]["ct0"][16][0] - e, PR[0])[0]
        got.append((centred(a + part(r.o, "ok") + sum(part(r.who[c].run["a"], "ok") for c in r.C), PR[0]) == ok_of(r)).all())
        return m
    return r.run(r26=look) and got[-1]


def from_table(how, shape, net):
    """A secret from the stored table alone."""
    net.fault.add(how)
    r = Gen(net, *shape)
    if not r.run():
        return False
    ct0, p = r.stored()[0]["table"]["ct0"], PR[0]
    if how in ("same", "subring"):      # the switch from the largest key to the opening key, in 16 parts
        x, sk = crt(ct0[9][:2]), part(net.truth[r.sid], "sk")[rows(Q0)[9][4][0]]
        less = lambda y: y[16:] - np.tile(y[:16], 15) * (how == "same")
        return (np.rint(centred(less(x), Q).astype(float) / PR[4]) == less(sk)).all()
    if how == "tiled":      # two parts of this switch, read at the special prime
        M, p = r.M[9, PR[4]], PR[4]
        return (centred(solve((M[16:32] - M[:16]) % p, (ct0[9][2][:16] - ct0[9][2][16:32]) % p, p)[0], p) == ok_of(r)).all()
    if how == "thin":      # the places between the powers of X in the four rows under the opening key that carry a polynomial in X
        return found(r, np.concatenate([r.M[n, p][1::2] for n in INX[3:]]), -np.concatenate([ct0[n][0][1::2] for n in INX[3:]]))
    if how == "split":      # one search over the odd places of the opening key, on a row on s1, then one over the even places, on a row of zero
        each, ok = np.array(list(itertools.product((-1, 0, 1), repeat=8))), np.zeros(16, np.int64)
        for n, at, on in ((13, slice(1, 16, 2), slice(1, 16, 2)), (15, slice(0, 16, 2), slice(0, 16))):
            ok[at] = each[abs(centred(ct0[n][0][on] + r.M[n, p][on] @ ok + each @ r.M[n, p][on, at].T, p)).max(1).argmin()]
        return (ok == ok_of(r)).all()
    if how == "half":
        return (np.concatenate([np.rint(crt(ct0[n] - ct0[15]).astype(float)[::2] * q / Q) for n in (13, 14)]) == part(net.truth[r.sid], "s")[:16]).all()
    if how == "prime":
        return (np.rint(np.linalg.solve(turns(r.M[15, p][:, 0]).astype(float), -crt(ct0[15]).astype(float))) == ok_of(r)).all()
    return found(r, r.M[16, p] - r.M[15, p], ct0[15][0] - ct0[16][0])


def coin_of(r, k, how): return PICK if how == "false" else r.early(k)


def kernel(how, shape, net):
    """A false row in the kernel of the projection."""
    def up(r, m):
        c = coin_of(r, 2, how)
        return m if c is None else spoil(r, m, 0, solve(projection(r.sid, c.tobytes())[:, :256], np.zeros(KR, int), PR[0])[1][0], PR[0])
    return simple(shape, "row", net, r24=up, **(dict(coin2=lambda r, c: PICK) if how == "false" else {}))


def blind_spot(how, what, shape, net):
    """A false key or share on which the claims of a known coin vanish."""
    def up(r, m):
        c, p = coin_of(r, 3, how), q if what == "key" else PR[1]
        if c is None:
            return m
        beta = np.array([below(p, NR + KR, "claim", r.sid, c, n)[NR:NR + 16] for n, x in enumerate(claims(True)) if x == ("t" if what == "key" else "shares", p)])
        delta = solve(beta, np.zeros(CLAIMS, int), p)[1][0]
        return put(m, t=(m["t"] + delta) % q) if what == "key" else moved(r, m, delta, 1)
    return simple(shape, what, net, r24=up, **(dict(coin3=lambda r, c: PICK) if how == "false" else {}))


def moved(r, m, delta, n):
    """Adds delta to a point that travels to an honest party, at prime number n."""
    r.victim, j = next((i, j) for i in r.who if i not in r.C for j in m["points"][i])
    r.delta = (delta, n)
    m["points"][r.victim][j][n, :16] = (m["points"][r.victim][j][n, :16] + delta) % PR[n]
    return m


def balanced(how, shape, net):
    """A false weight bit, which two small errors cancel under known weights: on the values of K2, or on digit sums, where they keep the totals."""
    def fit(r, m):
        c = coin_of(r, 4, how)
        if c is None:
            return m
        w, n = [int(x) for x in uniform(PM, KR + 24, "forms", r.sid, c)], KR + 2
        if how == "late":
            w[2:4] = 3 * w[n] - w[n + 1], 3 * w[n + 2] - w[n + 3]
        u, v, t = (1, -w[2] * pow(w[3], -1, PM) % PM), (0, PM), (0, -w[1] * pow(w[3], -1, PM) % PM)
        while True:
            u, v = sorted((u, v), key=lambda x: x[0] ** 2 + x[1] ** 2)
            k = (2 * (u[0] * v[0] + u[1] * v[1]) + u[0] ** 2 + u[1] ** 2) // (2 * (u[0] ** 2 + u[1] ** 2))
            if not k:
                break
            v = (v[0] - k * u[0], v[1] - k * u[1])
        det = u[0] * v[1] - u[1] * v[0]
        a, b = round((t[0] * v[1] - t[1] * v[0]) / det), round((u[0] * t[1] - u[1] * t[0]) / det)
        e = t[0] - a * u[0] - b * v[0], t[1] - a * u[1] - b * v[1]
        if how == "late":
            return put(m, J=(m["J"] + np.r_[3 * e[0], -e[0], 3 * e[1], -e[1], np.zeros(len(m["J"]) - 4, int)]) % PM)
        return put(m, masks=(m["masks"] + np.r_[e, np.zeros(KR - 2, int)]) % PM)
    return simple(shape, "seed", net, until=[1, 0], r23=flip, **{"r28" if how == "late" else "r26": fit}, **(dict(r29=lambda r, m: put(m, coin=PICK)) if how == "false" else {}))


def lll(B):
    """An integer LLL reduction of the rows of B."""
    B, n = [[int(x) for x in row] for row in B], len(B)
    d, lam = [1] + [0] * n, [[0] * n for _ in range(n)]
    def gram(k):
        for j in range(k + 1):
            u = sum(x * y for x, y in zip(B[k], B[j]))
            for i in range(j):
                u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
            if j < k:
                lam[k][j] = u
            else:
                d[k + 1] = u
    def cut(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            t = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            B[k] = [x - t * y for x, y in zip(B[k], B[l])]
            lam[k][l] -= t * d[l + 1]
            for i in range(l):
                lam[k][i] -= t * lam[l][i]
    gram(0)
    k, top = 1, 0
    while k < n:
        if k > top:
            top = k
            gram(k)
        cut(k, k - 1)
        if 100 * d[k + 1] * d[k - 1] < 99 * d[k] ** 2 - 100 * lam[k][k - 1] ** 2:
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            l = lam[k][k - 1]
            b = (d[k - 1] * d[k + 1] + l * l) // d[k]
            for i in range(k + 1, top + 1):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - l * t) // d[k]
                lam[i][k - 1] = (b * t + l * lam[i][k]) // d[k + 1]
            d[k], k = b, max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                cut(k, l)
            k += 1
    return B


def fitted_projection(shape, net):
    """The third coin shows after the upload and before the projections are fixed. A short shift of the projections of a false row meets its claims."""
    row, n, W, K = 15, 22, 2**20, 40
    def up(r, m):
        r.far = noise(r, 16, 2**24)
        return spoil(r, m, row, r.far, PR[0])
    def fit(r, m):
        c = r.early(3)
        if c is None:
            return m
        eq = [(p, b, int(b @ (r.Pi[:, :16] @ r.far % p) % p) * (p == PR[0])) for k, (kind, p) in enumerate(claims(True)) if kind == "rows" and p in PR[:2]
              for b in [below(p, NR + KR, "claim", r.sid, c, k)[NR:]]]
        B = [[int(i == j) for j in range(n)] + [0] + [W * int(b[i]) for _, b, _ in eq] for i in range(n)] + [[0] * n + [K] + [-W * t for _, _, t in eq]]
        B += [[0] * (n + 1) + [W * p * (j == i) for j in range(len(eq))] for i, (p, _, _) in enumerate(eq)]
        v = next((v for v in lll(B) if abs(v[n]) == K and not any(v[n + 1:])), None)
        return m if v is None else put(m, pr=[x + (np.r_[np.array(v[:n]) * (v[n] // K), np.zeros(KR - n, int)] if j == row else 0) for j, x in enumerate(m["pr"])])
    return simple(shape, "row", net, r24=up, r26=fit)


def two_commitments(shape, net):
    """A cheater opens one check share under two commitments, one for the last party and one for the others."""
    c, last = min(shape[2]), shape[1]
    def swap(xs, x): return Each({i: xs[:c - 1] + [x] + xs[c:] if i == last else xs for i in range(1, last + 1)})
    def cms(r, m):
        r.other = (r.who[c].run["check"], bytes(32))
        cm = H("commit", r.sid, c, *r.other)
        m["tags"][last][c] = r.who[c].echo("commit", cm, [last])[last]
        return put(m, cms=swap(m["cms"], cm))
    def opens(r, m):
        view = H("view", r.before, [H("commit", r.sid, j, *x) for j, x in enumerate(swap(m["opens"], r.other)[last], 1)])      # the digest of the last party
        m["tags"][last][c] = r.who[c].tags("open", (view, r.other), [last])[last]
        return put(m, opens=swap(m["opens"], r.other))
    def look(r, out): r.before = r.who[c].run["dg"]
    return simple(shape, "split", net, r30=look, cms=cms, r31=opens)


def opened_first(shape, net):
    """With no cheater. The coordinator lets party 2 open first, and gives the last party another commitment to this check share."""
    c, last = 2, shape[1]
    def swap(xs, x): return Each({i: xs[:c - 1] + [x] + xs[c:] if i == last else xs for i in range(1, last + 1)})
    def cms(r, m):
        got = r.who[c].r31(cms=m["cms"], tags=m["tags"][c])
        r.who[c].r31, r.other = lambda **_: got, (got["open"][0], bytes(32))      # its answer is kept and used in its turn
        return put(m, cms=swap(m["cms"], H("commit", r.sid, c, *r.other)))
    return simple(shape, "split", net, cms=cms, r31=lambda r, m: put(m, opens=swap(m["opens"], r.other)))


def split_coin(shape, net):
    """The last party gets another fourth coin."""
    return simple(shape, "split", net, r29=lambda r, m: put(m, coin=Each({i: (m["coin"] + (i == shape[1])) % PM for i in r.who})))


def chosen(shape, net):
    r = Gen(net, *shape)
    return r.run(r23=lambda r, m: put(m, coin=PICK)) and r.stored()[0]["gk"]["pk"][0] == H("rho", PICK)


def long_error(row, top, shape, net):
    """An error beyond the bound of its row, with its true projection."""
    def up(r, m):
        r.big = (2 * r.net.rng.integers(0, 2, VALUES[row]) - 1) * int(top * r.T**0.5)
        return spoil(r, m, row, r.big)
    return simple(shape, "row", net, r24=up, r26=lambda r, m: put(m, pr=[x + (r.Pi[:, :VALUES[row]] @ r.big if n == row else 0) for n, x in enumerate(m["pr"])]))


def false_row(row, prime, shape, net, **hook): return simple(shape, "row", net, r24=lambda r, m: spoil(r, m, row, noise(r, VALUES[row], 2**25), prime), **hook)
def left_out(shape, net): return false_row(NR - 1, None, shape, net, r26=lambda r, m: put(m, pr=m["pr"][:-1]))
def skipped(shape, net): return false_row(3, PR[2], shape, net, r28=lambda r, m: put(m, skip=[n for n, x in enumerate(claims(True)) if x[1] == PR[2]]))
def lied(shape, net, **hook): return false_row(8, None, shape, net, r28=fitted, **hook)


def late_share(shape, net):
    def last(r, m):
        c = min(r.C) - 1
        m["opens"][c] = (-sum(x[0] for n, x in enumerate(m["opens"]) if n != c) % PM, m["opens"][c][1])
        for i, tag in r.who[c + 1].echo("open", m["opens"][c], r.who).items():
            m["tags"][i][c + 1] = tag
        return m
    return lied(shape, net, r31=last)


def false_o(name, shape, net): return simple(shape, "row", net, r23=lambda r, m: put(m, open=(m["open"] + (np.arange(len(m["open"])) == AT[name])) % PM))


def rogue(shape, net):
    """The stored t lies on a short vector of the coordinator."""
    r = Gen(net, *shape)
    mine = noise(r, 32, 4)
    r.run(r24=lambda r, m: put(m, t=matrix(r.rho) @ ((mine - part(r.o, "s")) % q) % q))
    return "key" in harm(r) and all((rec["gk"]["pk"][1] == matrix(r.rho) @ (mine % q) % q).all() for rec in r.stored())


def long_d(at, size, shape, net, **hook):
    """The coordinator shifts shared masks, at the places at, and plants no false row. The play works if anything false is stored."""
    r = Gen(net, *shape)
    net.done = r.run(r23=lambda r, m: put(m, open=(m["open"] + size * np.isin(np.arange(len(m["open"])), NX + 2 + np.array(at, int))) % PM), **hook)
    return bool(harm(r))


def false_point(n, fit, shape, net):
    def lists(r, m):
        for c, w in enumerate(w for w in r.weights(r.c3) if w[0] == "shares"):
            m["lists"][r.victim - 1][c] = (m["lists"][r.victim - 1][c] - (w[1] == PR[n]) * (w[4] @ (r.delta[0] % w[1]))) % w[1]
        return m
    return simple(shape, "share", net, r24=lambda r, m: moved(r, m, noise(r, 16, 2**25), n), **(dict(r29=lists) if fit else {}))


def two_coins(net):
    """Two honest parties list on unequal coins under one mask."""
    r, f = Gen(net, *TWO), {}
    coin = lambda i: PICK + (i == 4)
    def sums(r, m):
        f.update({c: r.who[c].run["f"] for c in r.C})
        return put(m, J=Each({i: fitted(r, m, coin(i), 0 * m["J"])["J"] for i in r.who}))
    r.run(tries=40, coin3=lambda r, c: Each({i: coin(i) for i in r.who}), r28=sums)
    if not getattr(r, "lists", None):
        return False
    w, hits = {i: [x for x in r.weights(coin(i)) if x[0] == "shares"] for i in (3, 4)}, []
    for c in range(2 * CLAIMS):
        p = w[3][c][1]
        known = lambda i: (lambda x: w[i][c][4] @ x[:16] + x[16 + c % CLAIMS])(through({0: 0 * f[1][0]} | {j: f[j][PR.index(p)] for j in r.C}, i, p))
        u = [int(r.lists[i][c] - known(i)) * pow(lagrange((0, 1, 2), 0, i, p), -1, p) for i in (3, 4)]
        hits.append((u[0] - u[1] - int((w[3][c][4] - w[4][c][4]) @ ((ok_of(r) - part(r.o, "ok")) % p))) % p == 0)
    return all(hits)


def again(shape, net):
    """A second run on a committee that has stored."""
    r = Gen(net, *shape)
    old = r.run() and [H(x["gk"]) for x in r.stored()]
    Gen(net, *shape, who=r.who).run()
    return bool(old) and old != [H(x["gk"]) for x in r.stored()]
