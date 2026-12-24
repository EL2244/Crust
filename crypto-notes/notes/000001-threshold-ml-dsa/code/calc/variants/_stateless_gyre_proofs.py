"""Plays on proofs and ends of check A, which show the inputs for bits, for stateless_gyre_inputs.py."""
from _stateless_gyre_plays import *


def weight(r, W, h, k):
    """gamma^s times the weight of h, for the square at place k."""
    s = k + r.n.p.trits
    win = next(w for w, i in W if s in i)
    return r.n.P[r.c].lists(r.ctx_(), r.state(), W)[s] * lag(win, 0)[win.index(h)] % Q


def published(n, how):
    """The first values of honest proofs on lists in which the prover has one or two windows."""
    r = live(n.born(*(7, 2) if how == "prover" else (4, 1)), 14)
    t, (h, h2), out = r.fork(2), n.good[:2], []
    u = next(x for a in range(r.a + 1, 30) for x in [true(n, 2, a=a)] if x) if how == "view" else t
    (A, x), (B, y) = signs(t), signs(u)
    P = lambda run, W, j: run.ask(j, "prove", W, False)["proof"][1]
    sq = lambda run, f, W, j, k, v: weight(run, W, j, k) * (f(k, v, j) ** 2 % Q) % Q
    for k in range(23 * n.p.sy):
        z, W = len(A) - 1, few(t, (h,), k)
        if how in ("none", "whole"):
            cut, p = slice(how == "whole", None), P(t, W, h)[0]
            out.append(pick(A[k][:, None], lambda v: np.array_equal(p[cut], sq(t, x, W, h, k, v)[cut])))
        if how in ("lists", "view"):
            W2, k2 = (few(t, (h,), z), z) if how == "lists" else (W, k)
            p = (P(t, W, h)[0] - P(u, W2, h)[0]) % Q
            out.append(pick([(v, w) for v in A[k] for w in B[k2]], lambda v, w: np.array_equal(p, (sq(t, x, W, h, k, v) - sq(u, y, W2, h, k2, w)) % Q)))
        if how == "number":
            W = few(t, (h,), k, z)
            p, a, b = P(t, W, h), weight(t, W, h, k), weight(t, W, h, z)
            out.append(pick([(v, w) for v in A[k] for w in A[z]], lambda v, w: (lambda s, q: np.array_equal((p[0] - p[1]) % Q, (a * s % Q * s - (2 * b * q - a * s) % Q * ((2 * q - s) % Q)) % Q))(x(k, v, h), x(z, w, h))))
        if how == "prover":      # the masks of two provers lie on one polynomial, of which the cheaters hold points
            W = few(t, (h, h2), k)
            g = n.P[r.c].lists(t.ctx_(), t.state(), W)
            mine, p = {c: n.P[c].claim(t.ctx_(c), t.state(c), W, g, h)[3][0] for c in n.C}, {j: P(t, W, j)[0] for j in (h, h2)}
            out.append(pick(A[k][:, None], lambda v: fits(mine | {j: (sq(t, x, W, j, k, v) - p[j]) % Q for j in p}, n.d)))
        if not out[-1]:
            return False
    return key_from(r, np.array([o[0] for o in out]))


def crossed(n, how):
    """The replies of a true run go to the same parties under another version or deal. The view at check A is then equal, and so are the masks of two proofs on one list."""
    r, kw = live(n.born(), 14), {}
    t, h, out = r.fork(2), n.good[0], []
    lists = [few(t, (h,), k) for k in range(23 * n.p.sy)]
    (A, x), first = signs(t), [(t.ask(h, "prove", W, False)["proof"][1][0], weight(t, W, h, k)) for k, W in enumerate(lists)]
    if how == "kd":
        kw["key"] = n.deal(b"another dealer", like=n.key, keep=("s1", "s2", "rho", "t", "seeds", "poly"))
        [p.approve(kw["key"]["kd"], b"", M) for p in n.P.values()]
    for p in n.P.values():
        p.code = TWO if how == "code" else ONE
    (B, y), u = signs(true(n, 1, a=r.a, **kw)), Run(n, a=r.a, **kw)
    u.back = {j: b[:2] for j, b in r.back.items()}
    for k, (W, (p, w)) in enumerate(zip(lists, first)):
        q, w2 = u.ask(h, "prove", W, False)["proof"][1][0], weight(u, W, h, k)
        out.append(pick([(v, z) for v in A[k] for z in B[k]], lambda v, z: np.array_equal((p - q) % Q, (w * (x(k, v, h) ** 2 % Q) - w2 * (y(k, z, h) ** 2 % Q)) % Q)))
    for p in n.P.values():
        p.code = ONE
    return all(out) and key_from(r, np.array([o[0] for o in out]))


def shown(n, how):
    """Ends under one or more proofs of a prover that has one window. The second end is (1 - zeta) beta + zeta (1 - r) a plus the vanishing mask."""
    r = live(n.born(), 14)
    t, c, (h, j), e, out = r.fork(2), r.c, n.good[:2], n.p.e, []
    u = next(x for a in range(r.a + 1, 30) for x in [true(n, 2, a=a)] if x) if how.endswith("view") else t
    cheat = how.startswith("vanish")
    who, x, C, st = c if cheat else h, n.P[c], t.ctx_(), t.state()
    to = h if how == "own" else j
    for k in range(23 * n.p.sy):
        W = few(t, (who,), k)
        pr, rows, ys = t.proofs(W), [], []
        W2 = few(t, (who,), k + 1) if how.endswith("lists") else W
        far = u.ask(h, "prove", W2, True) if u is not t or W2 is not W else None
        for q in range(dict(blinds=1).get(how, 3 if cheat else 2)):
            alt, sigs = dict(pr), {}
            if q and cheat:
                alt[c] = t.own(W, {0: vals(b"lie", 2 * e, k, q).reshape(2, e)})
            elif q and far:
                alt[h], sigs = (dict(far, tags={}), {h: far["sig"]}) if how.startswith("signed") else (far, {})
            elif q:
                alt[h], sigs = dict(proof=(pr[h]["proof"][0], (pr[h]["proof"][1] + 1) % Q), tags={}), {h: b"x" * 32} if how == "signature" else {}
            a, b, (nu, P) = t.ends(to, W, alt, sigs), t.ends(c, W, alt), alt[who]["proof"]
            if not a or "ends" not in a:
                return False
            last, q0 = x.link(C, x.chain(st, W, who, nu), P[:2])
            z = x.link(C, last, P[2:])[1]
            F, G_, _ = at({to: a["ends"], c: b["ends"]}, 0)[sorted(alt).index(who)]
            if not cheat:      # the cheater holds the one seed of this mask
                G_ = G_ - vals(C["seeds"][h,], 3 * e, ("vanish", G("proof", st["V"], W, h, (nu, P)))).reshape(3, e)[1]
            co = by_k(z, (one(e) - q0) % Q)
            if how == "vanish end":
                G_, co = F - G_, by_k(co, (weight(t, W, who, k) - one(e)) % Q)
            row = np.concatenate([kmat((one(e) - z) % Q).T.astype(np.int64) * (how != "blinds"), np.eye(e, dtype=np.int64) * (how == "vanish proof"), co[:, None]], 1)
            cut = slice(how == "vanish whole", None)
            rows, ys = rows + [row[cut]], ys + [G_[cut] % Q]
        out.append(solved(np.concatenate(rows), np.concatenate(ys), 2 * e))
        if out[-1] is None or out[-1] ** 2 % Q != r.o(1)[k]:
            return False
    return key_from(r, np.array(out))


def guessed(n):
    """The true ends of prover i beside a changed proof under its name. The cheater bends its own ends by a guess of the input, and party j passes check A if the guess is right."""
    r = live(n.born(), 14)
    t, c, (i, j), e, out = r.fork(2), r.c, n.good[:2], n.p.e, []
    x, C, st, (A, pt), I = n.P[c], t.ctx_(), t.state(), signs(t), one(n.p.e)
    van = lambda W, nu, P, h: vals(C["seeds"][i,], 3 * e, ("vanish", G("proof", st["V"], W, i, (nu, P)))).reshape(3, e) * lag((0, i), h)[0] % Q      # the cheater holds the one seed of this mask
    for k in range(23 * n.p.sy):
        W = few(t, (i,), k)
        pr = t.proofs(W)
        got = {h: t.ends(h, W, pr) for h in (i, j, c)}
        (nu, P), row, mask = pr[i]["proof"], sorted(pr).index(i), x.claim(C, st, W, x.lists(C, st, W), i)[3]
        P2 = np.concatenate([P[:2], (P[2:] + 1) % Q])
        last, q0 = x.link(C, x.chain(st, W, i, nu), P[:2])
        z, z2 = x.link(C, last, P[2:])[1], x.link(C, last, P2[2:])[1]
        E, alt, hit = {h: (got[h]["ends"][row] - van(W, nu, P, h)) % Q for h in (i, j)}, pr | {i: dict(pr[i], proof=(nu, P2))}, []
        for a in A[k]:
            Y = {h: (I - q0) * pt(k, a, h) % Q for h in (i, j)}
            X = {h: by_k(Y[h], weight(t, W, i, k)) for h in (i, j)}
            al, be = ({h: by_k((E[h][q] - by_k(B[h], z)) % Q, kinv((I - z) % Q)) for h in (i, j)} for q, B in ((0, X), (1, Y)))
            m2 = at({i: (by_k(al[i], be[i]) - P[2]) % Q, c: mask[2]}, j)
            m3 = at({i: (by_k((2 * X[i] - al[i]) % Q, (2 * Y[i] - be[i]) % Q) - P[3]) % Q, c: mask[3]}, j)
            S = by_k((quad((m2 + P[2]) % Q, 0 * I, (m3 + P[3]) % Q, z) - E[j][2]) % Q, kinv(by_k(z, (z - 2 * I) % Q)))
            aim = np.stack([by_k(al[j], (I - z2) % Q) + by_k(X[j], z2), by_k(be[j], (I - z2) % Q) + by_k(Y[j], z2), quad((m2 + P2[2]) % Q, S, (m3 + P2[3]) % Q, z2)]) + van(W, nu, P2, j)
            v = got[c]["ends"].copy()
            v[row] = at({i: got[i]["ends"][row], j: aim % Q}, c)      # on the line through the true ends of i and the ends that j forms if the guess is right
            v, tags = t.retag(W, alt, v)
            b = dict(W=W, proofs=[(h, *alt[h]["proof"]) for h in sorted(alt)], ends={i: (got[i]["ends"], got[i]["tags"][j]), c: (v, tags[j])})
            n.P[j].restart()
            hit += [a] * bool(t.ask(j, "points", np.arange(1), start=None, rounds=t.back[j] + [b]))
            n.P[j].restart()
            t.known.pop(j, None)
        if len(hit) != 1:
            return False
        out.append(hit[0])
    return key_from(r, np.array(out))
