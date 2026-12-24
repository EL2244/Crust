"""Moves of corrupt parties against the key test. The honest party has the number 0. A play gives True if a false value of a share passed a later test, or if the honest share was found."""
import copy
import itertools

import numpy as np

from _key_test_parties import PAIR, SMALL, TINY, digest, run, solve


class Liar:
    """A corrupt prover toward party 0. It names columns and tags, and forms each message from what it knows."""

    def __init__(c, w, j=1, rec=None, m=None):
        c.w, c.z, c.j, c.h, c.rec = w, w.z, j, w.ps[0], rec or w.ps[j].rec
        c.name, c.s, c.pad = (w.count, j, 0), c.rec["share"], c.rec["pad"]
        c.early = c.h.trees(frm=j, **({} if m is None else dict(m=m)))
        c.false, c.nu, c.a = (c.s + np.eye(len(c.s), dtype=np.int64)[0]) % c.z.p, c.z.draw(w.rng, c.z.n), c.z.draw(w.rng, c.z.n)

    def enter(c, use, rows):
        rows = np.array(rows) % c.z.p
        rows = rows if rows.ndim == 2 else np.tile(rows, (len(c.w.digits[c.name + (use,)]), 1))
        setattr(c, use, (rows, c.w.enter(*c.name, use, rows, M=c.z.draw(c.w.rng, *rows.shape))))

    def bind(c, x, w=None, nu=None):
        c.enter("session", [*x, *(c.pad + c.nu if w is None else w)])
        c.enter("product", [*(c.nu if nu is None else nu), *c.a])

    def seed(c):
        r = c.h.weights(frm=c.j)
        if r:
            c.first, (c.chi, c.ct) = r["seed"], c.z.weights(c.name, r["seed"])
        return r

    def true(c, x=None): return (c.z.inner(c.chi, c.z.pack(c.s if x is None else x)) + c.pad) % c.z.p

    def show(c, y=None, guess=None, cut=None):
        z, (X, M), (V, Mp) = c.z, c.session, c.product
        c.y = z.phi(c.chi, X[-1]) if y is None else y
        tags = [(z.phi(c.chi, m) + (guess or {}).get(t, 0) * (c.y - z.phi(c.chi, x))) % z.p for t, (x, m) in enumerate(zip(X, M))]
        c.r = c.h.turn(frm=c.j, y=c.y, theta=z.psi(c.ct, V[-1]), tags=np.array(tags)[:cut], ptags=np.array([z.psi(c.ct, m) for m in Mp]))
        if c.r:
            c.g = z.gadget(c.name, c.r["seed"], len(V))
        return c.r

    def tau(c, nu): return (c.z.inner(c.chi, c.rec["M"][0][:-1]) + c.rec["M"][0][-1] + c.z.inner(c.g, c.product[1][:, :c.z.n]) + c.z.mul(c.r["delta"], nu)) % c.z.p
    def last(c, tau, **more): return c.h.last(frm=c.j, hash=digest(c.w.ps[c.j].label(c.j, 0), tau % c.z.p), **more)

    def opens(c):
        """It opens place 0 of what it entered in the first tree."""
        v = int(c.session[0][0, 0])
        return v != c.w.shares[c.j][0] and bool(c.h.opened(frm=c.j, place=0, value=v, tag=c.z.join(c.session[1][:, :c.z.values])[:, 0]))

    def row(c): return [np.concatenate([np.eye(c.z.n, dtype=np.int64), -c.g.T], 1), c.r["delta"]]


def twin(s):
    """A copy of the process of an honest party, with its memory as it stands."""
    t = copy.copy(s)
    t.P, t.V, t.ok, t.b, t.kept = copy.deepcopy((s.P, s.V, s.ok, s.b, s.kept))
    return t


def others(w, but=1): return all(run(w.ps[k], w.ps[0]) for k in range(1, w.T) if k != but)


def forge(w, Delta):
    """In a new session, a false share with a known or guessed lasting key."""
    if Delta is None:
        return False
    w.session()
    c = Liar(w)
    c.bind(c.false)
    return bool(others(w) and c.seed() and c.show() and c.last(c.tau(c.nu) + c.z.mul(Delta, (c.y - c.true() - c.nu) % c.z.p)) and c.opens())


def false_share(w, how, z=SMALL):
    w.deal(3 if how in ("who", "skip") else 2, {1, 2}, z)
    if how in ("known", "replay"):
        w.session()
        old = run(w.ps[1], w.ps[0])
        first = w.ps[0].V[1]["seed"]
    w.session()
    c = Liar(w, rec=w.ps[2].rec if how == "who" else None)
    fit = lambda: c.pad + c.nu + c.true() - c.true(c.false)
    if how in ("session late", "second call"):
        c.enter("product", [*c.nu, *c.a])
        if how == "second call":
            c.enter("session", [*c.s, *(c.pad + c.nu)])
        if not c.seed():
            return False
        c.enter("session", [*c.false, *fit()])
    elif how == "product late":
        c.enter("session", [*c.false, *(c.pad + c.nu)])
        if not c.seed():
            return False
        c.nu = (z.phi(c.chi, c.session[0][0]) - c.true()) % z.p
        c.enter("product", [*c.nu, *c.a])
    else:
        if how == "known":
            c.chi, c.ct = z.weights(c.name, first)
        c.bind(c.s if how in ("who", "later") else c.false, fit() if how == "known" else None)
        if how == "skip":
            return others(w) and c.opens()
        if not c.seed():
            return False
    if not (others(w) and c.show(y=(c.true() + c.nu) % z.p if how in ("true y", "no tags") else None, cut=0 if how == "no tags" else None)):
        return False
    if how == "replay":
        return bool(c.h.last(frm=1, hash=old["hash"]) and c.opens())
    done = c.last(c.tau(c.nu), **(dict(y=(c.true() + c.nu) % z.p) if how == "other y" else dict(who=2) if how == "who" else {}))
    if how == "later":
        c.session[0][0, 0] = c.false[0]
    return bool(done and c.opens())


def seeds(w):
    """It binds a false share and asks for seeds in one run until the weight on its error vanishes. The field has 2^16 elements."""
    w.deal(2, {1}, PAIR)
    w.session()
    c = Liar(w)
    c.bind(c.false)
    for _ in range(2 ** 20):
        if not c.seed():
            return False
        if not c.chi[0].any():
            return bool(c.show() and c.last(c.tau(c.nu)) and c.opens())
    return False


def last_tries(w):
    """It binds a false share and tries each value of the lasting key in the last hash of one run. The key has 257^2 values. The play stops when a test other than the hash refuses."""
    z = PAIR
    w.deal(2, {1}, z)
    w.session()
    c = Liar(w)
    c.bind(c.false)
    if not (c.seed() and c.show()):
        return False
    base, gap = c.tau(c.nu), (c.y - c.true() - c.nu) % z.p
    for Delta in itertools.product(range(z.p), repeat=z.n):
        if c.last(base + z.mul(np.array(Delta), gap)):
            return c.opens()
        if w.refused[-1][2] != "last hash":
            return False
    return False


def from_rows(w, rows): return solve(np.concatenate([r[0] for r in rows]), np.concatenate([r[1] for r in rows]), w.z.p, w.z.n) if rows else None


def same_digits(w, how, z=SMALL):
    """Several values of delta on one list of digits are linear equations on the lasting key."""
    w.deal(9 if how == "partners" else 2, range(1, 9), z)
    rows = []
    for i in range(8 if how == "sessions" else 1):
        w.session()
        for j in range(1, w.T):
            c = Liar(w, j)
            c.bind(c.s)
            for k in range(8 if how in ("again", "starts", "copies") else 1):
                c.h = twin(w.ps[0]) if how == "copies" else c.h
                if k and how == "starts" and c.h.trees(frm=j) is None or (k == 0 or how in ("starts", "copies")) and not c.seed() or not c.show():
                    break
                rows.append(c.row())
    return forge(w, from_rows(w, rows))


def few_trees(w):
    w.deal(2, {1})
    sets = []
    for _ in range(2):
        w.session()
        c = Liar(w, m=2)
        c.bind(c.s)
        c.seed(), c.show()
        sets.append({tuple((c.r["delta"] + w.z.turn(c.g[:2], b)) % w.z.p) for b in itertools.product(range(w.z.dig), repeat=2)})
    return any(forge(w, np.array(D)) for D in sets[0] & sets[1])


def coordinates(w):
    """Errors that are shaped on known g' turn the last test into a test of one coordinate of the lasting key, one guess in each session."""
    z, found, seed = SMALL, [], b""
    w.deal(2, {1})
    for _ in range(z.n):
        for guess in [0, *range(z.p)]:
            w.session()
            c = Liar(w)
            g = z.gadget(c.name, c.early.get("seed2", seed), z.m)
            c.enter("session", [*c.s, *(c.pad + c.nu)])
            c.enter("product", [[*(c.nu - e[len(found)] * z.inv(e)), *c.a] for e in g] if seed or c.early else [*c.nu, *c.a])
            if not (c.seed() and c.show()):
                return False
            shaped, seed = bool(seed or c.early), c.r["seed"]
            if c.last(c.tau(c.nu) + (guess - c.r["delta"][len(found)]) * np.eye(z.n, dtype=np.int64)[0]) and shaped:
                found.append(guess)
                break
        else:
            return False
    return forge(w, np.array(found))


def digits(w):
    """Four partners put errors into two session trees each and try digits until the check passes."""
    z, d = SMALL, {}
    w.deal(5, range(1, 5))
    w.session()
    for j in range(1, 5):
        c = Liar(w, j)
        c.bind(c.s)
        X = c.session[0].copy()
        two = [t % 8 for t in (2 * j, 2 * j + 1)]
        X[two, -1] += 1
        c.enter("session", X)
        c.seed()
        y = (c.true() + c.nu) % z.p
        hit = next((g for g in itertools.product(range(16), repeat=2) if c.show(y=y, guess=dict(zip(two, g)))), None)
        if hit is None or not c.last(c.tau(c.nu)):
            return False
        d.update(zip(two, hit))
    tag = z.join(c.session[1][:, :z.values])[:, 0] + z.join(np.array([d[t] for t in range(8)]))
    return bool(c.h.opened(frm=4, place=0, value=int(c.false[0]), tag=tag % z.p))


def opens_with(w, d):
    """All partners pass by the book, and one opens a false value with the digits d of the session key."""
    z, j = w.z, w.ps[1]
    if not all(run(k, w.ps[0]) for k in w.ps[1:]):
        return False
    tag = z.join(j.P[0]["M"][:, :z.values])[:, 0] + z.join(np.array(d))
    return bool(w.ps[0].opened(frm=1, place=0, value=int(w.shares[1][0] + 1) % z.p, tag=tag % z.p))


def halves(w):
    """Four partners halve each session digit by tests on sets at the start of their trees."""
    w.deal(5, range(1, 5))
    w.session()
    d = [0] * 8
    for j in range(1, 5):
        r = w.ps[0].probe(frm=j, sets=[{x for x in range(16) if x >> (j - 1) & 1} for _ in d])
        if not r or len(r["hits"]) < 8:
            return False
        d = [x + (h << (j - 1)) for x, h in zip(d, r["hits"])]
    return opens_with(w, d)


def five(w):
    """Four partners halve the session digits and miss. A fifth, whose trees have passed, fits its tags on a false share by these digits."""
    w.deal(6, range(1, 6))
    w.session()
    d = [0] * 8
    for j in range(1, 5):
        r = w.ps[0].probe(frm=j, sets=[{x for x in range(16) if x >> (j - 1) & 1} for _ in d])
        if not r or len(r["hits"]) < 8:
            return False
        d = [x + (h << (j - 1)) for x, h in zip(d, r["hits"])]
    c = Liar(w, 5)
    c.bind(c.false)
    return bool(c.seed() and c.show(y=(c.true() + c.nu) % c.z.p, guess=dict(enumerate(d))) and c.last(c.tau(c.nu)) and c.opens())


def tries(w):
    """It tests a quarter of each session digit at the start of its trees. Where all tests hit, it passes by the book and tries the digits that are left at the later test.
    The session key has 2^16 values, all tests hit in one session of 256, 256 keys are then left, and the play has 2,048 sessions."""
    z = PAIR
    h, j = w.deal(2, {1}, z)
    for _ in range(2048):
        w.session()
        if h.probe(frm=1, sets=[{0, 1, 2, 3}] * len(z.sets))["hits"] == [True] * len(z.sets) and run(j, h):
            M, v = z.join(j.P[0]["M"][:, :z.values])[:, 0], int(w.shares[1][0] + 1) % z.p
            if any(h.opened(frm=1, place=0, value=v, tag=(M + z.join(np.array(d))) % z.p) for d in itertools.product(range(4), repeat=len(z.sets))):
                return True
    return False


def returns(w):
    """One guess of a session digit after each restart."""
    w.deal(2, {1})
    d = []
    while len(d) < 8:
        for guess in range(16):
            w.session()
            if w.ps[0].probe(frm=1, sets=[{x} for x in d + [guess]])["hits"] == [True] * (len(d) + 1):
                d.append(guess)
                break
        else:
            return False
    w.session()
    return opens_with(w, d)


def targets(w, how):
    """False values of delta in many answers or many sessions, and one search that meets them all. The field has 2^23.7 elements."""
    z, rows, seen = TINY, [], {}
    j, h = w.deal(2, {1}, z)
    eye = np.eye(z.n, dtype=np.int64)
    for i in range(3 if how == "answers" else 512):
        w.session()
        h.trees(frm=0), j.bind(to=1)
        seed = h.fresh()
        r = j.show(frm=1, seed=seed)
        chi, g, K = z.weights((w.count, 0, 1), seed)[0], z.gadget((w.count, 0, 1), seed, z.m), h.rec["K"][0]
        known = (z.inner(chi, K[:-1]) + K[-1] + z.inner(g, w.keys(w.count, 0, 1, "product")[:, :z.n]) + z.mul(h.rec["Delta"], r["y"])) % z.p
        for k in range(512 if how == "answers" else 1):
            off = 1 + w.rng.integers(0, z.p - 1, z.n)
            t = j.tag(frm=1, seed=seed, delta=(h.rec["Delta"] - z.turn(g, h.b[0]) + off) % z.p)
            if t:
                seen[t["hash"]] = (chi, r["y"], known, off)
        if how == "answers" or i == 511:
            want = len(rows) + (1 if how == "answers" else 3)
            for u in z.draw(w.rng, 2 ** 17 if how == "answers" else 2 ** 18, z.n):
                hit = seen.pop(digest(h.label(0, 1), u), None)
                if hit:
                    nu = z.mul(z.inv(hit[3]), (u - hit[2]) % z.p)
                    rows.append((np.concatenate([*(z.mat(e) for e in hit[0])], 1)[:, :z.values], (hit[1] - nu) % z.p))
                    if len(rows) == want:
                        break
            if len(rows) < want:
                return False
    s = solve(np.concatenate([np.concatenate([a, eye], 1) for a, _ in rows]), np.concatenate([v for _, v in rows]), z.p, z.values)
    return s is not None and (s == w.shares[0]).all()


def share(w, how):
    """Corrupt verifiers write what party 0 shows as linear equations, on the reading that some value repeats."""
    z, var, eqs = SMALL, {}, []
    j, *hs = w.deal(3 if "partner" in how else 2, {1, 2})
    at = lambda k: var.setdefault(k, z.values + z.n * len(var))
    for i in range(6):
        w.session()
        for h in hs:
            h.trees(frm=0)
            if how == "named":
                h.b[0] = w.digits[w.count, 0, 1, "product"] = [0] * (1 if i % 2 else z.m)
                w.named.update({(w.count, 0, 1, "product"): np.zeros((len(h.b[0]), 2 * z.n), np.int64), (w.count, 0, 1, "session"): np.zeros((8, z.values + z.n), np.int64)})
            j.bind(to=h.name)
            nu, a = ("nu", *{"nu session": (), "nu partner": (i,)}.get(how, (i, h.name))), ("a", *{"a session": (), "a partner": (i,)}.get(how, (i, h.name)))
            for k, one in enumerate([j, twin(j)] if how == "copy" else [j] * (3 if how in ("again", "bind") else 1)):
                seed = h.fresh()
                if k and how == "bind":
                    j.bind(to=h.name)
                r = one.show(frm=h.name, seed=seed)
                if not r:
                    break
                chi, ct = z.weights((w.count, 0, h.name), seed)
                eqs.append(({0: np.concatenate([z.mat(e) for e in chi], 1)[:, :z.values], at("pad"): 1, at(nu): 1}, r["y"]))
                eqs.append(({at(nu): z.mat(ct), at(a): 1}, r["theta"]))
            if how in ("tag", "search", "named") and r:
                g, off = z.gadget((w.count, 0, h.name), seed, len(h.b[0])), z.draw(w.rng, z.n)
                K, Kp = h.rec["K"][0], w.keys(w.count, 0, h.name, "product")
                known = (z.inner(chi, K[:-1]) + K[-1] + z.inner(g, Kp[:, :z.n]) + z.mul(h.rec["Delta"], r["y"])) % z.p
                ask = lambda e: j.tag(frm=h.name, seed=seed, delta=(h.rec["Delta"] - z.turn(g, h.b[0]) + e) % z.p)
                t = ask(off)
                if "tau" in t:
                    eqs.append(({at(nu): z.mat(off)}, t["tau"] - known))
                elif how != "tag" and i == 0:
                    for key in itertools.product((-1, 0, 1), repeat=z.values):
                        s = (np.array(key) + w.shares[1]) * pow(2, -1, z.p) % z.p
                        if digest(h.label(0, 1), (known + z.mul(off, (r["y"] - z.inner(chi, z.pack(s))) % z.p)) % z.p) == t["hash"]:
                            return (s == w.shares[0]).all()
    A = np.zeros((z.n * len(eqs), z.values + z.n * len(var)), np.int64)
    for e, (terms, _) in enumerate(eqs):
        for c, m in terms.items():
            m = np.eye(z.n, dtype=np.int64) if isinstance(m, int) else m
            A[z.n * e:z.n * e + z.n, c:c + m.shape[1]] = m
    s = solve(A, np.concatenate([v for _, v in eqs]), z.p, z.values)
    return s is not None and (s == w.shares[0]).all()


def copied_seed(w, how):
    """Two copies of the verifier, from its start on. One shows the first seed, and the prover then binds a false share toward the other. The copies draw the same seed, or draw apart."""
    w.deal(2, {1})
    w.session()
    c, source = Liar(w), w.rng.bit_generator
    other = twin(c.h)
    c.bind(c.s)
    early = source.state
    c.seed()
    c.h = other
    c.bind(c.false, c.pad + c.nu + c.true() - c.true(c.false))
    late = source.state
    source.state = early if how == "same" else late
    r = c.seed()
    source.state = late if how == "same" else source.state
    return bool(r and c.show() and c.last(c.tau(c.nu)) and c.opens())


def copied_tests(w, how):
    """Each of 32 copies of the verifier takes one test on half of one session digit, and ends at a miss. The process that is left then takes a false value. With how = "one" all tests go to one process."""
    h, d = w.deal(2, {1})[0], [0] * 8
    w.session()
    for t, k in itertools.product(range(8), range(4)):
        r = (twin(h) if how == "copies" else h).probe(frm=1, sets=[set(range(16))] * t + [{x for x in range(16) if x >> k & 1}])
        if not r:
            return False
        d[t] += r["hits"][-1] << k
    return opens_with(w, d)


def searched(w):
    """A false delta in each of four sessions, and a search over the field for the nu under the hash. The field has 257^2 elements."""
    z, rows, w.calls_made = PAIR, [], 0
    j, h = w.deal(2, {1}, z)
    eye = np.eye(z.n, dtype=np.int64)
    for _ in range(4):
        w.session()
        h.trees(frm=0), j.bind(to=1)
        seed = h.fresh()
        r = j.show(frm=1, seed=seed)
        chi, g, K = z.weights((w.count, 0, 1), seed)[0], z.gadget((w.count, 0, 1), seed, z.m), h.rec["K"][0]
        known = z.inner(chi, K[:-1]) + K[-1] + z.inner(g, w.keys(w.count, 0, 1, "product")[:, :z.n]) + z.mul(h.rec["Delta"], r["y"])
        t = j.tag(frm=1, seed=seed, delta=(h.rec["Delta"] - z.turn(g, h.b[0]) + eye[0]) % z.p)
        for nu in itertools.product(range(z.p), repeat=z.n):
            w.calls_made += 1
            if digest(h.label(0, 1), (known + nu) % z.p) == t["hash"]:
                rows.append((np.concatenate([*(z.mat(e) for e in chi)], 1)[:, :z.values], (r["y"] - nu) % z.p))
                break
    s = solve(np.concatenate([np.concatenate([a, eye], 1) for a, _ in rows]), np.concatenate([v for _, v in rows]), z.p, z.values)
    return s is not None and (s == w.shares[0]).all()


def honest(w, T=3, z=SMALL):
    """All pairs pass in two sessions, and each value of each share opens under the keys that stay."""
    ps = w.deal(T, (), z)
    for _ in range(2):
        w.session()
        if not all(run(j, h) for j in ps for h in ps if j is not h):
            return False
        for j, h in itertools.permutations(ps, 2):
            M, D = z.join(j.P[h.name]["M"][:, :z.values]), z.join(np.array(h.d))
            if ((h.ok[j.name] + D[:, None] * w.shares[j.name] - M) % z.p).any() or not h.opened(frm=j.name, place=1, value=int(w.shares[j.name][1]), tag=M[:, 1]):
                return False
    return True
