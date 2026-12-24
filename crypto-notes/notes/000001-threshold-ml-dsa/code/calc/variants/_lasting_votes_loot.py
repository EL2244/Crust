"""What a coalition draws from the messages that it has seen, for lasting_votes_inputs.py. It reads messages, the states of corrupt parties, and the public digests and picks of each vote.
It tries each of its moves in each run, whichever rules the parties keep."""
from _fips204 import intt, ntt
from _lasting_votes_collect import *


class Loot(Public):
    """Bodies, labels, seeds, offsets and responses that follow from the view."""

    def reset(W): W.sig_, W.dp, W.delta, W.B, W.z, W.done, W.c, W.walked, W.zs, W.raw = {}, {}, {}, {}, {}, set(), {}, set(), {}, {}
    def mine(W, a): return [W.p[c] for c in W.C if W.p[c].has(a)]

    def polys(W):
        """The polynomial of the second lock for each digest that opens, from T rows or from six rows of each of f + 1 parties."""
        d, by, out = W.d, {}, {}
        for u, i, n, v in W.locks:
            by.setdefault((u, n["d2"]), {})[i] = v
        for (u, d2), vs in by.items():
            rows = {c: mix(d2, W.p[c].shares[u][1]["rows"]) for c in W.C} | {i: v["row"] for i, v in vs.items()}
            for i in W.H if len(rows) < d.T else ():
                seen = [(e, x[i]["row"]) for (t, e), x in by.items() if t == u and i in x]
                got = len(seen) > MULT and solve([[1] + stream([F] * MULT, "multipliers", e) for e, _ in seen], [r for _, r in seen], F)
                if got and len(got) == MULT + 1:
                    rows[i] = mix(d2, [[int(x) for x in got[k]] for k in range(MULT + 1)])
            out[u, d2] = at(dict(list(rows.items())[:d.T]), 0) if len(rows) >= d.T else None
        return out

    def seeds(W, a, i, b):
        S = W.sig_.get((a, b)) or (a, 1 - b) in W.sig_ and a[0] in W.dp and plus(W.sig_[a, 1 - b], times([2 * b - 1], W.dp[a[0]]))
        return ev(S, i) if S else None

    def learn(W, a, S):
        for b in (0, 1):
            if sum(W.seed_hash(a, j, b, ev(S, j)) == h[b] for (e, j), h in W.hashes.items() if e == a and j in W.H) > W.d.f:
                W.sig_[a, b] = S
                if (a, 1 - b) in W.sig_:
                    W.dp[a[0]] = plus(W.sig_[a, 1], times([-1], W.sig_[a, 0]))

    def bodies(W):
        d, psi, trial = W.d, W.polys(), {}
        def store(a, ch, B): W.done.update((a, ch[2], i) for i in B); W.c[ch[2]] = ch; W.B.setdefault(a, {}).setdefault(ch[2], {}).update(B)
        for u, i, n, v in W.locks:
            key = psi[u, n["d2"]]
            pay = next((x for x in [v["ct"]] + ([v["ct"] ^ pad(n["d2"], v["salt"], i, ev(key, i), len(v["ct"]))] if key else []) if (W.body(x, 1) < d.mods).all()), None)
            if pay is None:      # it reads the vote as it stands and under the key, and a payload under a pad is out of range
                continue
            for m, (a, ch) in enumerate(n["used"], 1):
                seeds = [W.seeds(e, i, 0) for e, _ in n["used"][:m - 1] if e]
                if a:
                    W.bare.setdefault(a, {}).setdefault(ch[2], {})[i] = W.body(pay, m)[:d.n]
                if a and None not in seeds[-1:] and (a, ch[2], i) not in W.done:
                    b = {i: d.parts((W.body(pay, m) - W.key(n["d2"], m, i, seeds[-1:] if None in seeds else seeds)) % d.mods) + (n["d2"], m)}
                    trial.setdefault((a, ch[2]), (ch, {}))[1].update(b) if None in seeds else store(a, ch, b)
        for (a, ct), (ch, B) in trial.items():      # bodies read with the last seed alone count if their points of v fit
            pts = {c.i: c.point(a, ch) for c in W.mine(a)} | {i: b[0] for i, b in B.items()}
            if len(pts) > d.f + 1 and all(at({j: int(pts[j][k]) for j in list(pts)[:d.f + 1]}, i, p) == x[k] for k, p in enumerate(d.primes) for i, x in pts.items()):
                store(a, ch, B)

    def offsets(W, group, guess):
        """Delta(0, Y) for each prime that the bodies of a group fix. Guess 0 reads one attempt, guess 1 takes Xi of degree f, and guess 2 takes one Xi for a batch."""
        d, C, a0 = W.d, W.C, group[0]
        cs_, eq = W.mine(a0), [(i, b) for a in group for x in W.B[a].values() for i, b in x.items()]
        mark = (guess, a0, len(cs_), len(eq))
        for k, p in enumerate(d.primes if len(cs_) == d.f and mark not in W.walked else ()):
            W.walked.add(mark)
            Z, dr = zero_at(C, p), {c.i: c.batches[a0[0]]["dr"][k] for c in cs_}
            xr, free = {c.i: c.own(a0)["xr"][k] for c in cs_}, 1 if guess == 1 else d.f + 1
            got = solve([[ev(Z, i, p) * b[0][k]] + [ev(Z, i, p) * i**e for e in range(free)] for i, b in eq], [b[1][k] - at(dr, i, p) * b[0][k] - at(xr, i, p) for i, b in eq], p)
            if got is None and guess:
                break
            if got and 0 in got:
                W.delta.setdefault((a0[0], guess), {})[k] = (at(dr, 0, p) + ev(Z, 0, p) * got[0].astype(np.int64)) % p

    def rows_of(W, a, ct, delta):
        """The rows that tables and sums give for the bodies on one challenge, with these offsets."""
        d, ch, B = W.d, W.c[ct], dict(W.B[a][ct])
        for c in W.mine(a):
            v = c.point(a, ch)
            B[c.i] = (v, (c.batches[a[0]]["dr"] * v[:, None, None] + c.own(a)["xr"]) % d.pr[:, None, None])
        if len(B) < d.T or a not in W.posts:
            return
        S = list(B)[:d.T]
        v, keys = d.crt([at({i: int(B[i][0][k]) for i in S[:d.f + 1]}, 0, p) for k, p in enumerate(d.primes)]), {}
        for g in d.speakers(a):
            lab = np.array([at({i: ev_small(d, B[i][1], g)[k] for i in S}, 0, p) for k, p in enumerate(d.primes)])
            known = {k: sum(x[:, e] * g**e for e in range(d.f + 1)) % d.primes[k] for k, x in delta.items()}
            last, off = walk(d, a, g, W.posts[a][g]["table"], lab, v, known)
            k0 = v * d.G // d.M
            keys[g] = {k: top(a, g, k, (last + (k - k0) * off.get(d.n - 1, 0 * last)) % d.G) for k in (range(d.G) if d.n - 1 in off else [k0])}
        for k in set.intersection(*(set(x) for x in keys.values())):
            W.learn(a, at({g: plus(W.posts[a][g]["vals"][k], times([-1], cover(d, a, g, k, keys[g][k]))) for g in keys}, 0))

    def loot(W):
        d = W.d
        size, last = lambda: (len(W.sig_), len(W.done), sum(map(len, W.delta.values())), len(W.dp), len(W.answers), len(W.locks)), None
        while last != size():
            last = size()
            W.bodies()
            for c in W.C:
                for dg, B in W.p[c].batches.items():
                    W.delta.setdefault((dg, 0), {}).update({k: B["dr"][k] for k, p in enumerate(d.primes) if c % p == 0})
            for a in W.B:
                W.offsets([a], 0), W.offsets([a], 1), W.offsets([e for e in W.B if e[0] == a[0]], 2)
                for ct, guess in itertools.product(W.B[a], range(3)):
                    delta = W.delta.get((a[0], guess), {})
                    mark = (a, ct, guess, len(W.B[a][ct]), len(delta))
                    mark in W.walked or (delta or not guess) and W.rows_of(a, ct, delta)
                    W.walked.add(mark)
            for a, x in W.answers:
                for k in range(d.G) if len(W.mine(a)) == d.f else ():
                    W.learn(a, at({c.i: c.own(a)["R"][k] for c in W.mine(a)} | {x["i"]: x["R"]}, 0))
            for a, by in W.B.items():
                for ct, B in by.items():
                    pts = {i: (b[2] - W.veil(b[3], b[4], i, W.seeds(a, i, 1))) % Q for i, b in B.items() if W.seeds(a, i, 1) is not None}
                    [W.zs.setdefault((a, i), {}).update({ct: x}) for i, x in pts.items()]
                    own = {c.i: (c.own(a)["y"] + cs(W.c[ct][3], c.share)) % Q for c in W.mine(a)}
                    for into, got in ((W.z, pts | own), (W.raw, {i: b[2] for i, b in B.items()} | own)):      # raw holds the shares as if they had no cover
                        if len(got) >= d.f + d.kappa:
                            into.setdefault(a, {})[ct] = d.unpack(dict(list(got.items())[:d.f + d.kappa]))
        return W

    def responses(W): return list(W.loot().z.items()) + list(W.raw.items())

    def divide(W, x, c): h = ntt(c % Q); return centre(intt(ntt(x % Q) * np.array([pow(int(e), -1, Q) for e in h]) % Q), Q) if h.all() else None

    def falls(W):
        """True if two responses or shares of responses on one nonce, or one response on a known nonce, give s1."""
        zs = W.responses()
        pairs = [(x - y, W.c[c][3] - W.c[e][3]) for _, z in zs for (c, x), (e, y) in itertools.combinations(z.items(), 2)]
        pairs += [(x - W.known_y[a], W.c[c][3]) for a, z in zs if a in W.known_y for c, x in z.items()]
        shares = {c: W.p[c].share for c in W.C} | {i: W.divide(x - y, W.c[c][3] - W.c[e][3]) for (a, i), z in W.zs.items() for (c, x), (e, y) in itertools.pairwise(z.items())}
        shares = dict([x for x in shares.items() if x[1] is not None][:W.d.f + W.d.kappa])
        return any(same(W.divide(x, c), S1) for x, c in pairs) or len(shares) == W.d.f + W.d.kappa and same(centre(W.d.unpack(shares), Q), S1)
