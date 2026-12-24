"""Rows, arithmetic, ideal parts and the observer for glaze_counted_toy.py."""
from itertools import combinations

import numba

from _few import rime
from _inputs_kit import *

ST, ML = rime("_steer"), rime("_mldsa")
ST.FILTER[65] = 1001  # Glaze's test of admissible challenges
PS, Q, P1, P = ML.SETS[65], ML.Q, 2**20 - 3, 2**31 - 1
COS = np.array([round(2**48 * np.cos(np.pi * i / 256)) for i in range(512)], np.int64)[np.outer(2 * np.arange(128) + 1, np.arange(1, 128)) % 512]
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
row = lambda T, N, form, U=400, pools=1, most=12, K=2: dict(T=T, N=N, form=form, U=U, pools=pools, most=most, K=K, lanes=2)
ROWS = {1: row(3, 6, "early"), 2: row(3, 6, "late"), 3: row(3, 6, "late", 6000), 4: row(4, 7, "early"), 5: row(4, 7, "late"), 6: row(4, 7, "late", 6000),
        7: row(4, 7, "early", 1500, 2, 24, 3), 8: row(4, 7, "late", 1500, 2, 24, 3), 9: row(3, 6, "early", 6000, 2, 24), 10: row(3, 6, "late", 6000, 2, 24)}
D = 12  # N - T + 1 = 4 on each row


def mask(S): return sum(1 << j for j in set(S))
def num(*a): return int.from_bytes(flow(16, *a), "little")
def ball(ct): return ML.sample_in_ball(PS, ct)
def served(d, r): return set(d["sets"]) or {mask(S) for S in combinations(range(r["N"]), r["T"])}
def class_digest(rows, sets): return H("cd", [(r, ROWS[r]) for r in rows], sets)


def charge(c):
    """The charge of rule (N2), in integers."""
    u = ML.times(c, np.concatenate([c[:1], -c[:0:-1]]))
    return ((u[0] << 48) + 2 * COS @ u[1:128] + 2**15 + 2**32 - 1) >> 32


def weight(i, S, m):
    w = 1
    for j in S:
        w = w * (j + 1) * pow(j - i, -1, m) % m if j != i else w
    return w


class Light:
    """One coefficient as a linear form. Rests, images and scores are hashes."""
    size, level, width, tries = 4, 5, 8, 16

    def __init__(a, net): a.net = net

    def make(a, key, r, seeds, false):
        f = [Lin(7)] * r["T"] if false else [a.net.secret(1)[0], *a.net.stream(key, r["T"] - 1, "coefficient")]
        return H("pk", key), b"", [sum((v * pow(i + 1, d, PRIME) for d, v in enumerate(f)), Lin()) for i in range(r["N"])]

    def check(a, r, salt, i, S, body):
        x = H("rest", salt, i, mask(S), body["own"], body["seeds"])
        return x if x[0] % 32 else None

    def scaled(a, i, S, share, right): return share * (D * weight(i, S, PRIME))
    def coin(a, x): return x % 16
    def score(a, kappa, at, ct): return num("score", at, ct) % 5 - 2

    def nonce(a, t, at, coins, honest):
        y = a.net.stream(coins, 1, "nonce")[0]
        a.net.weak.update(y.c if honest else ())
        return y, np.frombuffer(flow(8, "image", coins), np.uint16).astype(np.int64) % 2048

    def steer(a, pub, file, mu, x, T):
        for n in range(a.tries):
            ct = flow(48, "pick", file, mu, x, n)
            if ST.admissible(PS, ball(ct)):
                return ct, None

    def factor(a, ct): return num("c", ct) % (PRIME - 1) + 1
    def pad(a, key, label): return a.net.stream(key, 1, "mask", label)[0]
    def respond(a, y, ct, scaled, masks): return y + scaled * (a.factor(ct) * pow(D, -1, PRIME)) + masks
    def combine(a, pub, pick, z, msg): return True


class Real:
    """ML-DSA-65, on copies for single parties and pairs with the weights of row 178, in floating point and with plain steering."""
    size, level, width, n1, n = 1536, 64, 224, 1280, 2816
    rho, alpha = np.repeat([7.2, 1.475], [1280, 1536]), {1: np.repeat([26.37, 21.35], [1280, 1536]), 2: np.repeat([18.97, 15.36], [1280, 1536])}
    g22, B, omega = 641147, 0.08, 0.02
    var = np.repeat([115000**2 / 4 - 256, (20250**2 - 4 * 4092**2 / 12) / 4 - 256], [5, 6])[:, None]

    def __init__(a, net): a.net, a.keys = net, {}
    def rng(a, *x): return np.random.default_rng(num(*x))
    def copy(a, salt, G, root): return np.rint(32 * a.rho * np.sqrt(a.alpha[len(G)]) * a.rng("copy", salt, G, root).standard_normal(a.n)).astype(np.int64)

    def make(a, key, r, seeds, false):
        own, salt = seeds
        s = sum((a.copy(salt, (i,), own[i]) + np.rint(128 * 8**.5 * a.rng("psi", key, i).standard_normal(a.n)).astype(np.int64) + 64) // 128 for i in range(r["N"]))
        seed = H("rho", key)
        t1, t0 = ML.power2round((ML.mat_vec(ML.expand_a(PS, seed), s[:a.n1], ML.ZETAS) + s[a.n1:]) % Q)
        f = [s[:a.n1]] + [a.rng("coefficient", key, d).integers(0, P1, a.n1) for d in range(1, r["T"])]
        return ML.pk_encode(seed, t1), (t1, t0), [sum(v * pow(i + 1, d, P1) % P1 for d, v in enumerate(f)) % P1 for i in range(r["N"])]

    def check(a, r, salt, i, S, body):
        w = {0: (1 << 24) + D * a.g22, 1: D * a.g22}
        x = ((3 << 24) - 3 * D * a.g22) * a.copy(salt, (i,), body["own"]) + sum(w[j in S] * a.copy(salt, tuple(sorted((i, j))), k) for j, k in body["seeds"].items())
        x = fft(((x + 2**28 >> 29) / D).reshape(11, 256))
        gamma = (abs(x)**2 / a.var).sum(0)
        kappa = np.sqrt(gamma / (1 - a.omega))
        return (x, gamma, kappa) if 49 * (kappa**2).mean() + 44.76 * (kappa**2).std() <= a.B**2 else None

    def scaled(a, i, S, share, right): return share * (D * weight(i, S, P1 if right else Q) % P1) % P1
    def coin(a, x): return int(-64 * np.log((x % 2**53 + 1) / 2**53))
    def latent(a, at): return a.rng("latent", at).standard_normal(257)

    def score(a, kappa, at, ct):
        g, k = a.latent(at), ifft(kappa[2] * fft(ball(ct)))
        return int(np.rint(64 * (-k @ g[:256] - np.sqrt(a.B**2 - k @ k) * g[256] - a.B**2 / 2)))

    def public(a, pub):
        if pub[0] not in a.keys:
            a.keys[pub[0]] = ST.Key(PS, ML.expand_a(PS, pub[0][:32]), pub[1][1], 20250, outer=4, flips=6)
        return a.keys[pub[0]]

    def nonce(a, t, at, coins, honest):
        (x, gamma, kappa), r = t["kappa"], a.rng("nonce", coins)
        n0 = r.standard_normal((11, 256)) * np.sqrt(a.var)
        pull = fft(a.latent(at)[:256]) / kappa - (1 - np.sqrt(1 - gamma / kappa**2)) / gamma * (x.conj() * fft(n0) / a.var).sum(0)
        y = np.rint(n0 + ifft(x * pull) + 16 * r.standard_normal(n0.shape)).astype(np.int64).ravel()
        return y[:a.n1], (ML.mat_vec(a.public(t["pub"]).ahat, y[:a.n1], ML.ZETAS) + y[a.n1:]) % Q // 4092 % 2048

    def steer(a, pub, file, mu, x, T):
        pick = ST.steer(a.public(pub), mu, (x * 4092 + T * 2046) % Q)
        return pick and (pick[2], pick)

    def pad(a, key, label): return a.rng("mask", key, label).integers(0, P1, a.n1)
    def respond(a, y, ct, scaled, masks): return (y + ML.times(ball(ct), scaled * pow(D, -1, P1) % P1) + masks) % P1

    def combine(a, pub, pick, z, msg):
        shift, w1, ct, c = pick[1]
        z = (sum(z) + shift + P1 // 2) % P1 - P1 // 2
        sig = ST.combine(PS, a.public(pub).ahat, pub[1][0], w1, ct, c, z % Q)
        return bool(sig) and ML.stock_verify(PS, pub[0], b"", msg, sig) and not ML.stock_verify(PS, pub[0], b"", msg + b"x", sig)


class World(Net):
    """The ideal parts: a log of hash inputs, the seal, the coins of the engine and the proofs of scores."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.pre, n.boxes, n.opened, n.weak, n.fail, n.inner, n.ar, n.kappa = {}, {}, set(), set(), False, n.rng.bytes(32), None, {}

    def h(n, kind, *a):
        d = H(kind, *a)
        n.pre.setdefault(d, wire(a))
        return d

    def seal(n, ek, coins, ad, body):
        ct, ss = n.encaps(ek, coins)
        n.boxes[H("box", ss, ad)] = (ss, ad, wire(body))
        return ct, H("box", ss, ad)

    def unseal(n, dk, ct, box, ad):
        ss, a, body = n.boxes.get(box, (None, None, None))
        return wire(body) if ss == n.decaps(dk, ct) and a == ad else None

    def coins(n, sid, a, T):
        """Shares of the exponential and of the mask of its link, by place."""
        e = [num(n.inner, sid, a, j) % P for j in range(T - 1)]
        return e + [(n.ar.coin(num(n.inner, sid, a)) - sum(e)) % P], [num(n.inner, sid, a, j, "mu") % P for j in range(T)]

    def linked(n, sid, lam, links, T): return all(x == sum(m + lam * e for e, m in zip(*n.coins(sid, a, T))) % P for a, x in enumerate(links))

    def prove(n, stmt, leaf):
        """A proof exists only if the values in the leaf meet the statement."""
        content, j, a, ct, o, l, toss, record = stmt
        ctx, at, way, e, mu, kappa = n.pre[leaf]
        if at == a and (mu + num(toss) % P * e - l) % P == 0 and (o - e - n.ar.score(n.kappa[kappa], (way, toss, a), ct)) % P == 0:
            return H("proof", n.inner, stmt, leaf)

    def holds(n, proof, stmt, leaf): return proof == H("proof", n.inner, stmt, leaf)
    def pads(n, sid, j, b, seed, k): return np.random.default_rng(num("pad", sid, j, b, seed, k)).integers(0, 2048, n.ar.size)

    def beyond(n, allowed):
        """True if the view holds a form in the key or in honest nonces, under no hidden mask, that whole releases do not span."""
        while new := [b for b, (ss, _, _) in n.boxes.items() if b not in n.opened and ss in n.close()]:
            n.opened.update(new)
            n.show([n.boxes[b][2] for b in new])
        known = n.close()
        hidden, pivots = {v for (k, _, _), v in n.var.items() if k not in known}, {}
        rank = lambda v: (0 if v not in hidden else 1 if v in n.weak else 2, v)

        def add(form):
            r = {k: v for k, v in form.c.items() if k in hidden or k in n.keyvars}
            while r:
                lead = max(r, key=rank)
                if lead not in pivots:
                    inv = pow(r[lead], -1, PRIME)
                    pivots[lead] = {k: v * inv % PRIME for k, v in r.items()}
                    return rank(lead)[0] < 2
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        [add(f) for f in allowed]
        return any([add(f) for f in n.forms])


class Seen:
    """The observer. It hears the events of honest parties, reads the true row and the log, and names each claim that fails. No party reads it."""

    def __init__(o, net, r, sets, honest):
        o.net, o.r, o.sets, o.honest, o.g, o.pub, o.bodies = net, r, sets, set(honest), None, None, []
        o.bad, o.approved, o.allowed, o.used, o.signed, o.most = set(), set(), [], set(), 0, 0
        o.info, o.opened, o.ready, o.bound, o.behind, o.cm, o.said, o.dropped, o.closed, o.freed, o.sums, o.once = {}, {}, {}, {}, {}, {}, {}, set(), set(), set(), {}, set()

    def H(o, sid): return set(o.info[sid][0]) & o.honest
    def flag(o, claim, broken=True): o.bad.update([claim] if broken else [])

    def single(o, *event):
        o.flag("twice", event in o.once)
        o.once.add(event)

    def count(o):
        r, used = o.r, {}
        for sid, (S, size) in o.info.items():
            tossed = sid in o.ready or any(s == sid and who >= o.H(sid) for (s, _), who in o.opened.items())
            if any(s == sid and o.complete(s, b) for s, b in o.bound) or r["form"] == "early" and tossed:
                used[mask(S)] = used.get(mask(S), 0) + 1
                o.flag("attempts", size > r["most"])
        o.flag("pools", any(x > r["pools"] for x in used.values()))

    def opens(o, i, sid, S, size, dg):
        o.info[sid] = S, size
        o.opened.setdefault((sid, dg), set()).add(i)
        o.count()

    def passes(o, sid, dg, entries, secrets, toss, mine):
        """A pool is ready. Its list must be complete, and each secret of the toss must be the one under its commitment."""
        o.ready[sid] = [e[0] for e in entries], toss
        fixed = len(entries) == len(secrets) == len(o.info[sid][0]) and all(o.net.pre.get(e[1]) == (sid, j, x) for j, e, x in zip(o.info[sid][0], entries, secrets))
        o.flag("toss", not (o.opened[sid, dg] >= o.H(sid) and fixed and mine in entries))
        o.count()

    def complete(o, sid, b):
        at = o.bound.get((sid, b), {})
        return set(at) >= o.H(sid) and len(set(at.values())) == 1 and o.behind[sid, b, min(at.values())] is not None

    def binds(o, i, sid, b, content, e):
        if (sid, b, content) not in o.behind:
            pads, root = o.net.pre.get(e, (None, None))
            cms, leaves = o.net.pre.get(pads), o.net.pre.get(root)
            good = cms and leaves and all(cms[0][x] == o.cm.get((sid, b, j)) for x, j in enumerate(o.info[sid][0]) if j in o.honest) and all(c in o.net.pre for c in cms[0])
            o.behind[sid, b, content] = ([o.net.pre[c][3] for c in cms[0]], [o.net.pre.get(x) for x in leaves[0]]) if good else None
        o.bound.setdefault((sid, b), {})[i] = content
        o.count(), o.lanes()

    def drops(o, i, sid, b):
        o.dropped.add((sid, b))
        o.lanes()

    def lanes(o):
        waiting = {}
        for sid, b in o.bound:
            if o.complete(sid, b) and (sid, b) not in o.freed:
                if (sid, b) in o.dropped or len({x[0] for x in o.said.get((sid, b), {}).values()}) > 1:
                    o.closed.add((sid, b))
                else:
                    waiting[sid, b % o.r["lanes"]] = waiting.get((sid, b % o.r["lanes"]), 0) + 1
        o.most = max([o.most, *waiting.values()])
        o.flag("lanes", o.most > 1)

    def answers(o, i, sid, b, label, k, ct, mu, y, file):
        n, S, said = o.net, o.info[sid][0], o.said.setdefault((sid, b), {})
        o.single("answer", i, sid, b)
        said[i] = label, y
        if all(j in said and said[j][0] == label for j in o.H(sid)):
            o.flag("closed", (sid, b) in o.closed)
            o.freed.add((sid, b))
            o.signed += 1
            o.flag("set", mask(S) not in o.sets or len(S) != o.r["T"])
            o.flag("message", mu not in o.approved)
            o.sums[sid] = o.sums.get(sid, 0) + abs(fft(ball(ct))[:128])**2
            o.flag("ledger", o.sums[sid].max() > o.r["U"] + 1e-6)
            true = o.complete(sid, b) and o.behind[sid, b, o.bound[sid, b][i]]
            if true and true[1][k]:
                x = (true[1][k][3] - sum(n.pads(sid, j, b, s, k) for j, s in zip(S, true[0]))) % 2048
                o.flag("pick", (n.ar.steer(o.pub, file, mu, x, len(S)) or [None])[0] != ct)
            else:
                o.flag("pick")
            nodes, toss = o.ready[sid]
            leaves = [n.pre.get(n.pre.get(x[b], (0, {k: 0}))[1][k]) for x in nodes]
            a = b * o.r["K"] + k
            total = sum(n.coins(sid, a, len(S))[0]) + sum(n.ar.score(n.kappa[x[5]], (x[2], toss, a), ct) for x in leaves) if all(leaves) else -1
            o.flag("window", not n.ar.level <= total % P < n.ar.level + n.ar.width)
            if isinstance(y, Lin) and not o.used & (ys := {v for j in o.H(sid) for v in said[j][1].c}):
                o.used |= ys
                o.allowed.append(sum(said[j][1] for j in o.H(sid)) + Lin({n.keyvars[-1]: n.ar.factor(ct)}))
        o.lanes()

    def broken(o):
        o.flag("key", isinstance(o.net.ar, Light) and o.net.beyond(o.allowed))
        return o.bad
