"""Parties for the toys on Tables A to C of proofs/glaze-block-keys.md: a dealer, holders with hosts and stores, key generation and outsiders.

The pool is ideal, and blocks take the steps of _glaze_inputs.py with a proof from each other signer. With Forms a draw is three variables (value, fraction
and image), and the world keeps its variance and the real sums that shares and rests make of it. With Vectors all values have ML-DSA-87's full size.
"""
from fractions import Fraction

from _block_keys import KEYS, Key
from _glaze_inputs import *

SMALL = Key((3, 4), 5, """
0 0 2.2 | 256 0 0 | 0 0 0
0 1 3.1 | 256 115 | 12 0 0
0 2 2.5 | 256 | 0 0 0
1 1 4.2 | 256 7 5 | 0 8.3 0
1 2 3.3 | 256 137 | 8.8 0 0
1 3 2.3 | 256 | 0 0 0""")
NAT = LN2 / np.log(2)
ones = lambda x: np.bitwise_count(x).astype(np.int64)
bits = lambda xs: sum(1 << x for x in set(xs))


def constants(key, top, *rows):
    """One list of constants. A row is two deviations, B, the level in nats, the chain and the size of a block. cap bounds the variance of a rest in Forms."""
    T, N = key.t, sum(key.n)
    fam = tuple((b, u, key.alpha[f], tuple(int(key.weight[key.place(b, k), f]) for k in range(u + 1, key.n[b] + 1)), dict(key.nu[f])) for f, (b, u) in enumerate(key.family))
    cap = {T: max(v for v, _ in key.kinds(0.663)), N: max(key.rest(b, top, 0.663, key.n[b])[0] for b in (0, 1))}
    row = {c: dict(T=c, N=N, f=c - 1, dev=x[:2], B=x[2], level=round(x[3] * NAT), n=x[4], K=x[5], cap=round(1.1 * float(cap[c]), 3)) for c, x in zip((T, N), rows)}
    return dict(T=T, N=N, n=key.n, rho=(1.0, 0.663), r=10, fam=fam, top=(top, T - top), rows=row)


BUILD = {(5, 7): constants(SMALL, 2, (100000, 18000, 0.066, 1.45, 9, 4), (100000, 18250, 0.052, 1.32, 9, 4)),
         (7, 10): constants(KEYS[7, 10], 3, (100000, 18250, 0.0773, 1.972, 11, 7), (102500, 19250, 0.0612, 1.841, 11, 6)),
         (13, 19): constants(KEYS[13, 19], 6, (107500, 21500, 0.1097, 3.753, 16, 44), (107500, 20500, 0.0718, 2.972, 14, 20)),
         (17, 25): constants(KEYS[17, 25], 8, (115000, 23250, 0.1275, 4.960, 20, 147), (112500, 21500, 0.0803, 3.806, 17, 46))}
ROWS.clear()
ROWS.update({(c, x["N"]): row for x in BUILD.values() for c, row in x["rows"].items()})


class Plan:
    """All that a role forms from a description: entries, holders, levels, pairs of sizes, places of weights and rests."""

    def __init__(p, d):
        c, p.B = d["const"], [tuple(x) for x in d["blocks"]]
        p.c, p.d, p.T, p.N, p.L = c, d, c["T"], c["N"], lcm(*range(1, c["N"] - c["T"] + 2))
        p.levels = [(k, p.T - k) for k in range(p.T - c["n"][1], c["n"][0] + 1)]
        p.pairs = {x: x for x in p.levels} | ({tuple(c["n"]): c["top"]} if d["every"] else {}) | c.get("pairs", {})
        p.pieces = [(f, U) for f, (b, u, *_) in enumerate(c["fam"]) for U in combinations(p.B[b], u) if u < len(p.B[b])]
        p.entries = p.pieces + [(None, x) for x in combinations(range(1, p.N + 1), 2)]
        p.holders = [x if f is None else tuple(j for j in p.B[c["fam"][f][0]] if j not in x) for f, x in p.entries]
        p.mine = {i: [m for m, h in enumerate(p.holders) if i in h] for i in range(1, p.N + 1)}

    def block(p, i): return next((b for b in (0, 1) if i in p.B[b]), None)
    def row(p, pair): return p.c["rows"].get(sum(pair), p.c["rows"][p.T])
    def sends(p, i): return [(j, m) for j in range(1, p.N + 1) if j != i for m in p.mine[i] if min(p.holders[m]) == i and j in p.holders[m]]
    def rests(p, i): return [] if p.block(i) is None else [(x, S) for x in p.pairs for S in combinations(p.B[p.block(i)], x[p.block(i)]) if i in S]

    def weight(p, f, k):
        u, w = p.c["fam"][f][1], p.c["fam"][f][3]
        return w[k - u - 1] if u < k <= u + len(w) else 0

    def places(p):
        return [(x, f, g, a) for x in p.pairs for f, (b, u, _, _, nu) in enumerate(p.c["fam"]) for g in nu for a in range(1, g + 1) if a <= x[b] and g - a <= p.c["n"][b] - x[b]]

    def groups(p, i):
        """The groups of i with a variance, and those at which the description holds a weight all the same."""
        b, sizes = p.block(i), {(f, g) for f, x in enumerate(p.c["fam"]) for g in x[4]} | {(f, g) for _, f, g, _ in p.d["beta"]}
        return [(f, G) for f, g in sorted(sizes) if p.c["fam"][f][0] == b for G in combinations(p.B[b], g) if i in G]

    def sums(p, i, want):
        """For each triple (pair, level, S_b): integer weights of pieces and level noises in the share, and of groups in the rest. Last, the pieces of each group."""
        b, mine, gs = p.block(i), [m for m in p.mine[i] if m < len(p.pieces)], p.groups(i)
        U, fam = np.array([bits(p.pieces[m][1]) for m in mine], np.int64), np.array([p.pieces[m][0] for m in mine], np.int64)
        S, lack = np.array([bits(x[2]) for x in want], np.int64), np.array([p.c["fam"][f][1] for f in fam], np.int64)
        split = p.L // ones(S[:, None] & ~U)
        w = {k: np.array([p.weight(f, k) for f in range(len(p.c["fam"]))])[fam] for k in {x[1][b] for x in want}}
        G, beta = np.array([bits(x) for _, x in gs], np.int64), np.zeros((len(want), len(gs)), np.int64)
        meet = ones(S[:, None] & G)
        for pair in {x[0] for x in want}:
            at_ = np.array([[p.d["beta"].get((pair, f, len(x), a), 0) for a in range(4)] for f, x in gs], np.int64).reshape(-1, 4)
            rows = [r for r, x in enumerate(want) if x[0] == pair]
            beta[rows] = at_[np.arange(len(gs)), meet[rows]]
        top = np.array([x[1][b] for x in want])[:, None] == lack + 1
        return split * np.stack([w[x[1][b]] for x in want]), split * top, beta, (G[:, None] & U == 0) & (np.array([f for f, _ in gs], np.int64)[:, None] == fam)


PLANS = {}
def plan(d): return PLANS.setdefault(H(d), None) or PLANS.__setitem__(H(d), Plan(d)) or PLANS[H(d)]


def squares(d, more=()):
    """Least-squares weights for the estimates, as integers. more lists further places (family, size) whose estimate has no noise."""
    d = dict(d, beta={(x, f, g, a): 0 for x in Plan(dict(d, beta={})).pairs for f, g in more for a in range(1, g + 1)})
    p, out = Plan(d), {}
    for pair, level in p.pairs.items():
        for b in (0, 1):
            S = p.B[b][:pair[b]]
            i = S[min(1, len(S) - 1)]
            if len(S) < pair[b] or not p.groups(i):
                continue
            Cs, _, _, E = p.sums(i, [(pair, level, S)])
            gs, var = p.groups(i), np.array([p.c["fam"][p.pieces[m][0]][2] for m in p.mine[i] if m < len(p.pieces)])
            kinds = sorted({(f, len(G), len(set(G) & set(S))) for f, G in gs})
            M = np.array([[(f, len(G), len(set(G) & set(S))) == k for f, G in gs] for k in kinds], float)
            noise = M @ [p.c["fam"][f][4].get(len(G), 1e-9) for f, G in gs]
            X = M @ E
            w = np.linalg.solve((X * var) @ X.T + np.diag(noise), (X * var) @ (Cs[0] / 256 / p.L))
            out |= {(pair, *k): int(round(x * 2 ** 30)) for k, x in zip(kinds, w)}
    return {k: out.get(k, 0) for k in p.places()} | {k: x for k, x in out.items() if k[1:3] in more}


def describe(size, blocks=None, every=True, more=(), **change):
    c = BUILD[size] | change
    d = dict(form="blocks", programs=H("programs", ""), proof=192, const=c, every=every, blocks=blocks or (tuple(range(1, c["n"][0] + 1)), tuple(range(c["n"][0] + 1, c["N"] + 1))))
    return d | dict(beta=squares(d, more))


class Shapes(Forms):
    rate = 0      # the share of streams on which the sampler fails

    def draw(a, key, label, var, c, fine=False):
        if not var * c["rho"][1]:
            return np.array([Lin()] * 3, object)
        x = a.net.stream(key, 3, label)
        a.net.law.setdefault(next(iter(x[0].c)), (var / 2 ** 20 if fine else var * c["rho"][1] ** 2) / 0.663 ** 2)
        return x

    def real(a, *parts):
        out = {}
        for w, X in parts:
            for t, x in zip(w, X):
                for v in x[0].c if t else ():
                    out[v] = out.get(v, 0) + float(t)
        return out

    def total(a, w, X, by): return sum((int(t) * inv(by) * x for t, x in zip(w, X) if t), np.array([Lin()] * 3, object))

    def split(a, C, X, Z, p):
        out = []
        for s, n, b in zip(*C[:3]):
            share, cut = a.total(s, X[0], 256 * p.L) + a.total(n, X[1], p.L), a.total(b @ C[3], X[0], 2 ** 30) + a.total(b, Z, 2 ** 30)
            true = [(s / 256 / p.L, X[0]), (n / p.L, X[1])]
            out.append(dict(share=share[:1], rest=(share - cut)[:1], real=(a.real(*true), a.real((b @ C[3] / 2 ** 30, X[0]), (b / 2 ** 30, Z)))))
        return out

    def check(a, entries, row):
        var = lambda e: sum((e["real"][0].get(v, 0) - e["real"][1].get(v, 0)) ** 2 * a.net.law[v] for v in e["real"][0].keys() | e["real"][1].keys())
        return [H("kappa", a.net.enc(e["rest"]), row["B"]) if var(e) <= row["cap"] else None for e in entries]

    def levels(a, W, top, X): return [a.total(w, X[0], 256) + a.total(t, X[1], 1) for w, t in zip(W, top)], [a.real((w / 256, X[0]), (t, X[1])) for w, t in zip(W, top)]
    def parts(a, v, A): return [v[0][1:2], v[0][2:3]] + [x[:1] - v[0][:1] for x in v[1:]]
    def hide(a, key, label, kind, wide=24, short=False): return a.net.stream(key, 1, label, kind == 0)      # a fraction and a value modulo q lie in two rings
    def fold(a, x, kind): return x
    def fits(a, x): return all(len(y) == 1 for y in x), True
    def vector(a, total, A): return total[1] - total[0]
    def public(a, key): return dict(pk=H(key["A"], a.net.enc(key["t"])), A=key["A"], t0=H(a.net.enc(key["t"])))
    def mu(a, pk, ctx, msg): return H(pk, ctx, msg)
    def steer(a, key, msg, x, T): return 1 + int.from_bytes(H(key["mu"], key["A"], key["t0"], x), "little") % (P - 1)
    def scaled(a, e, by): return e | dict(share=e["share"] * (by.numerator * inv(by.denominator)), real=({v: t * float(by) for v, t in e["real"][0].items()}, e["real"][1]))


class Full(Vectors):
    """ML-DSA-87. Pieces count steps of 2^-10, level values steps of 2^-18, and shares and rests steps of 1/D. Draws are rounded normals."""

    rate = 0

    def __init__(a, net):
        super().__init__(net)
        a.ps, a.size, a.ring, a.memo = a.ml.SETS[87], (3840, 2048, 1792), (2 ** 18, a.q, a.q), {}
        a.st.FILTER.update({87: 1507})

    def draw(a, key, label, var, c, fine=False):
        name = (key, label, var, c["rho"], fine)      # holders of one seed make equal draws, so each is computed once
        if name not in a.memo:
            a.memo[name] = np.rint(a.rng(key, label).standard_normal(3840) * (256 * sqrt(var) if fine else np.ceil(var * np.repeat(c["rho"], [1792, 2048]) ** 2 * 2 ** 20) ** 0.5)).astype(np.float32)
        return a.memo[name]

    def matrix(a, A): return a.memo.get(A) if A in a.memo else a.memo.setdefault(A, a.ml.expand_a(a.ps, A))
    def image(a, A, x): return (a.ml.mat_vec(a.matrix(A), x[:1792], a.ml.ZETAS) + x[1792:]) % a.q
    def over(a, x, by): return x % a.q * pow(by, -1, a.q) % a.q
    def stack(a, X): return np.array(X, float).reshape(-1, 3840)

    def split(a, C, X, Z, p):
        u, v, out = C[0].any(0) | (C[2].any(0) @ C[3]), C[1].any(0), []      # the draws that count
        X, N = a.stack([x for x, t in zip(X[0], u) if t]), a.stack([x for x, t in zip(X[1], v) if t])
        guess = C[3][:, u].astype(float) @ X + a.stack(Z)
        for r in range(0, len(C[0]), 500):      # each product is exact in double precision
            share = (C[0][r:r + 500, u].astype(float) @ X + C[1][r:r + 500, v].astype(float) @ N).astype(np.int64)
            hi, lo = ((x.astype(float) @ guess).astype(np.int64) * p.L for x in (C[2][r:r + 500] >> 15, C[2][r:r + 500] & 32767))
            cut = (hi >> 7) + ((((hi & 127) << 15) + lo + 2 ** 21) >> 22)
            out += [dict(share=s, rest=(s - t) / (p.L * 2 ** 18), D=p.L * 2 ** 18) for s, t in zip(share, cut)]
        return out

    def var(a, row): return np.repeat([row["dev"][0] ** 2 / row["T"], row["dev"][1] ** 2 / row["T"] - 4092 ** 2 / 12], [7, 8])[:, None] - 256

    def check(a, entries, row):
        var = a.var(row)
        k2 = (abs(a.fft(np.array([e["rest"] for e in entries]).reshape(-1, 15, 256))) ** 2 / var).sum(1) / (1 - max(1200 ** 2 / var[-1, 0], 32 * 941 ** 2 / var[0, 0]))
        k2 = np.maximum(k2, 2.0 ** -20)
        return [np.sqrt(x).tobytes() if 60 * x.mean() + 54.9 * x.std() <= row["B"] ** 2 else None for x in k2]

    def levels(a, W, top, X): return list((np.array(W, float) @ a.stack(X[0]) + np.array(top, float) @ a.stack(X[1])).astype(np.int64)), [{}] * len(W)
    def parts(a, v, A): return [v[0] % 2 ** 18, a.image(A, a.over(v[0], 2 ** 18))] + [a.over((x - v[0])[:1792], 2 ** 18) for x in v[1:]]

    def hide(a, key, label, kind, wide=24, short=False):
        x = a.rng(key, label).integers(0, a.q if kind else 2 ** wide, a.size[kind])
        return x * (np.arange(len(x)) < (2816, 1536, 1280)[kind]) if short else x

    def fold(a, x, kind): return x % a.ring[kind]
    def fits(a, x): return all(len(y) == a.size[min(k, 2)] for k, y in enumerate(x)), all(0 <= y.min() and y.max() < a.ring[min(k, 2)] for k, y in enumerate(x))
    def vector(a, total, A): return (total[1] - a.image(A, a.over(total[0], 2 ** 18))) % a.q

    def public(a, key):
        t1, t0 = a.ml.power2round(key["t"])
        return dict(pk=a.ml.pk_encode(key["A"], t1), A=key["A"], t1=t1, t0=t0)

    def mu(a, pk, ctx, msg): return a.ml.message_hash(pk, ctx, msg)
    def mask(a, key, *label): return a.rng(key, label).integers(0, a.q, 1792)
    def cut(a, x): return x % a.q
    def pad(a, *name): return a.memo.get(name) if name in a.memo else a.memo.setdefault(name, a.rng(*name).integers(0, 2048, 2048))

    def nonce(a, p, g, entry, key):
        var, x, kappa = a.var(key["row"]), a.fft(entry["rest"].reshape(15, 256)), np.frombuffer(entry["kappa"])
        gamma, r = np.maximum((abs(x) ** 2 / var).sum(0), 1e-30), a.rng(p.fresh())
        while True:
            n0 = r.standard_normal((15, 256)) * np.sqrt(var)
            pull = a.fft(np.frombuffer(g)[:256]) / kappa - (1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma * (x.conj() * a.fft(n0) / var).sum(0)
            y = np.rint(n0 + a.ifft(x * pull) + 16 * r.standard_normal((15, 256))).astype(np.int64).ravel()
            w = a.image(key["A"], y)
            if w.max() < a.q - 1:
                return y, w // 4092

    def steer(a, key, msg, x, T):
        name, ask = H(key["A"], key["t0"], key["row"]["dev"]), H(key["mu"], key["A"], key["t0"], x, T)      # steering is public, so equal calls are computed once
        if name not in a.memo:
            a.memo[name] = a.st.Key(a.ps, a.matrix(key["A"]), key["t0"], key["row"]["dev"][1], flips=6)
        if ask not in a.memo:
            a.memo[ask] = a.st.steer(a.memo[name], key["mu"], (4092 * x + 2046 * T) % a.q)
        return a.memo[ask]

    def respond(a, y, c, share, row): return (y[:1792] + a.ml.times(c[3], share)) % a.q

    def combine(a, key, d, c, answers):
        z = (c[0] + sum(answers) - a.ml.times(c[3], (d + a.over(key["phi"][:1792], 2 ** 18)) % a.q)) % a.q
        return a.st.combine(a.ps, a.matrix(key["A"]), a.public(key)["t1"], c[1], c[2], c[3], z)


class Land(World):
    def __init__(n, seed=0, drop=(), real=False):
        super().__init__(seed, drop)
        n.law, n.level, n.truth, n.gs, n.pools = {}, {}, {}, {}, []
        n.alg = Full(n) if real else Shapes(n)


class Role(Party):
    build, must, other, dry = BUILD, Signer.must, "", False      # other: the kind of draw that this build labels in another way

    def sample(s, key, label, var, c, fine=False):
        """A draw. On a stream where the sampler fails, all holders put zero in its place and note the failure."""
        a = s.net.alg
        fails = bool(var) and a.rate and H("fails", key, label)[0] < 256 * a.rate
        s.dry |= bool(fails)
        return a.draw(key, label, 0 if fails else var, c, fine)

    def test(s, d):
        """The test of a description."""
        c, (B1, B2) = d["const"], d["blocks"]
        s.need(form=d["form"] == "blocks", constants=s.build.get((c["T"], c["N"])) == c and d["proof"] in (192, 228), programs=d["programs"] == H("programs", s.other),
               sizes=(len(B1), len(B2)) == c["n"], rising=rising(B1) and rising(B2),
               disjoint=not set(B1) & set(B2), cover={*B1, *B2} == set(range(1, c["N"] + 1)), weight_places=lambda: set(d["beta"]) == set(plan(d).places()), bounded=all(abs(x) <= 2 ** 30 for x in d["beta"].values()))
        return plan(d)

    def draws(s, p, seeds, salt):
        fam = p.c["fam"]
        name = lambda kind, m: (salt, kind + "+" * (s.other == kind) if s.forms("kind label") else 0, p.pieces[m] if s.forms("set label") else 0)
        return [s.sample(x, name("piece", m), fam[p.pieces[m][0]][2], p.c) for m, x in seeds.items()], [s.sample(x, name("level", m), p.c["r"] ** 2, p.c, True) for m, x in seeds.items()]

    def rests(s, p, i, seeds, salt, want):
        """Shares and rests of party i for triples (pair, level, S_b), from its seeds."""
        n, mine = s.net, {m: seeds[m] for m in p.mine[i] if m < len(p.pieces)}
        Z = []
        for f, G in p.groups(i):
            common = [x for m, x in mine.items() if p.pieces[m][0] == f and not set(G) & set(p.pieces[m][1])]
            turn = 0 if s.forms("seed order") else i % max(len(common), 1)
            key = n.join(tuple(common[turn:] + common[:turn]), "noise", (f, G) if s.forms("group name") else 0)
            Z.append(s.sample(key, (salt, "group" + "+" * (s.other == "group"), (f, G) if s.forms("group name") else 0), p.c["fam"][f][4].get(len(G), 0), p.c))
        return n.alg.split(p.sums(i, want), s.draws(p, mine, salt), Z, p)

    def checks(s, p, i, seeds, salt, kid):
        """The key check on all rests of party i. Gives each kappa, and the pairs of sizes at which a rest fails."""
        n, kappa, bad = s.net, {}, set()
        for pair in p.pairs:
            want = [w for w in p.rests(i) if w[0] == pair]
            got = s.rests(p, i, seeds, salt, [(pair, p.pairs[pair], S) for _, S in want]) if want else []
            row = p.row(pair) if s.forms("check row") else p.c["rows"][p.T]
            for w, e, k in zip(want, got, n.alg.check(got, row) if want else ()):
                kappa[w] = k or ZERO
                bad.add(pair) if k is None else "real" in e and row == p.row(pair) and n.checked.update({(kid, i, *w): (k, n.enc(e["share"]), n.enc(e["rest"]))})
        return kappa, bad

    def values(s, p, seeds, salt):
        """What these pieces count at each level, as values and as real sums."""
        block = lambda m: p.c["fam"][p.pieces[m][0]][0]
        W = np.array([[p.weight(p.pieces[m][0], L[block(m)]) for m in seeds] for L in p.levels], np.int64).reshape(len(p.levels), -1)
        top = np.array([[L[block(m)] == p.c["fam"][p.pieces[m][0]][1] + 1 for m in seeds] for L in p.levels], np.int64).reshape(len(p.levels), -1)
        return s.net.alg.levels(W, top, s.draws(p, seeds, salt))

    def shared(s, p, seeds, i, j, salt):
        """Glaze's rule for a pair key, which this form drops: a hash of the seeds of all pieces that both hold."""
        both = tuple(seeds[m] for m in p.mine[i] if m < len(p.pieces) and j in p.holders[m])
        key = s.net.join(both, "pair", min(i, j), max(i, j), salt)
        both or s.net.tell(key)
        return key

    forms = Signer.forms


def sealed(s, key): return H("link", key["dealer"], key["i"], s.net.enc({k: x for k, x in key.items() if k != "tag" and (k != "seeds" or s.forms("tag of the link"))}))      # the key of the link is ideal
def identify(s, did, view, salt, A, phi, t, diff): return s.net.hash("kid", did, view, salt, A, phi, t, diff if s.forms("kid differences") else 0)
def digest(s, d, keys): return H("description", d if s.forms("digest whole") else dict(d, blocks=0), keys)


class Dealer(Role):
    @step("desc", "again?")
    def deal(s, desc, again=None):
        """The description comes from its caller. It gives one message for each private link. again holds the bytes of an earlier deal."""
        n, a, p = s.net, s.net.alg, s.test(desc)
        one = s.fresh()
        seeds, salt = {m: s.fresh() if s.forms("seed bytes") else one for m in range(len(p.pieces))}, s.fresh(64)
        if again and not s.forms("new bytes"):
            seeds, salt = again
        s.last, A, kid = (seeds, salt), s.fresh(), s.net.rng.bytes(16)
        pair = {x: s.fresh() if s.forms("pair keys") else s.shared(p, seeds, *x, salt) for x in combinations(range(1, p.N + 1), 2)}
        v, real = [0] * len(p.levels), [{} for _ in p.levels]
        for r in range(0, len(seeds), 2000):
            x, y = s.values(p, dict(list(seeds.items())[r:r + 2000]), salt)
            v, real = [u + w for u, w in zip(v, x)], [u | w for u, w in zip(real, y)] if s.forms("seed bytes") else y
        total = a.parts(v, A)
        n.level[kid], n.truth[kid], out = real, v, {}
        for i in range(1, p.N + 1):
            kappa, bad = s.checks(p, i, seeds, salt, kid)
            bad and n.failed.add(kid)
            s.need(dealer_check=not bad)
            out[i] = dict(i=i, kid=kid, dealer=s.name, desc=desc, salt=salt, A=A, t=a.vector(total, A), phi=total[0], diff=total[2:], seeds={m: seeds[m] for m in p.mine[i] if m in seeds},
                          pair={sum(x) - i: k for x, k in pair.items() if i in x}, kappa=kappa)
            out[i]["tag"] = sealed(s, out[i])
        return out


class Holder(Role, Pooler):
    def __init__(s, net, name, corrupt=False):
        Pooler.__init__(s, net, name, corrupt)
        s.names, s.first, s.going = {}, None, set()      # on the disk of the host

    def g(s, key): return H("g", s.net.alg.public(key)["pk"])

    def hold(s, g, name):
        """Each write of a name under g ends the approvals, keys and pools that a lost name or entry has left."""
        old = s.names.get(g)
        if old != name and s.keeps("write ends"):
            live = old if any(x["g"] == g and x["name"] == old for x in s.keys.values()) else None
            s.approvals, s.keys = {x for x in s.approvals if x[0] != g or x[1] == live}, {k: x for k, x in s.keys.items() if x["g"] != g or x["name"] == live}
            s.runs = {k: r for k, r in s.runs.items() if r["key"]["g"] != g or r["key"]["name"] == live}
        s.names[g] = name

    @step("i", "kid", "dealer", "desc", "salt", "A", "t", "phi", "diff", "seeds", "pair", "kappa", "tag")
    def take(s, **key):
        """The link names the dealer. kid is a handle of the toy, and no test reads it."""
        p, g, name = s.test(key["desc"]), s.g(key), ("deal", key["dealer"], H(key["desc"]))
        s.must(key["i"] == s.name, list(key["seeds"]) == [m for m in p.mine[s.name] if m < len(p.pieces)], list(key["kappa"]) == p.rests(s.name), g not in s.going)
        s.must(key["tag"] == sealed(s, key))
        s.need(one_key=g not in s.names)
        s.corrupt and s.net.show(key)
        s.hold(g, name)
        s.keys[key["kid"]] = key | dict(g=g, name=name)
        return g, name

    @step("desc", "keys")
    def start(s, desc, keys):
        n, p = s.net, s.test(desc)
        s.must(keys[s.name - 1] == (s.vk, s.ek), len({k for x in keys for k in x}) == 2 * p.N == 2 * len(keys))
        s.need(first=s.first in (None, H(desc, keys)))
        s.first, did, run, s.dry = H(desc, keys), digest(s, desc, keys), s.fresh(), False
        spot = lambda m: m if s.forms("one list") or m < len(p.pieces) else m - len(p.pieces)
        out, coin = {j: n.encaps(ek, n.F(run, "kem", j)) for j, (_, ek) in enumerate(keys, 1) if j != s.name}, n.F(run, "coin")
        s.gen = dict(p=p, row=dict(N=p.N), list=keys, did=did, view=did, r=1, coin=coin, out=out, run=run, spot=spot,
                     seeds={m: n.F(run, "seed", spot(m) if s.forms("seed place") else 0) for m in p.mine[s.name] if min(p.holders[m]) == s.name})
        cts = [ct for ct, _ in out.values()]
        return s.send((H("coin", did, s.name, cts, coin), cts))

    def seal(s, j, m): return s.net.F(s.gen["step1"][j], "seal", s.gen["spot"](m) if s.forms("pad place") else 0)
    def bound(s, view, j, parts, sd): return H("bound", view if s.forms("bound view") else 0, j if s.forms("bound place") else 0, sd, s.net.enc([x for k, x in enumerate(parts) if s.forms(("bound fraction", "bound image", "bound differences")[min(k, 2)])]))

    def lengths(s, r, p, got):
        want = {1: lambda j, x: len(x[1]) == p.N - 1, 2: lambda j, x: len(x) == len(p.sends(j)), 3: lambda j, x: len(x) == len(p.mine[j]), 7: lambda j, x: len(x[0]) == len(p.levels) + 1 and s.net.alg.fits(x[0])[0]}
        return r not in want or all(want[r](j, x) for j, x in enumerate(got, 1))

    @step("entries")
    def go(s, entries):
        n, a, i = s.net, s.net.alg, s.name
        s.must(s.gen and len(entries) == s.gen["p"].N and s.lengths(s.gen["r"], s.gen["p"], [e[0] for e in entries]))
        g, got = s.hear(s.gen["r"], entries)      # (V2) reads public bytes only, and after a refusal there the run waits on
        r, p, keep = g["r"], g["p"], lambda body: (setattr(s, "gen", g), s.send(body))[1]
        s.gen = None      # any other refusal closes the run
        if r == 2:
            g["first"], g["view1"], g["step1"] = got, g["view"], {}
            for j in g["out"]:
                ss = (g["out"][j][1], n.decaps(s.dk, got[j - 1][1][i - 1 - (i > j)]))[::1 if i < j else -1]
                g["step1"][j] = n.join(ss, "step 1", g["did"], g["view"], min(i, j), max(i, j))
            s.gen, out = g, []
            for j, m in p.sends(i):
                pad, x = s.seal(j, m), s.lie.get("seeds", {}).get((j, m), g["seeds"][m])
                out.append(xor(x, pad))
                n.rule((pad, out[-1]), x), n.rule((x, out[-1]), pad)
            return keep(out)
        if r == 3:
            s.gen, g["all"] = g, dict(g["seeds"])
            for j in g["out"]:
                g["all"] |= {m: xor(y, s.seal(j, m)) for (to, m), y in zip(p.sends(j), got[j - 1]) if to == i}
            s.corrupt and n.tell(*g["all"].values())
            return keep([H("digest", g["view1"], g["spot"](m), g["all"][m]) for m in p.mine[i]])
        if r == 4:
            said = {j: dict(zip(p.mine[j], x)) for j, x in enumerate(got, 1)}
            same = lambda ms: all(said[j][m] == said[i][m] for m in ms for j in p.holders[m] if j in said)
            s.need(compare_pieces=same(m for m in p.mine[i] if m < len(p.pieces)), compare_pairs=same(m for m in p.mine[i] if m >= len(p.pieces)))
            return keep(g["coin"])
        if r == 5:
            s.must(*(H("coin", g["did"], j, g["first"][j - 1][1], c) == g["first"][j - 1][0] for j, c in enumerate(got, 1)))
            salt, A = g["salt"], g["A"] = flow(64, "salt", g["view1"], got), H("rho", g["view1"], got)
            v, real = s.values(p, {m: x for m, x in g["seeds"].items() if m < len(p.pieces)}, salt)
            n.truth[salt] = [x + y for x, y in zip(n.truth.get(salt, [0] * len(v)), v)]
            n.level[salt] = [x | y for x, y in zip(n.level.get(salt, [{}] * len(v)), real)]
            g["parts"], g["plain"] = [], a.parts(v, A)
            for k, x in enumerate(g["plain"]):
                kind = min(k, 2)
                label = (salt, kind if s.forms("mask kind") else 0, k if k > 1 and s.forms("mask level") else 0)
                if s.forms(("mask fraction", "mask image", "mask differences")[kind]):
                    x = x + sum((1 if i < j else -1) * a.hide(y, label, kind, 24 if s.forms("mask width") else 16, not s.forms("mask count")) for j, y in g["step1"].items())
                g["parts"].append(a.fold(x, kind))
            own = max((m for m in g["seeds"] if m < len(p.pieces)), default=None)      # the piece that it holds alone
            g["sd"], g["view4"] = n.F(g["run"], "commit") if s.forms("commit name") or own is None else g["seeds"][own], g["view"]
            return keep(s.bound(g["view"], i, g["parts"], g["sd"]))
        if r == 6:
            g["bound"] = got
            return keep(b"")
        if r == 7:
            return keep((g["parts"], g["sd"]))
        if r == 8:
            s.need(opens=all(s.bound(g["view4"], j, *x) == g["bound"][j - 1] for j, x in enumerate(got, 1)), ranges=all(a.fits(x)[1] for x, _ in got))
            total = [a.fold(sum(x[k] for x, _ in got), min(k, 2)) for k in range(len(p.levels) + 1)]
            key = dict(i=i, desc=p.d, view=g["view1"], salt=g["salt"], A=g["A"], phi=total[0], t=a.vector(total, g["A"]), diff=total[2:], seeds={m: g["all"][m] for m in p.mine[i] if m < len(p.pieces)})
            kid = key["kid"] = g["view"] = identify(s, g["did"], *(key[x] for x in ("view", "salt", "A", "phi", "t", "diff")))
            n.level[kid], n.truth[kid] = n.level[g["salt"]], n.truth[g["salt"]]
            name = lambda m: (p.entries[m][1] if s.forms("pair named") else 0, g["salt"] if s.forms("pair salt") else 0)
            key["pair"] = {j: n.F(g["all"][m], "pair", name(m)) if s.forms("pair keys") else s.shared(p, g["all"], i, j, g["salt"]) for m in p.mine[i] if m >= len(p.pieces) for j in [sum(p.entries[m][1]) - i]}
            key["kappa"], bad = s.checks(p, i, key["seeds"], g["salt"], kid) if not s.corrupt or len(set(p.B[0] + p.B[1])) == p.N else ({}, ())
            bad and not s.corrupt and n.failed.add(kid)
            s.need(key_check=not {x for x in bad if sum(x) <= p.T}, check_all=not {x for x in bad if sum(x) > p.T}, draws=not s.dry)
            key["g"], key["name"] = s.g(key), ("run", kid)
            s.need(g_free=s.names.get(key["g"], key["name"]) == key["name"], no_drop=key["g"] not in s.going)
            if s.forms("g recorded"):
                s.hold(key["g"], key["name"])
            g["key"] = key
            return keep(b"")
        key = g["key"] | dict(cert=[e[1] for e in entries])
        s.hold(key["g"], key["name"])
        s.keys[key["kid"]], s.gen = key, None
        return True

    # The host: store, restart, approvals and drops.
    def load(s, store):
        try:
            s.need(tag=store["tag"] == H("tag", s.host, s.name, s.net.enc(store["keys"])), name_at_load=all(s.names.get(x["g"]) == x["name"] for x in store["keys"].values()))
            for key in store["keys"].values():
                c = key["desc"]["const"]
                if s.keeps("test again"):
                    s.test(key["desc"])
                else:
                    key["desc"] = dict(key["desc"], const=s.build[c["T"], c["N"]])
                if not s.keeps("stored weights"):      # another build rounds the least squares to fewer bits
                    key["desc"] = dict(key["desc"], beta={k: x >> 12 << 12 for k, x in squares(key["desc"]).items()})
            s.keys, s.runs = store["keys"], store["runs"]
        except Refused as e:
            s.net.refused.append((s.name, "load", e.args[0]))

    def approve(s, kid, S, msg):
        """The application means the key kid, and gives its two names."""
        g, name = s.net.gs[kid]
        s.net.approved.add((s.name, kid, tuple(S), msg))
        if s.keeps("approval names") and not (kid in s.keys and s.names.get(g) == name):
            return s.net.refused.append((s.name, "approve", "approval names"))
        s.approvals.add((g, name, tuple(S), msg))

    def drop(s, kid, whole=True):
        key = s.keys.pop(kid)
        g = key["g"]
        if not whole:      # the drop has begun, and approvals are still there
            s.going.add(g)
        elif s.keeps("drop all"):
            s.approvals, s.runs = {x for x in s.approvals if x[0] != g}, {k: r for k, r in s.runs.items() if r["key"]["g"] != g}
        if not s.keeps("record stays") if "cert" in key else whole or not s.keeps("record last"):
            del s.names[g]

    # Signing.
    def common(s, key, G): return key["pair"].get(sum(G) - s.name, ZERO)

    @step("kind", "kid", "S", "B", "level?", "row?", "pair?", "scale?")
    def admit(s, kind, kid, S, B, **copy):
        n = s.net
        s.need(certified=kid in s.keys)
        key = s.keys.get(kid) or (s.gen or {}).get("key")
        s.must(key and key["kid"] == kid, s.name in S)
        p = plan(key["desc"])
        b, pair, others = p.block(s.name), tuple(len(set(S) & set(x)) for x in p.B), [j for j in S if j != s.name]
        s.need(rises=rising(S), inside=all(1 <= j <= p.N for j in S), size=len(S) in (p.T, p.N), every=len(S) < p.N or key["desc"]["every"])
        mine, pick = tuple(j for j in p.B[b] if j in S), lambda rule, name, own: own if s.forms(rule) else copy.get(name, own)
        s.need(kappa_by_pair=(pair, mine) in key["kappa"])
        kappa = key["kappa"].get((pair, mine)) if s.forms("kappa by pair") else {x: k for (_, x), k in key["kappa"].items()}.get(mine)      # or filed under S_b only
        s.must(pair in p.pairs)      # it holds no level or no weights for another pair
        level, row, other = pick("level", "level", p.pairs[pair]), pick("row", "row", p.row(pair)), pick("rest by pair", "pair", pair)
        e, rest = s.rests(p, s.name, key["seeds"], key["salt"], [(pair, level, mine), (other, level if other == pair else p.pairs[other], mine)])
        e = e | dict(rest=rest["rest"], kappa=kappa)
        s.must(kappa, len(S) == row["T"], all(row[x] == p.row(pair)[x] for x in ("dev", "B")), len({s.common(key, (s.name, j)) for j in others} - {ZERO}) == len(others))      # (V1)
        if "real" in e:      # the cut is the share less the rest
            e["real"] = (e["real"][0], {v: e["real"][0].get(v, 0) - rest["real"][0].get(v, 0) + rest["real"][1].get(v, 0) for x in (*e["real"], *rest["real"]) for v in x})
        D = pick("scale", "scale", 2 ** 18 * p.L)
        e = n.alg.scaled(e, Fraction(2 ** 18 * p.L, D)) if "real" in e else e | dict(share=n.alg.over(e["share"][:1792], D))
        name = s.fresh()
        s.runs[name] = dict(key=key, row=row, S=S, B=B, K=row["K"], count=B * row["K"], at="pool", others=others, entry=e)
        return name

    @step("run", "b", "A?", "t0?")
    def commit(s, run, b, **copy):
        r, x, ks = s.block(run, b, "fresh", "committed")
        a, x["pad"] = s.net.alg, s.fresh()
        r["pub"] = a.public(r["key"]) | dict(row=r["row"]) | {y: copy[y] for rule, y in (("matrix", "A"), ("low bits", "t0")) if not s.forms(rule) and y in copy}
        x["cm"], draws = H("pad", r["rid"], s.name, b, x["pad"]), {k: a.nonce(s, r["g"][k], r["entry"], r["pub"]) for k in ks}
        x["y"] = {k: y for k, (y, _) in draws.items()}
        return x["cm"], {k: (w + a.pad(r["rid"], s.name, b, x["pad"], k)) % 2048 for k, (_, w) in draws.items()}

    @step("run", "b", "msg", "cms", "sums", "mu?", "ctx?")
    def reveal(s, run, b, msg, cms, sums, mu=None, ctx=b""):
        r = s.runs.get(run)
        s.must(r and (r["S"], msg) in {x[2:] for x in s.approvals})
        fit = [x for x in s.approvals if x[2:] == (r["S"], msg)]
        s.need(pick_by_g=any(x[0] == r["key"]["g"] for x in fit))
        s.need(pick_by_name=any(x[1] == r["key"]["name"] and (x[0] == r["key"]["g"] or not s.keeps("pick by g")) for x in fit))
        r, x, ks = s.block(run, b, "committed", None, "one content")
        s.must(tuple(cms) == r["S"], cms[s.name] == x["cm"], list(sums) == list(ks))
        own = s.net.alg.mu(r["pub"]["pk"], b"" if s.forms("empty context") else ctx, msg)
        r["pub"] = r["pub"] | dict(mu=own if s.forms("mu") or mu is None else mu)
        x.update(at="bound", msg=msg, cms=cms, sums=sums, pub=r["pub"], content=H("content", r["rid"], r["toss"], b, r["S"], r["pub"]["mu"], cms, sums))
        return x["pad"]

    @step("run", "b", "seeds")
    def score(s, run, b, seeds):
        r, x, ks = s.block(run, b, "bound", None)
        n, a = s.net, s.net.alg
        s.must(tuple(seeds) == r["S"], *(H("pad", r["rid"], j, b, y) == x["cms"][j] for j, y in seeds.items()))
        x["c"] = {k: a.steer(x["pub"], None, (x["sums"][k] - sum(a.pad(r["rid"], j, b, y, k) for j, y in seeds.items())) % 2048, len(r["S"])) for k in ks}
        theta = {k: n.hidden(a.score(r["toss"], s.name, k, r["g"][k], c, r["entry"], r["row"]), s.corrupt) for k, c in x["c"].items() if c is not None}
        x["at"], x["o"] = "scored", {k: r["said"][k, 0] + theta[k] if k in theta else Lin() for k in ks}
        return x["o"]


class Outsider(Role):
    @step("desc", "keys", "pk", "view", "salt", "A", "phi", "t", "diff", "cert")
    def take(s, desc, keys, pk, cert, **record):
        """Description, keys and the public key that serves come on a trusted channel, and all else from anyone."""
        s.test(desc)
        kid = identify(s, digest(s, desc, keys), *(record[x] for x in ("view", "salt", "A", "phi", "t", "diff")))
        good = [s.net.valid(vk, x, kid, 8, j, b"") for j, ((vk, _), x) in enumerate(zip(keys, cert), 1)]
        s.must(*s.net.alg.fits([record["phi"], record["t"], *record["diff"]]), len(record["diff"]) == len(plan(desc).levels) - 1)
        s.must(s.net.alg.public(record)["pk"] == pk)
        s.need(all_sign=len(cert) == len(keys) and all(good))
        return kid if any(good) else None


class Crowd(Group):
    """N holders and their coordinator. hooks[r](K, out) may change the messages of cheaters in round r, after it has seen those of all others."""

    def __init__(K, net, desc, C):
        super().__init__(net, dict(N=desc["const"]["N"]), C, Holder)
        K.desc, K.plan = desc, plan(desc)

    def generate(K, last=True, descs={}, **hooks):
        out = K.ask(K.p, "start", lambda j: dict(desc=descs.get(j, K.desc), keys=K.keys))
        for r in range(2, 9):
            K.gen = {j: p.gen for j, p in K.p.items()}
            out = {j: x for j, p in K.p.items() for x in [K.net.show(p.go(entries=list(out.values())))] if x is not None}
            if len(out) < len(K.p) and (last or r < 8):
                raise Stop
            hooks.get("r%d" % r, lambda *a: 0)(K, out)
        K.key = next(g["key"] for j, g in sorted(K.gen.items(), key=lambda x: not K.p[x[0]].corrupt) if "key" in g)      # it reads public values only
        K.kid, K.cert = K.key["kid"], [e[1] for e in out.values()]
        K.net.gs[K.kid] = K.key["g"], K.key["name"]
        if last:
            K.ask(K.p, "go", lambda j: dict(entries=list(out.values())))
        return K

    def deal(K, dealer=None, **copy):
        K.dealer = dealer or Dealer(K.net, 0)
        out = K.dealer.deal(desc=K.desc, **copy)
        if out is None:
            raise Stop
        K.key, K.kid = out[1], out[1]["kid"]
        K.net.gs[K.kid] = K.ask(K.p, "take", lambda j: out[j])[1]
        return K

    def say(K, out, c, body): out[c] = K.net.show(K.p[c].send(body))

    def survey(K, sets=None, **task):
        """Asks for a pool on each set. Where all honest signers join, the judge reads what releases on this set show in the long run."""
        for S in sets or [*combinations(K.p, K.plan.T), tuple(K.p)]:
            H_ = [j for j in set(S) if j in K.net.good]
            runs = {j: K.p[j].admit(kind="pool", kid=K.kid, S=S, B=1, **task) for j in H_}
            if None not in runs.values():
                K.net.pools.append((K.kid, [K.p[j].runs[x]["entry"] for j, x in runs.items()]))
            [K.p[j].runs.pop(x, 0) for j, x in runs.items()]
        return K


class Ideal(Pool):
    def make(L):
        """The built pool as one ideal step: true coins, one list, one toss and true links. task may hold fields for single parties."""
        n = L.net
        L.run = L.K.ask(L.S, "admit", lambda j: dict(kind="pool", kid=L.K.kid, S=L.S, B=L.B) | {k: v for k, v in L.task.items() if isinstance(k, str)} | L.task.get(j, {}))
        rs, rid = {j: L.p[j].runs[L.run[j]] for j in L.S}, n.rng.bytes(32)
        row = L.K.row = rs[L.good()[0]]["row"]
        count = L.B * row["K"]
        E = [exponential(n.rng.choice([1, -1], row["n"] + 2), row["n"], far(row)) for _ in range(count)]
        n.true.update({(rid, k): e for k, e in enumerate(E)})
        num = n.rng.integers(0, P, (len(L.S), count, 1 + LINK))
        num[0, :, 0] += E - num[:, :, 0].sum(0)
        for x, (j, r) in zip(num, rs.items()):
            r.update(rid=rid, th=rid, nonce=rid, coin=np.array([n.hidden(int(v), L.p[j].corrupt) for v in x.flat], object).reshape(x.shape))
        entries = {j: L.p[j].leaves(r) for j, r in rs.items()}
        for j, r in rs.items():
            r["list"], r["at"] = entries, "blocks"
            L.p[j].toss(r, {i: y["secret"] for i, y in rs.items()})
            r["links"] = [[int(num[:, k, 1 + t].sum() + r["lam"][t] * E[k]) % P for t in range(LINK)] for k in range(count)]
        return L

    def scored(L, b, msg):
        out = L.turn("commit", lambda j: dict(b=b))
        L.cms, L.sums = {j: x[0] for j, x in out.items()}, {k: sum(x[1][k] for x in out.values()) % 2048 for k in out[L.S[0]][1]}
        return L.rescored(b, msg)


def released(net, group):
    """True if these honest answers are the release of an attempt that the theorem allows."""
    s, r, x, k, label, _ = group[0]
    key, S, row = r["key"], r["S"], r["row"]
    kid, p = key["kid"], plan(key["desc"])
    if sorted(a[0].name for a in group) != sorted(j for j in S if j in net.good) or any((a[2]["content"], a[3], a[4]) != (x["content"], k, label) for a in group):
        return False
    if ROWS.get((len(S), p.N)) != row or kid in net.failed or len(S) == p.N and not p.d["every"]:
        return False
    for t, run, y, *_ in group:
        pub, e, B = net.alg.public(run["key"]), run["entry"], plan(run["key"]["desc"]).B
        place = (kid, t.name, tuple(sum(j in b for j in S) for b in B), tuple(j for b in B if t.name in b for j in b if j in S))
        if (t.name, kid, S, y["msg"]) not in net.approved or net.checked.get(place) != (e["kappa"], net.enc(e["share"]), net.enc(e["rest"])):
            return False
        if (y["pub"]["mu"], y["pub"]["A"], y["pub"]["t0"]) != (net.alg.mu(pub["pk"], b"", y["msg"]), pub["A"], pub["t0"]):
            return False
    g = {j: net.log[net.log[r["list"][j][0]][1][r["B"] + k]][5] for j in S}
    return inside(row, net.true[r["rid"], k] + sum(net.alg.score(r["toss"], j, k, g[j], x["c"][k]) for j in S))


def judge(net):
    """What the view shows beyond the theorem, and the least variance that a key keeps.
    release: more sums of responses than allowed releases. shows: more sums of draws than the fraction, the image and the differences.
    sum: the honest shares of a pool do not add up to the value of a level plus known values. key: the first level keeps under 0.95 of a hard key's variance,
    given the differences and, for each pool, the sum of the honest shares less their rests."""
    known, calls = net.close(), {}
    hide = sorted(v for (k, _, _), v in net.var.items() if v in net.law and k not in known)
    vec = lambda *xs: np.array([sum(x.get(v, 0) for x in xs) * sqrt(net.law[v]) for v in hide])
    left = lambda rows, y: y - np.array(rows).T @ np.linalg.lstsq(np.array(rows).T, y, rcond=1e-10)[0] if len(rows) and len(y) else y
    for a in net.answers:
        calls.setdefault((a[1]["rid"], a[2]["content"], a[3], a[4]), []).append(a)
    pools = net.pools + [(g[0][1]["key"]["kid"], [a[1]["entry"] for a in g]) for g in calls.values() if len(g) == len(set(g[0][1]["S"]) & net.good)]
    out, least, allowed = set(), np.inf, 0
    for level in {id(x): x for x in net.level.values()}.values():
        steps = [vec(x) - vec(level[0]) for x in level[1:]]
        allowed += 2 + (np.linalg.matrix_rank(np.array(steps), 1e-9) if hide else 0)
        mine = [es for kid, es in pools if net.level[kid] is level]
        if any(np.linalg.norm(left(steps, vec(*(e["real"][0] for e in es)) - vec(level[0]))) > 1e-7 for es in mine):
            out.add("sum")
        least = min(least, np.linalg.norm(left(steps + [vec(*(e["real"][1] for e in es)) for es in mine], vec(level[0]))) ** 2)
    got = net.fixed(list({z[0] for *_, z in net.answers}), [Lin({v + t: 1}) for v in hide for t in range(3)])
    out |= {"release"} if got[0] > sum(released(net, g) for g in calls.values()) else set()
    return out | ({"shows"} if got[1] > allowed else set()) | ({"key"} if least < 0.95 else set()), least


def signing(K, S, tries=12, msg=b"m", **a):
    """Pools on S until one attempt is answered."""
    for _ in range(tries):
        if list(Ideal(K, S, **a).make().sign(msg)):
            return K


def signature(K, S, msg, count=None, B=2, d=None, ask=True, **hooks):
    """Full size. The coordinator forms the level from S, and takes blocks until the format passes."""
    a, p = K.net.alg, K.plan
    at_ = p.levels.index(p.pairs[tuple(sum(j in b for j in S) for b in p.B)])
    d = ([0 * K.key["diff"][0]] + list(K.key["diff"]))[at_] if d is None else d
    for _ in range(40):
        L = Ideal(K, S, B, **hooks).make()
        if not ask:      # only the cheaters approve
            L.approve = lambda msg: [L.p[c].approve(K.kid, L.S, msg) for c in L.bad()]
        for b, k, z in L.sign(msg):
            c = L.p[S[0]].runs[L.run[S[0]]]["blocks"][b]["c"][k]      # the pick is public
            sig = a.combine(K.key, d, c, list(z.values()))
            if count is not None:
                other = K.key["diff"][at_ - (at_ == len(p.levels) - 1) * 2]
                count["calls"] += 1
                count["short"] += bool(a.combine(K.key, d, c, [*z.values(), -K.net.answers[-1][5]]))      # one response goes, and all masks still cancel
                count["other"] += bool(a.combine(K.key, other, c, list(z.values())))
            if sig:
                return sig
        [q.runs.clear() for q in L.p.values()]
        K.net.answers.clear()
        if count is None and _ == 5:
            return None


def whole(size, how, levels):
    """An honest run at full size: the key, a load at each party, and one signature on a random set at each of these levels and by all N."""
    net = Land(3, real=True)
    K = getattr(Crowd(net, describe(size), ()), how)()
    a, p, count = net.alg, K.plan, dict(calls=0, signed=0, verified=0, forged=0, short=0, other=0)
    pk = a.public(K.key)["pk"]
    if how == "generate":
        taken = Outsider(net, 0).take(**{x: K.key[x] for x in ("view", "salt", "A", "phi", "t", "diff")}, desc=K.desc, keys=K.keys, pk=pk, cert=K.cert) == K.kid
        print("ok  " if taken else "FAIL", "an outsider takes the key from its certificate")
    for q in K.p.values():
        store = q.save()
        q.restart(), q.load(store)
    pick = lambda b, k: tuple(sorted(int(x) for x in net.rng.choice(p.B[b], k, replace=False)))
    for S in [pick(0, k) + pick(1, p.T - k) for k in levels] + [tuple(K.p)]:
        msg = net.rng.bytes(8)
        sig = signature(K, S, msg, count, 1)
        count["signed"] += 1
        count["verified"] += a.ml.stock_verify(a.ps, pk, b"", msg, sig)
        count["forged"] += a.ml.stock_verify(a.ps, pk, b"", msg + b"x", sig)
    rests = sum(len(q.keys[K.kid]["kappa"]) for q in K.p.values())
    ok = count["verified"] == count["signed"] and count["forged"] == count["short"] == count["other"] == 0 and not net.refused
    print("ok  " if ok else "FAIL", "%d of %d: all %d rests passed; %s" % (*size, rests, count))
