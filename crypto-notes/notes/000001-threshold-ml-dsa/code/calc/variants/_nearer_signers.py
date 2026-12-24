"""The nine steps of Pingo's protocol (proofs/pingo.md, 3. The protocol) as signers that take messages, with the check on shares at true sizes and an ideal engine."""
from math import expm1, isqrt

from scipy.stats import chi

import _shared_proof as sp
from _nearer_keys import *
from _pingo import CUT, NORM, TAILS, WINDOW, bits, margin
from _shared_fixed import HIGH, M, four, rest, three

st, P = rime("_steer"), sp.P
st.FILTER[87] = 1507
obj = lambda x: np.array([int(v) for v in x], object)


def vec(*x):
    """1,792 values of 80 bits each, modulo q."""
    w = np.frombuffer(H(*x, size=10 * N1), np.uint8).reshape(-1, 2, 5).astype(np.int64) @ (1 << 8 * np.arange(5))
    return (w[:, 0] + w[:, 1] % Q * (2**40 % Q)) % Q


@lru_cache(256)
def twist(tr, b, k, i):
    g = coins("twist", tr, b, k, i)
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return int(g.integers(M)), q * np.sign(np.diag(r))


@lru_cache(32)
def matrix(*x): return np.array(np.rint(twist(*x)[1] * 2**24).astype(np.int64).tolist(), object)


@lru_cache(None)
def weight(U, j): return 1 if j == 0 else int(np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object)) % P


PICKS = {}


def steer(s, mu, x):
    """The pick of an attempt, from public values. s holds the record and the row."""
    at, w = (s.pk, mu, x.tobytes(), s.d["cell"], s.d["second"], s.a), (Q - 1) >> s.d["cell"]
    if at not in PICKS:
        PICKS[at] = st.steer(st.Key(PS, s.A, s.t0, s.d["second"], flips=6), mu, (w * x + s.a * w // 2) % Q)
    return PICKS[at]


class View:
    """The seeds that one signer holds in a pool. Points are places, and owners of values are parties."""

    def __init__(v, S, f, seeds, pairs):
        v.S, v.seed, v.pair, v.place = S, seeds, pairs, {p: r + 1 for r, p in enumerate(S)}
        at = range(1, len(S) + 1)
        v.L = {j: int(np.prod([u * pow(u - j, -1, P) for u in at if u != j], dtype=object)) % P for j in at}
        v.range, v.kappa_range = [2**(bits(m, len(S), f, 43) - 1) for m in sp.SIZES], 2**(bits(14, len(S), f, 43) - 1)

    def value(v, j, make, owner=None):
        total = sum(weight(U, j) * np.array(make(x), object) for U, x in v.seed.items() if j not in U and v.place.get(owner) not in U)
        return total % P if j else total

    def early(v, j, i, name): return v.value(j, lambda x: sp.pieces(sp.SIZES[:258], 43, x, "early", name, i), i)
    def mask(v, j, i, name): return np.concatenate([v.early(j, i, name[:2]), v.value(j, lambda x: sp.pieces(sp.SIZES[258:], 43, x, "late", name[2:], i), i)])
    def kappa_mask(v, j, i, pool): return v.value(j, lambda x: sp.pieces([14] * 128, 43, x, "kappa", pool, i), i)
    def parity(v, j, i, name): return v.value(j, lambda x: [b & 1 for b in sp.H(x, "bit", name, i, size=13)], i)
    def rho(v, i, name): return sum(int(x) % 2 << l for l, x in enumerate(v.parity(0, i, name)))
    def fold_mask(v, j, i, name): return v.value(j, lambda x: sp.field(x, "fold", name[2:], i, n=19), i) % P
    def pad(v, j, label): return sum((1 if j < v.place[l] else -1) * sp.field(k, "pad", label)[0] for l, k in v.pair.items())


def engine(net, pid):
    """The ideal engine. It gives coins once all of S have started on pid, on the layout of the first honest start."""
    e = net.engines[pid]
    (S, turns, sizes), row = e["layout"][0], e["row"]
    if set(S) - set(e["seeds"]):
        return None
    if "d" not in e:
        seeds = {U: x for i, view in sorted(e["seeds"].items(), key=lambda y: not y[1][0]) for U, x in view[1].items()}  # honest holders come last
        whole, far = View(S, row["f"], seeds, {}), 256 * ((sum(window(row)) + 8192) // 512)
        E = {(b, k): int(net.rng.geometric(1 - 2**(-1 / 256))) - 1 for b, size in enumerate(sizes) for k in range(size)}
        e["d"] = {x: ((c if c < 256 * row["chain"] else far + c % 256) + sum(whole.rho(i, (pid, *x)) for i in turns[x[0]])) % 2**13 for x, c in E.items()}
    return e["d"], H("digest", pid)


def window(row): return ceil(row["level"] / 100 / STEP), ceil((row["level"] / 100 + WINDOW) / STEP)


class Signer(Holder):
    lie, at = 0, None  # lie: units that a corrupt signer adds to each score

    @step("description", "string", "certificate")
    def load(s, description, string, certificate):
        s.read(description, s.keeps("V1 at a reader"))
        s.hold(string[0])
        s.base(len(string) == 1 + s.size + 32 * len(s.held) + 32, "V10")
        s.kid = s.record(string[1:1 + s.size], certificate)
        s.seeds = np.frombuffer(string[1 + s.size:-32], np.uint8).reshape(-1, 32)
        s.base(string[-32:] == H("store", s.kid, s.i, s.seeds, size=32), "V10")
        s.at, s.state = 1, {}
        return s.kid

    def sigma(s, g): return H("sigma", s.kid, mask_of(g), s.root(g), size=32), mask_of(g)
    def private(s, b, byte): return coins("draw", s.sigma((s.i,)), s.pid, b, s.i, byte, s.fresh())
    def pad(s, b, i, sd): return H("commit", s.pid, b, i, sd), unpack(H("commit", s.pid, b, i, sd, size=64 + 2 * N2 * s.sizes[b])[64:], 16) % 2**(s.d["cell"] if s.forms("pad bits") else 10)
    def gate(s, ct, j, i): return H("gate", s.view.pair[j if i == s.i else i], ct, j, i, size=32)
    def keepers(s, A): return (A if s.forms("keepers") or not s.build else sorted(A))[:s.f + 1]
    def passes(s, b, k, scores): return window(s.d)[0] <= (s.coins[b, k] + sum(scores)) % 2**13 < window(s.d)[1]

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def take(s, b, *want):
        s.base(s.at == "ready" and b in s.state, "block")
        x = s.state.pop(b)
        s.base(x["at"] in want, "order")
        return x

    def rule(s, S):
        """The active sets that serve in turn, from the row and S."""
        if s.ramp or s.kind == "covering":
            return [tuple(S[(b + r) % len(S)] for r in range(s.a)) for b in range(len(S))] if s.a < len(S) else [S]
        if s.kind == "pairs":
            *two, tri = map(sorted, s.d["list"])
            return [tuple(sorted([p[t % 2] for p in two] + tri[:t % 3] + tri[t % 3 + 1:])) for t in range(6)]
        can = [x for x in s.actives() if set(x) <= set(S)]
        rings = ([tuple(sorted(p[(r + e) % 5] for e in range(3))) for r in range(5)] for p in permutations(S))
        turns = can if s.kind == "four sets" else next(x for x in rings if set(x) <= set(can))
        return turns if s.forms("turns") or not s.build else turns[1:] + turns[:1]

    @step("kid", "S", "count", "size", "caller", "names?")
    def join(s, kid, S, count, size, caller, names=None):
        """caller: the sets that it serves, and its bounds on count and size."""
        s.turn(1)
        s.base(kid == s.kid and S == tuple(sorted(set(S))) and set(S) <= set(s.all) and s.i in S, "step 1")
        s.base(S in caller[0] and 1 <= count <= caller[1] and 1 <= size <= caller[2] and count * size <= 2**16, "step 1")
        sizes = (size,) * count
        s.need(size_of_S=len(S) == s.d["T"])
        if s.kind == "teams":
            s.base(names is not None, "fields")
            s.need(names_in_S=set(names) <= set(S), names_once=len(set(names)) == len(names), names_count=len(names) == s.f + 1, each_team=all(set(names) & set(t) for t in s.d["list"]))
        else:
            s.need(no_names=names is None)
        turns = [tuple(sorted(names))] if names else s.rule(S)
        s.S, s.sizes, s.turns, s.mine, s.at = S, sizes, tuple(turns[b % len(turns)] for b in range(len(sizes))), H("fresh", s.fresh(64), size=32), 2
        s.names = turns[0] if names and s.forms("names in pid") else None
        return s.mine

    @step("strings")
    def start(s, strings):
        s.turn(2)
        me = s.S.index(s.i) + 1
        s.base(len(strings) == len(s.S) and sized(strings, 32) and strings[me - 1] == s.mine, "step 1")
        s.pid = H("pool", s.kid, s.S, s.sizes, s.names, strings)
        seeds = {U: s.sigma([p for r, p in enumerate(s.S, 1) if r not in U]) for U in combinations(range(1, len(s.S) + 1), s.f) if me not in U}
        s.view, s.me, s.at = View(s.S, s.f, seeds, {l: s.sigma((s.i, l)) for l in s.S if l != s.i}), me, 3
        e = s.net.engines.setdefault(s.pid, dict(layout=[], seeds={}, row=s.d))
        e["layout"] += [] if s.corrupt else [(s.S, s.turns, s.sizes)]
        e["seeds"][s.i] = s.corrupt, seeds
        return s.pid

    def firsts(s, i): return sorted({s.turns.index(A) for A in s.turns if i in A})

    @step()
    def roots(s):
        s.turn(3)
        got = engine(s.net, s.pid)
        s.base(got, "engine")
        (s.coins, s.dig), s.part, masked, tops = got, {}, [], []
        for at in s.firsts(s.i):
            share, x = s.split([s.turns[at]])
            s.part[s.turns[at]] = p = shape(x[0], s.var, s.bound) | dict(share=share[:N1])
            masked.append(obj(p["kappa"]) + s.view.kappa_mask(0, s.i, (s.pid, at)))
            s.base(p["ok"] and max(abs(masked[-1])) < s.view.kappa_range, "kappa")
        for b, A in enumerate(s.turns):
            s.state[b] = x = dict(at="idle")
            if s.i in A:
                g, mask = s.private(b, 3), s.view.early(0, s.i, (s.pid, b))
                hat = g.standard_normal((s.sizes[b], 257))
                hat /= np.linalg.norm(hat, axis=1, keepdims=True)
                x.update(at="rooted", hat=hat, a=np.floor(NORM * hat + g.random(hat.shape)), u=g.integers(M, size=len(hat)), salt=[g.bytes(32) for _ in hat])
                x["leaves"] = [H("leaf", s.pid, b, k, s.i, x["salt"][k], obj([*x["a"][k], x["u"][k] - M // 2]) + mask) for k in range(len(hat))]
                tops.append(H("node", s.pid, b, s.i, x["leaves"]))
        s.sent, s.at = (masked, tops), 4
        return s.sent

    @step("entries")
    def toss(s, entries):
        s.turn(4)
        fits = lambda i, e: len(e[0]) == len(s.firsts(i)) and len(e[1]) == sum(i in A for A in s.turns) and sized(e[1], 64) and all(len(x) == 128 and max(abs(x)) < s.view.kappa_range for x in e[0])
        s.base(len(entries) == len(s.S) and all(fits(i, e) for i, e in zip(s.S, entries)) and enc(entries[s.me - 1]) == enc(s.sent), "step 4")
        s.kappas = {(i, at): x for i, e in zip(s.S, entries) for at, x in zip(s.firsts(i), e[0])}
        s.tops = {(i, b): x for i, e in zip(s.S, entries) for b, x in zip([b for b, A in enumerate(s.turns) if i in A], e[1])}
        s.lst = H("list", s.pid, entries)
        s.point, s.at = int(s.view.value(s.me, lambda x: sp.field(x, "toss", s.lst))[0]), 5
        return s.point

    @step("coefficients")
    def ready(s, coefficients):
        s.turn(5)
        s.base(len(coefficients) == s.f + 1 and all(0 <= c < P for c in coefficients) and sum(c * s.me**e for e, c in enumerate(coefficients)) % P == s.point, "step 4")
        s.tr, s.at = H("turn", s.lst, s.dig, s.coins, coefficients), "ready"
        return s.tr

    @step("block")
    def commit(s, block):
        x, b = s.take(block, "rooted"), block
        g, p, x["y"], x["g"], x["shell"], x["radius"], cells = s.private(b, 5), s.part[s.turns[b]], [], [], [], [], []
        phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / np.maximum(p["gamma"], 1e-300)
        for k, hat in enumerate(x["hat"]):
            shift, O = twist(s.tr, b, k, s.i)
            l = max(l for l in range(16) if (int(x["u"][k]) + shift) % M <= sp.BOUND[l])
            r = chi.isf(CUT + (1 - CUT) * g.uniform(TAILS[l + 1] if l < 15 else 0, TAILS[l]), 257)
            lat, w = r * O @ hat, np.array([Q - 1])
            while (w == Q - 1).any():
                n0 = g.standard_normal((15, 256)) * np.sqrt(s.var)
                y = np.rint(n0 + ifft(p["x"] * (fft(lat[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / s.var).sum(axis=0)))).astype(np.int64).ravel()
                w = image(s.A, y)
            for name, v in (("y", y), ("g", lat), ("shell", l), ("radius", r)):
                x[name].append(v)
            cells.append(w // ((Q - 1) >> s.d["cell"]))
        x["sd"], x["cells"] = g.bytes(48), np.concatenate(cells)
        x["cm"], pad = s.pad(b, s.i, x["sd"])
        s.state[b] = x | dict(at="committed")
        return x["cm"], ml.pack((x["cells"] + pad) % 2**s.d["cell"], s.d["cell"])

    @step("block", "digests", "total", "approval", "context?", "mu?")
    def reveal(s, block, digests, total, approval, context=None, mu=None):
        """approval comes from the caller. total is the padded sum, or its digest at an idle signer."""
        kid, S, i, ctx, msg = approval
        s.base(s.at == "ready" and (kid, S, i) == (s.kid, s.S, s.i), "C14")
        x, b, tested = s.take(block, "idle", "committed"), block, ctx if context is None or s.keeps("approved context") else context
        A, active = s.turns[b], x["at"] == "committed"
        s.base(len(digests) == len(A) and sized(digests, 64) and len(total) == (256 * s.d["cell"] * s.sizes[b] if active else 64), "step 6")
        s.base(not active or digests[A.index(s.i)] == x["cm"], "step 6")
        s.need(context_length=len(tested) <= 255, prefix=not tested.startswith(b"pingo/"))
        if mu is None or s.keeps("mu"):
            mu = hashed(s.pk, ctx if s.build else tested, msg)
        ct = H("content", s.tr, b, mu, digests, H("sum", s.pid, b, total) if active else total)
        s.net.approved |= set() if s.corrupt else {(s.kid, ctx, msg)}
        s.state[b] = x | dict(at="bound" if active else "approved", ct=ct, mu=mu, digests=digests, total=total)
        if not active:
            return {i: s.gate(ct, s.i, i) if i in s.view.pair else b"" for i in s.keepers(A)}
        out = x["sd"]
        for j in S if s.i in s.keepers(A) else ():
            out = out if j in A else xor(out, H("cover", ct, j, s.i, s.gate(ct, j, s.i), size=48))
        return out

    @step("block", "strings")
    def score(s, block, strings):
        x, b = s.take(block, "bound"), block
        A, opened = s.turns[b], [s.pad(b, i, sd) for i, sd in zip(s.turns[b], strings)]
        s.base(len(strings) == len(A) and sized(strings, 48) and [c for c, _ in opened] == x["digests"], "step 7")
        cells, g, p = (unpack(x["total"], s.d["cell"]) - sum(pad for _, pad in opened)) % 2**s.d["cell"], s.private(b, 7), s.part[A]
        x["pick"], x["n"], x["o"], x["kc"] = [steer(s, x["mu"], c) for c in cells.reshape(-1, N2)], [], [], []
        for k, pick in enumerate(x["pick"]):
            kc = sp.ring(obj(p["kappa"]), pick[3]) if pick else obj([0] * 256)
            theta = -(kc.astype(float) @ x["g"][k][:256] + (s.bound**2 - kc @ kc)**0.5 * x["g"][k][256]) / UNIT - (s.bound / UNIT)**2 / 2
            n = int(np.floor(theta / STEP)) + int(g.random() < expm1(theta - STEP * np.floor(theta / STEP)) / expm1(STEP)) + s.lie
            x["kc"].append(kc), x["n"].append(n), x["o"].append((n - s.view.rho(s.i, (s.pid, b, k))) % 2**13 if pick else 0)
        s.state[b] = x | dict(at="scored")
        return x["o"]

    def public(s, b, k, i, ctilde, o):
        bound = s.bound / UNIT
        return dict(c=ml.sample_in_ball(PS, ctilde), shift=twist(s.tr, b, k, i)[0], O=matrix(s.tr, b, k, i), B=s.bound, view=ctilde, o=o, coin=(s.pid, b, k),
                    half=round(sp.SCALE * bound**2 / 2 / STEP), tol=int(sp.SCALE * (margin(bound) - 0.001 * bound) / STEP))

    @step("block", "k", "scores")
    def prove(s, block, k, scores):
        x, b = s.take(block, "scored"), block
        A = s.turns[b]
        s.base(0 <= k < s.sizes[b] and x["pick"][k] and len(scores) == len(A) and all(0 <= o < 2**13 for o in scores) and scores[A.index(s.i)] == x["o"][k] and s.passes(b, k, scores), "step 8")
        pub, a, kc, l, n, e = s.public(b, k, s.i, x["pick"][k][2], x["o"][k]), obj(x["a"][k]), x["kc"][k], x["shell"][k], x["n"][k], np.zeros(len(sp.SIZES), object)
        u, rad, room = int(x["u"][k]), round(4096 * x["radius"][k]), s.bound**2 - kc @ kc
        r, pad = (u + pub["shift"]) % M, isqrt(room)
        prod = np.append(kc, pad) @ (pub["O"] @ a)
        gap = sp.SCALE * n + pub["half"] + rad * prod
        s.base(abs(gap) <= pub["tol"] and 0 <= (NORM + 8)**2 - a @ a < 2**18, "step 8")
        big, left = four(4 * r * (sp.BOUND[l] - r) + 1), rest(max(pub["tol"]**2 - gap**2, 0))
        for place, v in dict(direction=a, rank=u, wrap=(u + pub["shift"]) // M, radius=rad, pad=pad, shell=[int(j == l) for j in range(1, 16)], product=prod, gap=gap,
                             parity=s.view.parity(0, s.i, pub["coin"]) // 2, norm_squares=three(4 * ((NORM + 8)**2 - a @ a) + 1, 20), rank_root=big[0], rank_squares=big[1:],
                             radius_squares=three(4 * rad * (HIGH[l] - rad) + 1, 34), pad_squares=three(4 * (room - pad**2) + 1, 24) + three(4 * (2 * pad - room + pad**2) + 1, 24),
                             gap_root=left[0], gap_second=left[1], gap_rest=left[2], carry=(pub["o"] + s.view.rho(s.i, pub["coin"]) - n) // 2**13).items():
            e[sp.PLACE[place]] = v
        proof = sp.prove(s.view, s.i, (s.pid, b, x["ct"], k), None, e, obj(s.part[A]["kappa"]), pub) | dict(salt=x["salt"][k], path=x["leaves"])
        s.base(all(abs(v) < top for v, top in zip(proof["v"], s.view.range)), "step 8")
        s.state[b] = x | dict(at="proved", k=k, proof=proof)
        return proof

    @step("block", "k", "ctilde", "scores", "proofs")
    def answer(s, block, k, ctilde, scores, proofs):
        x, b = s.take(block, "proved", "approved"), block
        A, active, v = s.turns[b], x["at"] == "proved", s.view
        s.base(0 <= k < s.sizes[b] and len(ctilde) == 64 and len(scores) == len(proofs) == len(A) and all(0 <= o < 2**13 for o in scores) and s.passes(b, k, scores), "step 9")
        s.base(not active or (k, ctilde, scores[A.index(s.i)], enc(proofs[A.index(s.i)])) == (x["k"], x["pick"][k][2], x["o"][k], enc(x["proof"])), "step 9")
        for i, p in zip(A, proofs):
            s.base(p.keys() == {"v", "sent", "x", "salt", "path"} and len(p["v"]) == 311 and len(p["sent"]) == 18 and all(0 <= y < P for y in [*p["sent"], p["x"]]), "step 9")
            s.base(len(p["path"]) == s.sizes[b] and sized(p["path"], 64) and sized([p["salt"]], 32), "step 9")
            s.base(p["path"][k] == H("leaf", s.pid, b, k, i, p["salt"], p["v"][:258]) and H("node", s.pid, b, i, p["path"]) == s.tops.get((i, b)), "step 9")
        vw, at = H("view", x["ct"], k, ctilde, scores, proofs), s.turns.index(A)
        if set(A) - set(s.S):
            raise Refused("base step 9")
        points = [sp.point(v, s.me, i, (s.pid, b, x["ct"], k), (s.pid, at), p, s.kappas[i, at], s.public(b, k, i, ctilde, o)) for i, p, o in zip(A, proofs, scores)]
        s.base(None not in points, "step 9")
        delta = sum(w * y for w, y in zip(sp.field(vw, n=len(A)), points)) % P
        parts = [int(sp.lock_share(v, s.me, i, vw, delta)) for i in s.keepers(A)]
        if not active:
            return parts, None
        s.bare = z = (x["y"][k][:N1] + ml.times(ml.sample_in_ball(PS, ctilde), s.part[A]["share"])) % Q
        s.shown = x["cells"].reshape(-1, N2)[k]
        z = z + sum(s.veil(vw, l) for l in set(A) & set(v.pair)) + (s.lock(vw, s.i, int(sp.lock_key(v, s.i, vw))) if s.i in s.keepers(A) else 0)
        return parts, ml.pack(z % Q, 23)

    def veil(s, vw, l): return (1 if l > s.i else -1) * vec("mask", s.view.pair[l], vw) * (np.arange(N1) < (N1 if s.forms("response masks") else 1280))
    def lock(s, vw, i, key): return vec("lock", vw, i, key) * (np.arange(N1) < (N1 if s.forms("lock") else 1280))


def hashed(pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)


class Lead(Signer):
    """The coordinator. It holds no secret, and a play may change what it sends."""

    def __init__(s, net, d, record, certificate):
        super().__init__(net, "coordinator", True)
        s.read(d, False)
        s.kid = s.record(record, certificate)

    def pool(s, who, S, sizes, names=None, told={}, until=None):
        """who: the signers by number. told: other names for some of them. Gives True if all are ready."""
        s.who, s.S, s.sizes = who, S, sizes
        asked = {i: told.get(i, names) for i in S}
        turns = {i: [tuple(sorted(x))] if x else s.rule(S) for i, x in asked.items()}
        s.turns = tuple(turns[S[0]][b % len(turns[S[0]])] for b in range(len(sizes)))
        strings = [who[i].join(kid=s.kid, S=S, count=len(sizes), size=sizes[0], caller=([S], 64, 64), **({"names": x} if x else {})) for i, x in asked.items()]
        pids = [who[i].start(strings=strings) for i in S] if None not in strings else [None]
        if None in pids or len(set(pids)) > 1:
            return False
        s.pid, s.entries = pids[0], [who[i].roots() for i in S]
        if None in s.entries or until == "roots":
            return None not in s.entries
        s.coins, s.tr = engine(s.net, s.pid)[0], {}
        lists = {i: [e if any(j in A for A in turns[i]) else ([], []) for j, e in zip(S, s.entries)] for i in S}
        points = {i: who[i].toss(entries=lists[i]) for i in S}
        for i in (i for i in S if points[i] is not None):
            same = [(r, points[j]) for r, j in enumerate(S, 1) if points[j] is not None and enc(lists[j]) == enc(lists[i])][:s.f + 1]
            same += [(len(S) + 1 + r, 0) for r in range(s.f + 1 - len(same))]
            s.tr[i] = who[i].ready(coefficients=through(same))
        return len(s.tr) == len(S) and None not in s.tr.values()

    def block(s, b, ctx, msg, mu=None, until=None, context=None, read=None, bend={}, skip=()):
        """One block. context: a copy in the request. read: the context that signers hash. bend: other fields for some steps and signers. skip: idle signers that are never asked, so that only covers and locks of cheaters come off. Gives what was sent, with 'keys' once all have answered and 'signature' if one results."""
        A, S, cell, out = s.turns[b], s.S, s.d["cell"], {}
        asked, keepers = [i for i in S if i not in skip], [i for i in s.keepers(A) if not skip or s.who[i].corrupt]
        out["commits"] = sent = {i: s.who[i].commit(block=b) if i in S else s.fake(b, i) for i in set(A)}
        if None in sent.values() or until == "commit":
            return out
        digests, total = [sent[i][0] for i in A], ml.pack(sum(unpack(sent[i][1], cell) for i in A) % 2**cell, cell)
        extra, digest = {x: v for x, v in dict(mu=mu, context=context).items() if v is not None}, H("sum", s.pid, b, total)
        got = {i: s.who[i].reveal(**dict(block=b, digests=digests, total=total if i in A else digest, approval=(s.kid, S, i, ctx, msg), **extra) | bend.get(("reveal", i), {})) for i in asked}
        if None in got.values():
            return out
        mu = mu or hashed(s.pk, ctx if read is None else read, msg)
        ct = H("content", s.tr[S[0]], b, mu, digests, digest)
        for i in set(keepers) & set(S):
            for j in set(S) - set(A):
                got[i] = xor(got[i], H("cover", ct, j, i, s.who[i].gate(ct, j, i) if skip else got[j].get(i, b""), size=48))
        strings = [got[i] if i in S else s.faked for i in A]
        scores = {i: s.who[i].score(block=b, strings=strings) if i in S else [0] * s.sizes[b] for i in set(A)}
        if None in scores.values():
            return out
        pads = {i: s.pad(b, i, sd)[1] for i, sd in zip(A, strings)}
        cells = ((unpack(total, cell) - sum(pads[i] for i in A)) % 2**cell).reshape(-1, N2)
        called = [k for k in range(s.sizes[b]) if steer(s, mu, cells[k]) and s.passes(b, k, [scores[i][k] for i in A])]
        out["scored"] = True
        if not called:
            return out
        k = called[0]
        offset, w1, ctilde, c = steer(s, mu, cells[k])
        listed_ = [scores[i][k] for i in A]
        proofs = {i: s.who[i].prove(block=b, k=k, scores=listed_) for i in set(A) & set(S)}
        if None in proofs.values():
            return out
        proofs = [proofs.get(i, next(iter(proofs.values()))) for i in A]
        last = {i: s.who[i].answer(**dict(block=b, k=k, ctilde=ctilde, scores=listed_, proofs=proofs) | bend.get(("answer", i), {})) for i in asked}
        if None in last.values():
            return out
        out["vw"] = vw = H("view", ct, k, ctilde, listed_, proofs)
        out["keys"] = keys = {i: int(sp.lock_key(s.who[i].view, i, vw)) if skip else sum(x[0][r] for x in last.values()) % P for r, i in enumerate(keepers)}
        out["z"] = z = {i: (unpack(last[i][1], 23) - (s.lock(vw, i, keys[i]) if i in keys else 0)) % Q for i in set(A)}
        out["c"], out["cells"] = c, {i: (unpack(sent[i][1], cell) - pads[i]).reshape(-1, N2)[k] % 2**cell for i in set(A)}
        out["signature"] = st.combine(PS, s.A, s.t1, w1, ctilde, c, (offset + sum(z.values()) - ml.times(c, s.phi[:N1] * INV % Q)) % Q)
        return out

    def fake(s, b, i):
        s.faked = s.net.rng.bytes(48)
        return s.pad(b, i, s.faked)[0], bytes(256 * s.d["cell"] * s.sizes[b])


def through(points):
    """The coefficients of the polynomial through these points, modulo P."""
    out = [0] * len(points)
    for x, y in points:
        c = [y]
        for u, _ in points:
            if u != x:
                inv = pow(x - u, -1, P)
                c = [(a - u * b) * inv % P for a, b in zip([0] + c, c + [0])]
        out = [(a + b) % P for a, b in zip(out, c)]
    return out
