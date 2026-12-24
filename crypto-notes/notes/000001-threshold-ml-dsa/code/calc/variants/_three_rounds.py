"""The steps of Pingo in three rounds as signers that take messages, on the stock row for 5 of 5 with three active signers in turns.

Nonces, masks, the relation, the folding, trees, pads, gates and locks have their true sizes. The key and the seeds are dealt, and the engine is ideal.
"""
import copy
import hashlib
from functools import lru_cache
from itertools import combinations
from math import ceil, expm1

import numpy as np
from scipy.stats import chi

import _shared_proof as sp
from _inputs_kit import Net, Party, Refused, step, xor
from _pingo import CUT, NORM, PS, ROUNDING, STEP, TAILS, WINDOW, bits, margin, rime
from _shared_fixed import M, entries, shell

st, ml, P = rime("_steer"), rime("_mldsa"), sp.P
st.FILTER[65] = 1001
Q, N1, N2, ALL, F, ACTIVE, LAZY = ml.Q, 1280, 1536, (1, 2, 3, 4, 5), 2, 3, 65535
FIRST, SECOND, B, LEVEL, CHAIN, EAGER_CAP, ANSWER_CAP = 107500, 21750, 0.1060, 1.73, 14, 24, 8
VAR = np.repeat([FIRST**2 / 3, SECOND**2 / 3 - ROUNDING], [5, 6])[:, None]
UNIT, TW = 2**14 / STEP, np.exp(1j * np.pi * np.arange(256) / 256)
BI, LOW, TOP = int(B * UNIT), ceil(LEVEL / STEP), ceil((LEVEL + WINDOW) / STEP)
HALF, TOL = round(sp.SCALE * (BI / UNIT)**2 / 2 / STEP), int(sp.SCALE * (margin(BI / UNIT) - 0.001 * BI / UNIT) / STEP)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
obj = lambda x: np.array([int(v) for v in x], object)
depth = lambda n: max(n - 1, 0).bit_length()


def enc(x):
    if isinstance(x, (bytes, np.ndarray)):
        b = x if isinstance(x, bytes) else repr(x.tolist()).encode() if x.dtype == object else np.ascontiguousarray(x).tobytes()
        return len(b).to_bytes(8, "little") + b
    if isinstance(x, dict):
        return enc(sorted(x.items()))
    return b"(" + b"".join(map(enc, x)) + b")" if isinstance(x, (list, tuple)) else enc(repr(x).encode())


def H(*x, size=64): return hashlib.shake_256(enc(x)).digest(size)
def coins(*x): return np.random.default_rng(int.from_bytes(H(*x, size=32), "little"))
def unpack(s, n): return np.unpackbits(np.frombuffer(s, np.uint8), bitorder="little").reshape(-1, n).astype(np.int64) @ (1 << np.arange(n))
def sized(xs, size): return all(isinstance(x, bytes) and len(x) == size for x in xs)
def bare(p): return {x: p[x] for x in ("salt", "v", "sent", "x")}


def vec(*x):
    w = np.frombuffer(H(*x, size=10 * N1), np.uint8).reshape(-1, 2, 5).astype(np.int64) @ (1 << 8 * np.arange(5))
    return (w[:, 0] + w[:, 1] % Q * (2**40 % Q)) % Q


@lru_cache(512)
def twist(tr, b, k, i):
    g = coins("twist", tr, b, k, i)
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return int(g.integers(M)), q * np.sign(np.diag(r))


@lru_cache(64)
def matrix(*x): return np.array(np.rint(twist(*x)[1] * 2**24).astype(np.int64).tolist(), object)


@lru_cache(None)
def weight(U, j): return 1 if j == 0 else int(np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object)) % P


def shape(x):
    x = fft(x)
    gamma = (abs(x)**2 / VAR).sum(axis=0)
    need = UNIT * np.sqrt(gamma / (1 - max(1200**2 / VAR[-1, 0], 32 * 1183**2 / VAR[0, 0])))
    k = np.rint(ifft(need)[:128])
    at = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
    k[0] += np.ceil((need - at()).max()) + 1
    return dict(x=x, gamma=gamma, kappa=obj(k), hat=at() / UNIT, ok=49 * (at()**2).mean() + 44.76 * (at()**2).std() <= BI**2)


def split(pieces, A, i):
    six = sum(6 // len(set(A) - set(U)) * s for U, s in pieces.items() if i not in U)
    return shape(six / 6) | dict(share=six.ravel()[:N1] * pow(6, -1, Q) % Q)


@lru_cache(None)
def dealt():
    """One stock piece for each set of two parties, drawn until each rest passes the key check."""
    g = coins("key")
    while True:
        pieces = {U: g.integers(-4, 5, (11, 256)) for U in combinations(ALL, F)}
        if all(split(pieces, A, i)["ok"] for A in combinations(ALL, ACTIVE) for i in A):
            s, rho = sum(pieces.values()).ravel(), g.bytes(32)
            A = ml.expand_a(PS, rho)
            t1, t0 = ml.power2round((ml.mat_vec(A, s[:N1], ml.ZETAS) + s[N1:]) % Q)
            return pieces, dict(A=A, t1=t1, pk=ml.pk_encode(rho, t1), steer=st.Key(PS, A, t0, SECOND, flips=6))


PICKS = {}


def steer(mu, x):
    if (mu, x.tobytes()) not in PICKS:
        PICKS[mu, x.tobytes()] = st.steer(dealt()[1]["steer"], mu, ((2 * x + ACTIVE) * Q >> 11) % Q)
    return PICKS[mu, x.tobytes()]


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.engines, n.coin, n.miss = {}, None, set()  # coin: one value for all coins, in plays. miss: triples (b, k, i) whose masked values count as too long


class View:
    """The seeds that one signer holds in a pool. number is the last part of the input of early."""

    def __init__(v, seeds, pairs, wide, late):
        v.seed, v.pair, v.late, v.number, v.sizes = seeds, pairs, late, None, [9 + 2 * wide] * 257 + [31]
        v.L = {j: int(np.prod([u * pow(u - j, -1, P) for u in ALL if u != j], dtype=object)) % P for j in ALL}
        v.range = [2**(bits(m, 5, F, 43) - 1 + 2 * wide * (n < 257)) for n, m in enumerate(sp.SIZES)]

    def under(v, number):
        w = copy.copy(v)
        w.number = number
        return w

    def value(v, j, make, owner=None):
        total = sum(weight(U, j) * np.array(make(x), object) for U, x in v.seed.items() if j not in U and owner not in U)
        return total % P if j else total

    def early(v, j, i, name): return v.value(j, lambda x: sp.pieces(v.sizes, 43, x, "early", name[:2], i, v.number), i)
    def mask(v, j, i, name): return np.concatenate([v.early(j, i, name), v.value(j, lambda x: sp.pieces(sp.SIZES[258:], 43, x, "late", name[2:3 + v.late], i), i)])
    def kappa_mask(v, j, i, pool): return v.value(j, lambda x: sp.pieces([14] * 128, 43, x, "kappa", pool, i), i)
    def parity(v, j, i, name): return v.value(j, lambda x: [b & 1 for b in sp.H(x, "bit", name, i, size=13)], i)
    def rho(v, i, name): return sum(int(x) % 2 << l for l, x in enumerate(v.parity(0, i, name)))
    def fold_mask(v, j, i, name): return v.value(j, lambda x: sp.field(x, "fold", name[2:3 + v.late], i, n=19), i) % P
    def pad(v, j, label): return sum((1 if j < l else -1) * sp.field(k, "pad", label)[0] for l, k in v.pair.items())


def engine(net, pid):
    """The ideal engine. It gives coins once all signers have started on pid, on the layout of the first honest start, and one coin for each number of an attempt."""
    e = net.engines[pid]
    if set(ALL) - set(e["seeds"]):
        return None
    if "d" not in e:
        whole, far = View({U: x for seeds in e["seeds"].values() for U, x in seeds.items()}, {}, 0, 1), 256 * ((LOW + TOP + 8192) // 512)
        sizes, coin = [K for K, _ in e["layout"][0]], lru_cache(None)(lambda number: int(net.rng.geometric(1 - 2**(-1 / 256))) - 1 if net.coin is None else net.coin)
        net.met.add("numbers")
        E = {(b, k): coin((b * K if "numbers" in net.drop else sum(sizes[:b])) + k) for b, K in enumerate(sizes) for k in range(K)}
        e["d"] = {x: ((c if c < 256 * CHAIN else far + c % 256) + sum(whole.rho(i, (pid, *x)) for i in turn(x[0]))) % 2**13 for x, c in E.items()}
    return e["d"], H("digest", pid)


def turn(b): return tuple(ALL[(b + r) % 5] for r in range(ACTIVE))


class Trees(Party):
    """What a signer and the coordinator form alike from pid and the sizes."""

    def base(s, ok, what):
        """A test that is never dropped."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def kind(s, b, k): return "eager" if k < s.sizes[b][1] else "lazy"
    def count(s, b, kind): return max(s.sizes[b][1] if kind == "eager" else s.sizes[b][0] - s.sizes[b][1], 0)
    def place(s, b, k, kind): return k if kind == "eager" else k - s.sizes[b][1]
    def number(s, k, kind): return (k if s.forms("eager masks") else 0) if kind == "eager" else LAZY if s.forms("lazy number") else 0
    def leaf(s, b, k, i, salt, v): return H("leaf", s.pid, b, k, i, salt, v[:258])
    def node(s, b, i, tree, q, *two): return H("node", s.pid, b, i, tree if s.forms("tree named") else None, q, *two)
    def pad(s, b, i, sd): return H("commit", s.pid, b, i, sd), unpack(H("commit", s.pid, b, i, sd, size=64 + 2 * N2 * s.sizes[b][0])[64:], 16) % 1024
    def inside(s, b, k, scores): return LOW <= (s.coins[b, k] + sum(scores)) % 2**13 < TOP
    def lock(s, vw, i, key): return vec("lock", vw, i, key)

    def tree(s, b, i, kind, leaves):
        """The subroot and the path of each place. leaves: digests by place."""
        d = depth(s.count(b, kind))
        if not s.count(b, kind):
            return b"", {}
        at = {2**d + q: leaves.get(q, bytes(64)) for q in range(2**d)}
        for q in range(2**d - 1, 0, -1):
            at[q] = s.node(b, i, kind, q, at[2 * q], at[2 * q + 1])
        return at[1], {q: [at[(2**d + q >> l) ^ 1] for l in range(d)] for q in range(2**d)}

    def climb(s, b, i, kind, place, x, path):
        q = 2**depth(s.count(b, kind)) + place
        for other in path[:-1]:
            x, q = s.node(b, i, kind, q >> 1, *((other, x) if q & 1 else (x, other))), q >> 1
        return s.node(b, i, "top", 1, *((x, path[-1]) if kind == "eager" else (path[-1], x)))

    def view_of(s, ct, call, calls): return H("view", ct, [(c["k"], c["ctilde"], c["scores"], [bare(p) for p in c["proofs"]]) for c in ([call] if s.forms("view for each call") else calls)])

    def public(s, b, k, i, ctilde, o):
        return dict(c=ml.sample_in_ball(PS, ctilde), shift=twist(s.tr, b, k, i)[0], O=matrix(s.tr, b, k, i), B=BI, view=ctilde, o=o, coin=(s.pid, b, k), half=HALF, tol=TOL)


class Signer(Trees):
    """Options of a corrupt signer: lie (units added to each score), aim (a direction picked after the challenge), twin (a second leaf: b, k, kind, index), hang (a string for an empty subroot).
    host is the approval that the caller holds."""

    lie, aim, twin, hang, host, at = 0, False, None, b"", None, None

    @step("description", "record", "store")
    def load(s, description, record, store):
        d = description
        s.base(d.keys() == {"version", "row", "eager cap", "answer cap"} and d["row"] == "stock, 5 of 5" and record == H("description", d), "V1")
        s.need(version=32 <= d["version"] <= 35, caps=(d["eager cap"], d["answer cap"]) == (EAGER_CAP, ANSWER_CAP))
        s.i, s.kid, s.caps, s.options = s.name, H("id", record, dealt()[1]["pk"]), (d["eager cap"], d["answer cap"]), (d["version"] & 1, d["version"] >> 1 & 1)
        s.roots_of, s.pieces, s.at = store["roots"], store["pieces"], 1
        return s.kid

    def sigma(s, *g): return H("sigma", s.kid, g, s.roots_of[g], size=32), g
    def private(s, b, byte, secret): return coins("draw", s.sigma(s.i), s.pid, b, s.i, byte, secret)
    def gate(s, ct, j, i): return H("gate", s.view.pair[j if i == s.i else i], ct, j, i, size=32)
    def veil(s, vw, l): return (1 if l > s.i else -1) * vec("mask", s.view.pair[l], vw)
    def fits(s, b, k, v): return (b, k, s.i) not in s.net.miss and all(abs(x) < top for x, top in zip(v, s.view.range))

    def next(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def take(s, b, *want):
        """The one state of a block before Score or, at an idle signer, before the binding."""
        s.base(s.at == "ready" and b in s.state, "block")
        x = s.state[b]
        if x["at"] not in ("scored", "approved"):
            s.state[b] = dict(at="gone", seed=x.get("seed"))
        if x["at"] not in want:
            raise Refused("base order")
        return x

    @step("kid", "S", "sizes", "caller", "options?")
    def join(s, kid, S, sizes, caller, options=None):
        """caller: its bounds on the count and the size of blocks."""
        s.base(s.at is not None and kid == s.kid and S == ALL and 1 <= len(sizes) <= caller[0] and all(K <= caller[1] for K, _ in sizes) and 1 <= sum(K for K, _ in sizes) <= 2**16, "step 1")
        s.need(K_from_one=all(K >= 1 for K, _ in sizes), range_of_E=all(0 <= E <= K for K, E in sizes), eager_cap=all(E <= s.caps[0] for _, E in sizes))
        s.ahead, s.wide = s.options if s.keeps("options") or options is None else options
        s.sizes, s.mine, s.at = sizes, H("fresh", s.fresh(64), size=32), 2
        return s.mine

    @step("strings")
    def start(s, strings):
        s.next(2)
        s.base(len(strings) == 5 and sized(strings, 32) and strings[s.i - 1] == s.mine, "step 1")
        s.pid = H("pool", s.kid, ALL, s.sizes if s.forms("pairs in pid") else [K for K, _ in s.sizes], strings)
        seeds = {U: s.sigma(*(p for p in ALL if p not in U)) for U in combinations(ALL, F) if s.i not in U}
        s.view, s.at = View(seeds, {l: s.sigma(*sorted((s.i, l))) for l in ALL if l != s.i}, s.wide, s.forms("k in late")), 3
        e = s.net.engines.setdefault(s.pid, dict(layout=[], seeds={}))
        e["layout"] += [] if s.corrupt else [s.sizes]
        e["seeds"][s.i] = seeds
        return s.pid

    def firsts(s, i): return sorted({b % 5 for b in range(len(s.sizes)) if i in turn(b)})

    def fix(s, b, seed):
        """The draws of step 3, from the seed of the block."""
        g, K = s.private(b, 4, seed), range(s.sizes[b][0])
        hat = g.standard_normal((len(K), 257))
        hat /= np.linalg.norm(hat, axis=1, keepdims=True)
        x = dict(at="rooted", seed=seed, hat=hat, a=np.floor(NORM * hat + g.random(hat.shape)), u=g.integers(M, size=len(K)), salt=[g.bytes(32) for _ in K])
        masked = lambda k, a, kind: obj([*a, x["u"][k] - M // 2]) + s.view.under(s.number(k, kind)).early(0, s.i, (s.pid, b))
        x["v"] = [masked(k, x["a"][k], s.kind(b, k)) for k in K]
        x["leaf"] = [s.leaf(b, k, s.i, x["salt"][k], x["v"][k]) for k in K]
        x["at places"] = {kind: {s.place(b, k, kind): x["leaf"][k] for k in K if s.kind(b, k) == kind} for kind in ("eager", "lazy")}
        if s.twin and s.twin[0] == b:
            _, k, kind, place = s.twin
            x["at places"][kind][place] = s.leaf(b, k, s.i, x["salt"][k], masked(k, -x["a"][k], kind))
            x["hat"][k], x["a"][k] = -x["hat"][k], -x["a"][k]
        x["trees"] = {kind: s.tree(b, s.i, kind, leaves) for kind, leaves in x["at places"].items()}
        return x

    @step()
    def roots(s):
        s.next(3)
        got = engine(s.net, s.pid)
        s.base(got, "engine")
        (s.coins, s.dig), s.part, s.state, s.open, masked, tops = got, {}, {}, 0, [], []
        for at in s.firsts(s.i):
            s.part[at] = p = split(s.pieces, turn(at), s.i)
            masked.append(p["kappa"] + s.view.kappa_mask(0, s.i, (s.pid, at)))
            s.base(p["ok"] and max(abs(masked[-1])) < 2**(bits(14, 5, F, 43) - 1), "C3")
        for b in range(len(s.sizes)):
            s.state[b] = x = s.fix(b, s.private(b, 3, s.fresh()).bytes(32)) if s.i in turn(b) else dict(at="idle")
            tops += [s.node(b, s.i, "top", 1, x["trees"]["eager"][0], x["trees"]["lazy"][0] or s.hang)] if s.i in turn(b) else []
        s.sent, s.at = (masked, tops), 4
        return s.sent

    @step("entries")
    def toss(s, entries):
        s.next(4)
        mine = lambda i: [b for b in range(len(s.sizes)) if i in turn(b)]
        fits = lambda i, e: len(e[0]) == len(s.firsts(i)) and len(e[1]) == len(mine(i)) and sized(e[1], 64) and all(len(x) == 128 and max(abs(x)) < 2**(bits(14, 5, F, 43) - 1) for x in e[0])
        s.base(len(entries) == 5 and all(fits(i, e) for i, e in zip(ALL, entries)) and enc(entries[s.i - 1]) == enc(s.sent), "C4")
        s.kappas = {(i, at): x for i, e in zip(ALL, entries) for at, x in zip(s.firsts(i), e[0])}
        s.tops = {(i, b): x for i, e in zip(ALL, entries) for b, x in zip(mine(i), e[1])}
        s.lst = H("list", s.pid, entries)
        s.point, s.at = int(s.view.value(s.i, lambda x: sp.field(x, "toss", s.lst))[0]), 5
        return s.point

    @step("coefficients")
    def ready(s, coefficients):
        s.next(5)
        s.base(len(coefficients) == F + 1 and all(0 <= c < P for c in coefficients) and sum(c * s.i**e for e, c in enumerate(coefficients)) % P == s.point, "C5")
        s.tr, s.at = H("turn", s.lst, s.dig, s.coins, coefficients), "ready"
        return s.tr

    @step("block")
    def commit(s, block):
        b = block
        s.base(s.at == "ready" and b in s.state, "block")
        if s.ahead:
            s.need(four_blocks=s.open < 4)
        x = s.take(b, "rooted")
        g, p, cells, ahead = s.private(b, 5, s.fresh()), s.part[b % 5], [], {}
        x.update(y=[], g=[], radius=[])
        phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
        for k, hat in enumerate(x["hat"]):
            shift, O = twist(s.tr, b, k, s.i)
            l = shell((int(x["u"][k]) + shift) % M)
            r = chi.isf(CUT + (1 - CUT) * g.uniform(TAILS[l + 1] if l < 15 else 0, TAILS[l]), 257)
            lat, w = r * O @ hat, np.array([Q - 1])
            while (w == Q - 1).any():
                n0 = g.standard_normal((11, 256)) * np.sqrt(VAR)
                y = np.rint(n0 + ifft(p["x"] * (fft(lat[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / VAR).sum(axis=0)))).astype(np.int64).ravel()
                w = (ml.mat_vec(dealt()[1]["A"], y[:N1] % Q, ml.ZETAS) + y[N1:]) % Q
            x["y"].append(y), x["g"].append(lat), x["radius"].append(r), cells.append((w + (w >> 10)) >> 13)
            if s.ahead and s.kind(b, k) == "eager":
                good = 0 <= 8200**2 - obj(x["a"][k]) @ obj(x["a"][k]) < 2**18 and s.fits(b, k, x["v"][k])
                ahead[k] = dict(salt=x["salt"][k], v=x["v"][k]) if good else x["leaf"][k]
        if s.ahead:
            s.open += s.keeps("count always rises") or any(isinstance(v, dict) for v in ahead.values())
        x["sd"], x["opened"] = g.bytes(48), {k for k, v in ahead.items() if isinstance(v, dict)}
        x["cm"], pad = s.pad(b, s.i, x["sd"])
        s.state[b] = x | dict(at="committed")
        return x["cm"], ml.pack((np.concatenate(cells + [np.zeros(0, np.int64)]) + pad) % 1024, 10), ahead

    @step("block", "digests", "total", "approval?", "pair?")
    def reveal(s, block, digests, total, approval=None, pair=None):
        """total is the padded sum, or its digest at an idle signer. approval and pair are copies in the request."""
        approval = s.host if s.keeps("approval") or not approval else approval
        s.base(approval and s.at == "ready" and approval[:3] == (s.kid, ALL, s.i), "C14")
        ctx, msg = approval[3:] if s.keeps("approved pair") or not pair else pair
        x, b = s.take(block, "idle", "committed"), block
        A, active = turn(b), x["at"] == "committed"
        s.base(len(digests) == 3 and sized(digests, 64) and len(total) == (1920 * s.sizes[b][0] if active else 64) and len(ctx) <= 255 and (not active or digests[A.index(s.i)] == x["cm"]), "C6")
        mu = ml.message_hash(dealt()[1]["pk"], ctx, msg)
        ct = H("content", s.tr, b, mu, digests, H("sum", s.pid, b, total) if active else total)
        s.open -= s.ahead and (active or not s.keeps("active binding"))
        if not active:
            s.state[b] = dict(at="approved", ct=ct, free=set(range(s.sizes[b][0])), count=0)
            return {i: s.gate(ct, s.i, i) for i in A}
        s.state[b], out = x | dict(at="bound", ct=ct, mu=mu, digests=digests, total=total), x["sd"]
        for j in set(ALL) - set(A):
            out = xor(out, H("cover", ct, j, s.i, s.gate(ct, j, s.i), size=48))
        return out

    def proof(s, b, k, x, kind):
        """The proof of step 8 with no path, or None if a test on the entries fails."""
        pub = s.public(b, k, s.i, x["pick"][k][2], x["o"][k])
        n = x["n"][k] - s.lie
        e = entries(obj(x["a"][k]), int(x["u"][k]), int(x["radius"][k] * 2**52) << 60, n, x["kc"][k], pub["O"], pub["shift"], (x["o"][k] - s.lie) % 2**13, s.view.parity(0, s.i, pub["coin"]), (BI, HALF, TOL))
        if e is None:
            return None
        w = np.zeros(len(sp.SIZES), object)
        for name, v in e.items():
            w[sp.PLACE[name]] = v
        out = sp.prove(s.view.under(s.number(k, kind)), s.i, (s.pid, b, x["ct"], k), None, w, s.part[b % 5]["kappa"], pub) | dict(salt=x["salt"][k])
        x.setdefault("entries", {})[k] = s.__dict__.setdefault("seen", {})[b, k] = w  # for the judges of plays
        return out if s.fits(b, k, out["v"]) else None

    def kept(s, x, k, proof): return dict(y=x["y"][k], ct=x["ct"], ctilde=x["pick"][k][2], o=x["o"][k], proof=proof)

    def lazily(s, b, x):
        """The lazy state. Picks and masked scores are public, and no hidden value of an eager attempt stays."""
        wiped = {name: [None if s.kind(b, k) == "eager" else copy.copy(v) for k, v in enumerate(x[name])] for name in ("a", "u", "radius", "n", "kc", "salt", "y")}
        return wiped | dict(ct=x["ct"], pick=x["pick"], o=x["o"], trees=dict(lazy=x["trees"]["lazy"]))

    @step("block", "strings")
    def score(s, block, strings):
        x, b = s.take(block, "bound"), block
        opened = [s.pad(b, i, sd) for i, sd in zip(turn(b), strings)]
        s.base(len(strings) == 3 and sized(strings, 48) and [c for c, _ in opened] == x["digests"], "C7")
        cells, g, p = (unpack(x["total"], 10) - sum(pad for _, pad in opened)) % 1024, s.private(b, 7, s.fresh()), s.part[b % 5]
        x.update(pick=[steer(x["mu"], c) for c in cells.reshape(-1, N2)], n=[], o=[], kc=[])
        for k, pick in enumerate(x["pick"]):
            kc = sp.ring(p["kappa"], pick[3]) if pick else obj([0] * 256)
            full = np.append(kc.astype(float), float(BI**2 - kc @ kc)**0.5)
            if s.aim:
                O = twist(s.tr, b, k, s.i)[1]
                x["hat"][k] = -O.T @ full / BI
                x["a"][k], x["g"][k] = np.floor(NORM * x["hat"][k] + g.random(257)), x["radius"][k] * O @ x["hat"][k]
            y = (-full @ x["g"][k] / UNIT - (BI / UNIT)**2 / 2) / STEP
            n = int(np.floor(y)) + int(g.random() < expm1(STEP * (y % 1)) / expm1(STEP)) + s.lie
            x["kc"].append(kc), x["n"].append(n), x["o"].append((n - s.view.rho(s.i, (s.pid, b, k))) % 2**13 if pick else 0)
        out, states = {}, {}
        for k in (k for k in range(s.sizes[b][0]) if s.kind(b, k) == "eager"):
            proof = s.proof(b, k, x, "eager") if x["pick"][k] and (not s.ahead or k in x["opened"]) else None
            if proof:
                states[k], out[k] = s.kept(x, k, proof), proof | dict(v=proof["v"][258:], salt=None) if s.ahead else proof
            elif not s.ahead:
                out[k] = x["leaf"][k]
        s.state[b], s.last = dict(at="scored", seed=None if s.keeps("dropped active") else x["seed"], states=states, lazy=s.lazily(b, x) if s.keeps("eager values go") else x, count=0), x
        return x["o"], x["trees"]["lazy"][0], out

    @step("block", "k", "scores")
    def prove(s, block, k, scores):
        x, b = s.take(block, "scored"), block
        lazy, x["lazy"] = x["lazy"], None
        s.base(lazy, "no state")
        try:
            s.need(lazy_only=k >= s.sizes[b][1])
            s.base(0 <= k < s.sizes[b][0] and lazy["pick"][k] and len(scores) == 3 and all(0 <= o < 2**13 for o in scores) and scores[turn(b).index(s.i)] == lazy["o"][k] and s.inside(b, k, scores), "C8")
            s.base(lazy["a"][k] is not None, "value not held")
            kind = s.twin[2] if s.twin and s.twin[:2] == (b, k) else "lazy"
            proof = s.proof(b, k, lazy, kind)
            s.base(proof, "C9, C10")
        except Refused:
            x["lazy"] = None if s.keeps("refused Prove") else lazy
            raise
        x["states"][k], x["lazy"] = s.kept(lazy, k, proof), None if s.keeps("one lazy proof") else lazy
        x["count"] *= s.keeps("count lasts")
        return proof | dict(path=lazy["trees"]["lazy"][1].get(s.place(b, k, "lazy")))

    @step("block", "calls")
    def answer(s, block, calls):
        s.base(1 <= len(calls) <= s.caps[1], "calls")
        x, out = s.take(block, "scored", "approved"), []
        for call in calls:
            try:
                out.append(s.one(block, x, call, calls))
            except Refused as e:
                s.net.refused.append((s.name, "answer", e.args[0]))
                out.append(None)
        return out

    def one(s, b, x, call, calls):
        active, k, A = x["at"] == "scored", call["k"], turn(b)
        s.base(call.keys() == {"k", "ctilde", "scores", "proofs"}, "fields")
        s.need(**{"cap active" if active else "cap idle": x["count"] < s.caps[1]})
        if active and k not in x["states"] and x["lazy"] and k >= s.sizes[b][1] and not s.keeps("proved first"):
            x["states"][k] = s.kept(x["lazy"], k, bare(call["proofs"][A.index(s.i)]))
        if k not in x["states" if active else "free"]:
            raise Refused("proved first" if active and x["lazy"] and k >= s.sizes[b][1] else "once active" if active else "once idle")
        mine = x["states"][k] if active else x
        if s.keeps("once active" if active else "once idle"):
            x["states"].pop(k) if active else x["free"].discard(k)
        x["count"] += 1
        try:
            return s.reply(b, mine, call, calls, active)
        except Refused:
            if not s.keeps("refused Answer"):
                x["count"] -= 1
                x["states"].update({k: mine}) if active else x["free"].add(k)
            raise

    def reply(s, b, mine, call, calls, active):
        k, ctilde, scores, proofs, A = call["k"], call["ctilde"], call["scores"], call["proofs"], turn(b)
        s.base(len(ctilde) == 48 and len(scores) == len(proofs) == 3 and all(0 <= o < 2**13 for o in scores), "C11")
        s.base(not active or (ctilde, scores[A.index(s.i)], enc(bare(proofs[A.index(s.i)]))) == (mine["ctilde"], mine["o"], enc(bare(mine["proof"]))), "C12")
        s.need(window=s.inside(b, k, scores))
        kinds = []
        for i, p in zip(A, proofs):
            s.base({"salt", "v", "sent", "x", "path"} <= p.keys() <= {"salt", "v", "sent", "x", "path", "kind", "index"}, "fields")
            s.base(len(p["v"]) == 311 and len(p["sent"]) == 18 and all(0 <= y < P for y in [*p["sent"], p["x"]]) and sized([p["salt"]], 32), "C11")
            kind = s.kind(b, k) if s.forms("kind") else p.get("kind", s.kind(b, k))
            place = s.place(b, k, kind) if s.forms("index") else p.get("index", s.place(b, k, kind))
            kinds.append(kind)
            if i != s.i:
                other = 64 * bool(s.count(b, "lazy" if kind == "eager" else "eager"))
                s.need(other_subroot=lambda: len(p["path"][-1]) == other,
                       paths=lambda: len(p["path"]) == depth(s.count(b, kind)) + 1 and sized(p["path"][:-1], 64) and s.climb(b, i, kind, place, s.leaf(b, k, i, p["salt"], p["v"]), p["path"]) == s.tops[i, b])
        vw = s.view_of(mine["ct"], call, calls)
        points = [sp.point(s.view.under(s.number(k, kind)), s.i, i, (s.pid, b, mine["ct"], k), (s.pid, b % 5), p, s.kappas[i, b % 5], s.public(b, k, i, ctilde, o)) for i, p, o, kind in zip(A, proofs, scores, kinds)]
        s.base(None not in points, "C11")
        delta = sum(w * y for w, y in zip(sp.field(vw, n=3), points)) % P
        parts = [int(sp.lock_share(s.view, s.i, i, vw, delta)) for i in A]
        if not active:
            return parts, None
        z = (mine["y"][:N1] + ml.times(ml.sample_in_ball(PS, ctilde), s.part[b % 5]["share"])) % Q
        s.__dict__.setdefault("plain", {})[b, k] = z  # for the judges of plays
        return parts, ml.pack((z + sum(s.veil(vw, l) for l in A if l != s.i) + s.lock(vw, s.i, int(sp.lock_key(s.view, s.i, vw)))) % Q, 23)

    @step("block", "k?")
    def drop(s, block, k=None):
        """The word of the caller: one state, or the block."""
        x = s.state[block]
        if k is not None:
            x["states"].pop(k, None)
            x["count"] *= s.keeps("count lasts")
            return True
        s.open -= bool(s.ahead and x["at"] == "committed" and not s.keeps("a drop keeps open"))
        s.state[block] = dict(at="gone")
        if not s.keeps("dropped active" if s.i in turn(block) else "dropped idle"):
            s.state[block] = s.fix(block, x["seed"]) if s.i in turn(block) else dict(at="idle")
        return True


class Lead(Trees):
    """The coordinator. It holds no secret, and a play may change what it sends."""

    def __init__(s, net, version=32, corrupt=(), caps=(EAGER_CAP, ANSWER_CAP)):
        super().__init__(net, "coordinator", True)
        d, pieces = {"version": version, "row": "stock, 5 of 5", "eager cap": caps[0], "answer cap": caps[1]}, dealt()[0]
        roots = {g: net.rng.bytes(32) for n in (1, 2, 3) for g in combinations(ALL, n)}
        s.who = {i: Signer(net, i, i in corrupt) for i in ALL}
        s.stores = {i: dict(description=d, record=H("description", d), store=dict(roots={g: x for g, x in roots.items() if i in g}, pieces={U: x for U, x in pieces.items() if i not in U})) for i in ALL}
        s.kid = [s.who[i].load(**s.stores[i]) for i in ALL]
        s.kid = None if None in s.kid else s.kid[0]

    def pool(s, sizes, told={}, **more):
        """told: other sizes for some signers. Gives True if all are ready."""
        s.sizes, s.got, who = sizes, {}, s.who
        strings = [who[i].join(kid=s.kid, S=ALL, sizes=told.get(i, sizes), caller=(64, 64), **more) for i in ALL] if s.kid else [None]
        pids = [who[i].start(strings=strings) for i in ALL] if None not in strings else [None]
        sent = [who[i].roots() for i in ALL] if None not in pids and len(set(pids)) == 1 else [None]
        if None in sent:
            return False
        (s.pid, s.coins), points = (pids[0], engine(s.net, pids[0])[0]), [who[i].toss(entries=sent) for i in ALL]
        (a, b, c), half = points[:3], pow(2, -1, P)
        tr = [who[i].ready(coefficients=[(3 * a - 3 * b + c) % P, (8 * b - 5 * a - 3 * c) * half % P, (a - 2 * b + c) * half % P]) for i in ALL]
        s.tr = tr[0]
        return None not in tr

    def commit(s, b):
        s.got[b] = dict(commits={i: s.who[i].commit(block=b) for i in turn(b)})
        return None not in s.got[b]["commits"].values()

    def approve(s, ctx, msg):
        """The act of the hosts, and no message."""
        for i in ALL:
            s.who[i].host = (s.kid, ALL, i, ctx, msg)

    def score(s, b, ctx=b"", msg=b"m", copy=None):
        """Reveal and Score, after Commit if it has not run. copy: the field in which the request names the pair, while the hosts keep what they hold."""
        if b not in s.got and not s.commit(b):
            return False
        copy or s.approve(ctx, msg)
        more = lambda i: {"approval": dict(approval=(s.kid, ALL, i, ctx, msg)), "pair": dict(pair=(ctx, msg)), None: {}}[copy]
        x, A = s.got[b], turn(b)
        digests, total = [x["commits"][i][0] for i in A], ml.pack(sum(unpack(x["commits"][i][1], 10) for i in A) % 1024, 10)
        digest = H("sum", s.pid, b, total)
        got = {i: s.who[i].reveal(block=b, digests=digests, total=total if i in A else digest, **more(i)) for i in ALL}
        if None in got.values():
            return False
        mu = ml.message_hash(dealt()[1]["pk"], ctx, msg)
        x["ct"] = ct = H("content", s.tr, b, mu, digests, digest)
        for i in A:
            for j in set(ALL) - set(A):
                got[i] = xor(got[i], H("cover", ct, j, i, got[j][i], size=48))
        sent = {i: s.who[i].score(block=b, strings=[got[l] for l in A]) for i in A}
        if None in sent.values():
            return False
        cells = (unpack(total, 10) - sum(s.pad(b, i, got[i])[1] for i in A)) % 1024
        x.update(pick=[steer(mu, c) for c in cells.reshape(-1, N2)], scores={k: [sent[i][0][k] for i in A] for k in range(s.sizes[b][0])}, proofs={}, eager={}, calls=0)
        for i in A:
            leaves, early = {}, x["commits"][i][2]
            for k in sent[i][2].keys() | early.keys():
                p = sent[i][2].get(k)
                if isinstance(p, dict):
                    x["proofs"][i, k] = p = p | dict(salt=early[k]["salt"], v=np.concatenate([early[k]["v"], p["v"]])) if early else p
                p = p or early[k]
                leaves[k] = s.leaf(b, k, i, p["salt"], p["v"]) if isinstance(p, dict) else p
            own = s.who[i].last["trees"]["eager"] if s.who[i].corrupt else s.tree(b, i, "eager", leaves)
            x["eager"][i] = own[0]
            for k in leaves:
                if (i, k) in x["proofs"]:
                    x["proofs"][i, k]["path"] = own[1].get(k, []) + [sent[i][1]]
        return True

    def good(s, b, kind): return [k for k, pick in enumerate(s.got[b]["pick"]) if s.kind(b, k) == kind and pick and s.inside(b, k, s.got[b]["scores"][k]) and (kind == "lazy" or all((i, k) in s.got[b]["proofs"] for i in turn(b)))]

    def prove(s, b, k):
        x = s.got[b]
        sent = {i: s.who[i].prove(block=b, k=k, scores=x["scores"][k]) for i in turn(b)}
        x["proofs"].update({(i, k): p | dict(path=(p["path"] or []) + [x["eager"][i]]) for i, p in sent.items() if p})
        return None not in sent.values()

    def call(s, b, *ks, bend=lambda i, call: call):
        """One request with a call for each k. Gives for each the view, the responses less locks, whether the locks opened, and the signature."""
        x, A, key = s.got[b], turn(b), dealt()[1]
        calls = [dict(k=k, ctilde=x["pick"][k][2], scores=x["scores"][k], proofs=[x["proofs"][i, k] for i in A]) for k in ks]
        sent, out = {i: s.who[i].answer(block=b, calls=[bend(i, c) for c in calls]) or [None] * len(ks) for i in ALL}, []
        for n, c in enumerate(calls):
            out.append(dict(sent={i: y[n] for i, y in sent.items()}, opened=False, signature=None))
            if None not in out[-1]["sent"].values():
                vw = s.view_of(x["ct"], bend(0, c), [bend(0, y) for y in calls])
                z = sum(unpack(sent[i][n][1], 23) - s.lock(vw, i, sum(sent[j][n][0][r] for j in ALL) % P) for r, i in enumerate(A)) % Q
                offset, w1, ctilde, ch = x["pick"][c["k"]]
                out[-1].update(vw=vw, opened=bool((abs(ml.centred(z)) < 2**20).all()), signature=st.combine(PS, key["A"], key["t1"], w1, ctilde, ch, (offset + z) % Q))
        return out

    def sign(s, ctx, msg, at_once=1, blocks=None):
        """The schedule of a signature. Gives the signature and the kind of the last call."""
        for b in blocks or range(len(s.sizes)):
            if not s.score(b, ctx, msg):
                return None
            eager = s.good(b, "eager")[:ANSWER_CAP]
            for n in range(0, len(eager), at_once):
                for out in s.call(b, *eager[n:n + at_once]):
                    if out["signature"]:
                        return out["signature"], "eager"
            for k in s.good(b, "lazy")[:len(eager) < ANSWER_CAP]:
                sig = s.prove(b, k) and s.call(b, k)[0]["signature"]
                if sig:
                    return sig, "lazy"
