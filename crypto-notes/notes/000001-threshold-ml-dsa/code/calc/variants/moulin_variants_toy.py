"""A model of the variants of Serac (proofs/serac-variants.md and proofs/serac-variants-joined.md) at full size, under a stock verifier.

Run:  python3 moulin_variants_toy.py              (about two minutes)
      python3 moulin_variants_toy.py --controls   lifts the sign modulo 2^12, weighs u by 2^44 and takes blinds off the kernel of the trace;
                                                  the three marked checks must then fail

Batches run on values: rows at the first 1, the short coin, cores with f + 1 summands and blocks that are made alone. Their outputs are dealt
as points over GR(2^62, 5), its quotients and F_q, with three lanes to a wire. The shares of a nonce, Mask and steps 4a to 4c run on these
points with pads, MACs and masks that read the view, and the rules on items are code of each signer. A stage is one item, the two lists of
Check on the top and the low part are ideal, and floats stand for exact Gaussians. In part 3 attempts have no block, and a kit is drawn again
until it passes or refuses where a move waits for this. Part 4 runs deposits and Open on seeds modulo P, with no extension, no second field and
no Answer. It tests e + a = 0, which opens the wraps, and the right guess of a small integer is read from the true values.
"""
import sys
from itertools import combinations
from pathlib import Path

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
exec((HERE / "moulin_cores_toy.py").read_text().split("def run(")[0])
V, src = {"__file__": str(HERE / "moulin_variants_table.py"), "__name__": "table"}, (HERE / "moulin_variants_table.py").read_text()
exec(src.split('print("1. Rows")')[0] + "BITS, TOP, q41" + src.split("BITS, TOP, q41")[1].split("def kit(")[0], V)
np.seterr(over="ignore")
ST, M0, u64, E5 = 2, 3, np.uint64, np.eye(5, dtype=np.uint64)
U = lambda x: x.astype(np.int64).astype(u64) if isinstance(x, np.ndarray) else np.array(np.array(x, dtype=object) % 2 ** 64, dtype=object).astype(u64)
cutto = lambda x, n: x & (np.left_shift(u64(1), np.asarray(n, u64)) - u64(1))
H = lambda *p, size=32: hashlib.shake_256(b"".join(len(x).to_bytes(4, "little") + x for x in (y.tobytes() if isinstance(y, np.ndarray) else y if isinstance(y, bytes) else repr(y).encode() for y in p))).digest(size)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def mul(a, b):      # GR(2^64, 5) on x^5 + x^2 + 1; all smaller rings are quotients
    o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (9,), u64)
    for i in range(5):
        o[..., i:i + 5] += a[..., i:i + 1] * b
    for i in range(8, 4, -1):
        o[..., i - 3] -= o[..., i]; o[..., i - 5] -= o[..., i]
    return o[..., :5]


def inv(a):
    y = E5[0]
    for _ in range(30):
        y = mul(y, a)
    for _ in range(6):
        y = mul(y, u64(2) * E5[0] - mul(a, y))
    return y


def odd_inv(a):
    y = a.copy()
    for _ in range(5):
        y = y * (u64(2) - a * y)
    return y


mat = lambda c: mul(E5, c[..., None, :])      # z @ mat(c) is z c
TR = np.array([np.trace(mat(e)) for e in E5], u64)
gram = [[int(mul(a, b) @ TR) for b in E5] + [int(i == j) for j in range(5)] for i, a in enumerate(E5)]
for c0 in range(5):
    at = next(i for i in range(c0, 5) if gram[i][c0] & 1)
    gram[c0], gram[at] = gram[at], gram[c0]
    gram[c0] = [x * pow(gram[c0][c0], -1, 2 ** 64) % 2 ** 64 for x in gram[c0]]
    gram = [x if i == c0 else [(y - x[c0] * z) % 2 ** 64 for y, z in zip(x, gram[c0])] for i, x in enumerate(gram)]
DUAL, unit = U([x[5:] for x in gram]), U([1, -1, 1, 0, 0])      # Tr(DUAL[t] z) is coordinate t of z
IN, OUT = mul(U([[1, -1, 0, 0, 0], [0, 1, 0, 0, 0], [0, -1, 1, 0, 0]]), inv(unit)), mat(mul(unit, unit)) @ U([[1, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 1]])
THETA, seen = OUT.T @ DUAL, {}
point = lambda j: U([j >> i & 1 for i in range(5)])
tr = lambda z, n: int(z @ TR) % 2 ** n
lanes = lambda v: np.concatenate([v, np.zeros(-len(v) % 3, u64)]).reshape(-1, 3)


def weight(x, node, nodes):
    if (x, node, nodes) not in seen:
        top = low = E5[0]
        for m in nodes:
            if m != node:
                top, low = mul(top, point(x) - point(m)), mul(low, point(node) - point(m))
        seen[x, node, nodes] = mul(top, inv(low))
    return seen[x, node, nodes]


value = lambda pts, x, n: cutto(sum(mul(weight(x, j, tuple(pts)), v) for j, v in pts.items()), n)


def first_one(rng, t, shape):
    g = 33 - np.frexp(rng.integers(0, 2 ** 32, shape, dtype=np.uint32).astype(np.float64))[1]
    deep = g == 33
    g[deep] += 32 - np.frexp(rng.integers(0, 2 ** 32, deep.sum(), dtype=np.uint32).astype(np.float64))[1]
    return np.minimum(g, t + 1)


table_of = lambda rows: np.array([rows[g] for g in sorted(rows)], np.int64)
ROWS = table_of(V["ROWS"])


def places(rng, shape):      # magnitude and sign
    i = rng.integers(0, 32, shape, dtype=np.uint8)
    return ROWS[first_one(rng, 61, shape) - 1, i & 15], i >> 4


class Row:
    """The constants of a scale k, the short coin, and the verdict on values."""
    def __init__(s, k):
        s.k, s.step = k, k * q / 2 ** 17
        s.L, s.g = 2 ** 17 / (9 * s.step), (2 ** 62 + k * q) // (2 * k * q)
        s.lam = 9.05 * 843 / (3 * s.step)
        s.level = int(np.ceil(s.lam / s.L * 2 ** 41)) << 21
        digits, thr = V["coin_rows"](s.L)
        s.digits = [table_of(V["deal"](n, t)) if t else None for n, _, t in digits.values()]
        s.tau = np.array([thr >> (46 - g) & 1 for g in range(1, 47)] + [0])

    def coin(s, rng, n):
        E = sum((rng.integers(0, 16, n) if t is None else t[first_one(rng, len(t) - 1, n) - 1, rng.integers(0, 16, n)]) << 4 * i for i, t in enumerate(s.digits))
        return np.where(s.tau[first_one(rng, 46, n) - 1] == 1, E % 2 ** 29 + 2 ** 40, E).astype(u64)

    number = lambda s, xn, nn: cutto((np.asarray(xn).astype(np.int64).astype(u64) << u64(44 if WRONG else 45)) + u64(s.g) * np.asarray(nn).astype(u64), 62)
    cell = lambda s, rho, E: cutto((rho >> u64(21)) + E, 41) >> u64(35)
    start = lambda s, D: (D + u64(s.level + 2 ** 56 - 1)) >> u64(56)
    verdict = lambda s, cell, D: cutto(cell - s.start(D), 6) < 33


def lifted(rng, parity, n):
    """Lanes of a drawn rho with given parities, its even root modulo 2^n and the inverse of -1 - 2 root."""
    rho = rng.integers(0, 2 ** 63, parity.shape, dtype=u64) * u64(2) + parity.astype(u64)
    root = cutto(np.where(parity == 1, ~rho, rho), n)
    return rho, root, odd_inv(~(u64(2) * root))


class Signer:
    def __init__(s, j, w):
        s.j, s.w, s.non, s.att, s.kit, s.blk = j, w, {}, {}, {}, {}

    off = lambda s, rule: rule in s.w.drop or s.j in s.w.C and rule in ("4b on true", "close the set", "bound")
    ends = lambda s, a, b: sorted((a, b)) if s.off("ends in order") else (a, b)
    mac = lambda s, step, d, to, pt=b"": H(s.w.keys[min(s.j, to), max(s.j, to)], step, d, *s.ends(s.j, to), pt)
    macs = lambda s, step, a, pt=b"": {l: s.mac(step, s.att[a]["d"], l, pt) for l in s.w.S if l != s.j}
    holds = lambda s, step, a, macs, pts=None: all(macs[l] == H(s.w.keys[min(s.j, l), max(s.j, l)], step, s.att[a]["d"], *s.ends(l, s.j), b"" if pts is None else pts[l]) for l in s.w.S if l != s.j)

    def pad(s, step, d, n, mod):
        out = np.zeros(n, u64)
        for l in s.w.S:
            if l != s.j:
                x = np.frombuffer(H(s.w.keys[min(s.j, l), max(s.j, l)], step, d, size=8 * n), u64)
                x = x if mod is None else x % u64(mod)
                out += x if s.j < l else (-x if mod is None else u64(mod) - x)
        return out

    def close(s, a):
        t = s.att.pop(a, None)
        if t:
            s.blk.update({b: "free" for b in t["blocks"] if s.blk[b] == ("bound", a)})
            n = s.non[t["nonce"]]
            n["set"].discard(a)
            if not n["set"] and (n["state"] == "bound" or n["state"] == "spent" and s.off("spent is final")):
                n["state"] = "free"

    def join(s, rid, plan):
        blocks, nonces = [b for _, _, bs in plan for b in bs], [n for _, n, _ in plan]
        if len(set(blocks)) < len(blocks) or max(map(nonces.count, nonces)) > M0 or any(s.non.get(n, {}).get("state") not in ("free", "bound") + ("spent",) * s.off("join on free or bound") for n in nonces):
            return False
        if any(s.blk.get(b) != "free" and s.blk.get(b, ("",))[0] != "bound" for b in blocks):
            return False
        for a in [a for n in nonces for a in s.non[n]["set"]] + [s.blk[b][1] for b in blocks if s.blk[b] != "free"]:
            s.close(a)
        s.blk.update({b: ("locked", rid) for b in blocks})
        for n in nonces:
            s.non[n]["state"] = ("locked", rid)
        return True

    def enter(s, rng, a, n):
        centre = q * s.non[n]["a"].astype(np.float64) / 2 ** 17
        y = np.rint(centre + rng.normal(0, s.w.V1 ** .5, 1280)).astype(np.int64)
        s.w.noise[a, s.j] = y - centre
        return y

    def passed(s, rid, plan, ys):
        for (a, n, bs), y in zip(plan, ys):
            s.att[a] = dict(nonce=n, blocks=bs, y=y, rid=rid, step="ready")
            s.blk.update({b: ("bound", a) for b in bs})
            s.non[n]["state"] = "bound"; s.non[n]["set"].add(a)

    def at(s, a, step, then):      # each step once and in order
        t = s.att.get(a)
        if t and t["step"] == step:
            t["step"] = then
            return t
        s.close(a)

    def top(s, a, msg, w1):
        t = s.at(a, "ready", 0)
        if t:
            t["d"], t["ct"] = H(H(t["rid"], a, msg, size=64), w1, size=64), hashlib.shake_256(message_hash(s.w.pk, b"", msg) + w1_encode(ps, w1)).digest(48)
            t["c"], t["cc"] = s.w.ball(t["ct"])
            if (t["cc"][1:128] ** 2).sum() > GMAX:
                return s.close(a)
        return t

    def stage(s, a, i, kit=None, const=None):
        """Marks the block of stage i spent, and with the last stage sends Mask."""
        t = s.at(a, i, ("sent", i))
        if not t or t["blocks"] and s.blk[t["blocks"][i]] != ("bound", a) or kit is not None and s.kit.get(kit, {}).get("state") != "free":
            return s.close(a)
        if t["blocks"]:
            s.blk[t["blocks"][i]] = "spent"
        if kit is None:
            return True
        k = t["kit"] = dict(s.kit[kit]); s.kit[kit] = {"state": "spent"}
        k["const"] = const if const is not None and s.off("constant from memory") else k["const"]
        t["d"] = H(t["d"], kit, size=64)
        t["om"] = np.concatenate([s.non[t["nonce"]]["u"], s.w.gam_pts[s.j], k["rho"]]).reshape(-1) @ s.w.factors(t, k)
        return int(cutto(mul(s.w.L[s.j], t["om"]) @ TR + s.pad("mask", t["d"], 1, None)[0], 62))

    def reply(s, a, i, psi, D=None):
        t = s.at(a, ("sent", i), i + 1 if D is None else "4a")
        if t:
            t["d"], t["D"] = H(t["d"], psi, D, size=64), D
            if len(psi) and (psi.min() < s.w.low or psi.max() >= s.w.high):
                s.close(a)

    def spend(s, a):
        n = s.non[s.att[a]["nonce"]]
        if (n["state"] != "bound" or a not in n["set"]) and not s.off("bound"):
            return s.close(a)
        n["state"] = "spent"
        for b in [] if s.off("close the set") else n["set"] - {a}:
            s.close(b)
        return True

    def echo(s, a):      # 4a, first round
        return s.macs("echo", a) if s.at(a, "4a", "echo") and (s.off("mark in 4a") or s.spend(a)) else None

    def listed(s, a, macs):      # 4a, second round
        t = s.at(a, "echo", "list")
        if not t or not s.holds("echo", a, macs):
            return s.close(a)
        t["p1"] = cutto(t["om"] + (0 if s.off("blind b1") else t["kit"]["b1"]), 62)
        return t["p1"], s.macs("list", a, t["p1"])

    def read(s, pts, own, n):
        pts = np.array([pts[l] if l != s.j or s.off("own point") else own for l in s.w.S])
        got = cutto(pts[:s.w.f + 1].reshape(-1) @ s.w.FIT, n).reshape(-1, 5)
        return tr(got[0], n) if (got[1:] == pts[s.w.f + 1:]).all() else None

    def second(s, a, pts, macs, core=True):      # the test of 4a, then 4b
        t = s.at(a, "list", "4b")
        if not t:
            return None
        v = s.read(pts, t["p1"], 62) if s.holds("list", a, macs, pts) else None
        if not (core and v is not None and (v + t["kit"]["const"]) % 2 ** 62 == t["D"] or s.off("4b on true")) or s.off("mark in 4a") and not s.spend(a):
            return s.close(a)
        on = (int(s.w.row.start(u64(t["D"]))) + np.arange(33)) % 64
        t["p2"] = cutto(mul(THETA[t["kit"]["lane"]], t["kit"]["cells"][on].sum(0)) + (0 if s.off("blind b2") else t["kit"]["b2"]), 1)
        return t["p2"], s.macs("verdict", a, t["p2"])

    def respond(s, a, pts, macs):      # 4c
        t, z = s.at(a, "4b", "done"), None
        if t and (s.off("MAC in 4b") or s.holds("verdict", a, macs, pts)) and s.read(pts, t["p2"], 1) == 1:
            z = (t["y"] + times(t["c"], s.w.s1_terms[s.j]) + s.pad("release", t["d"], 1280, q).astype(np.int64)) % q
        s.close(a)
        return z


class World:
    """Key, dealt points and the coordinator's records for T signers, of which the last ones may be corrupt."""
    def __init__(w, T, f, k, seed, corrupt=0):
        w.rng = rng = np.random.default_rng(seed)
        w.T, w.f, w.row, w.S, w.drop, w.noise, w.count, w.memo = T, f, Row(k), tuple(range(1, T + 1)), (), {}, 0, {}
        w.C, w.H = w.S[T - corrupt:], w.S[:T - corrupt]
        w.V1, w.V2 = (HIDDEN * w.row.step ** 2 + 32 * 1183 ** 2) / (T - f), 1200 ** 2 / (T - f)
        w.L, base = {j: weight(0, j, w.S) for j in w.S}, w.S[:f + 1]
        w.FIT = np.concatenate([np.concatenate([mat(weight(x, j, base)) for x in (0,) + w.S[f + 1:]], 1) for j in base])
        powers = [[point(j)] for j in w.S]
        for p in powers:
            p.extend([None] * (f - 1))
            for i in range(1, f):
                p[i] = mul(p[i - 1], p[0])
        w.SH = np.concatenate([np.concatenate([mat(p[i]) for p in powers], 1) for i in range(f)])
        w.s1, w.gam = key(rng)
        rho, w.s2 = rng.bytes(32), rng.integers(-4, 5, 1536)
        w.A = expand_a(ps, rho); w.t = (w.mv(w.s1) + w.s2) % q; w.t1 = power2round(w.t)[0]; w.pk = pk_encode(rho, w.t1)
        w.keys = {p: rng.bytes(32) for p in combinations(w.S, 2)}
        w.gam_pts = dict(zip(w.S, w.share(np.outer(U(w.gam[:128]), E5[0]), 62)))
        co = [w.s1 % q] + [rng.integers(0, q, 1280) for _ in range(f)]
        lq = lambda j: int(np.prod([l * pow(l - j, -1, q) % q for l in w.S if l != j], dtype=object)) % q
        w.s1_terms = {j: centred(sum(x * pow(j, i, q) % q for i, x in enumerate(co)) % q * lq(j)) for j in w.S}
        w.Lo, w.Up = (f + 1) * 2 ** (23 - b) - (q >> b), f + 1 + 16
        w.low, w.high, w.sg, w.nonces, w.kits, w.blocks, w.atts, w.spare = w.Lo + 16 * 196, q - w.Up - 16 * 196, {j: Signer(j, w) for j in w.S}, {}, {}, {}, {}, []

    mv = lambda w, v: mat_vec(w.A, v % q, ZETAS)
    share = lambda w, v, n: cutto((w.rng.integers(0, 2 ** 64, (len(v), 5 * w.f), dtype=u64) @ w.SH).reshape(len(v), w.T, 5).transpose(1, 0, 2) + v, n)

    def name(w, kind):
        w.count += 1
        return kind, w.count

    def ball(w, ct):
        if ct not in w.memo:
            c = sample_in_ball(ps, ct); w.memo[ct] = c, star(c, c)
        return w.memo[ct]

    def factors(w, t, k):
        if (t["ct"], k["name"]) not in w.memo:
            one = [lanes(U(t["c"]) << u64(44 if WRONG else 45)) @ THETA, np.outer(U(t["cc"][:128] * np.r_[1, [2] * 127]) * u64(w.row.g), DUAL[0]), np.outer(k["fac"], THETA[k["lane"]])]
            w.memo[t["ct"], k["name"]] = mat(np.concatenate(one)).reshape(-1, 5)
        return w.memo[t["ct"], k["name"]]

    def nonce(w, test=False):
        m, sign = places(w.rng, 1280)
        x, name, parts, const = m * (1 - 2 * sign.astype(np.int64)), w.name("nonce"), [], np.zeros(1280, u64)
        for i in range(6):
            p = sign if i == 5 else w.rng.integers(0, 2, 1280)
            rho, root, iv = lifted(w.rng, p, 17 - i if i < 5 else 12 if WRONG else 17)
            e = ((m >> i & 1) ^ sign ^ p).astype(u64) * u64(i < 5)
            fac = (u64(1) - u64(2) * e) * iv * U(2 ** i if i < 5 else -31)
            const += e * u64(2 ** i) - fac * root
            parts.append((fac, w.share(lanes(rho) @ IN, 17)))
        u = star(x, w.s1)
        for j, pts in zip(w.S, w.share(lanes(U(u)) @ IN, 17)):
            a = sum(fac * (P_[j - 1] @ (mat(w.L[j]) @ OUT)).reshape(-1)[:1280] for fac, P_ in parts) + const * u64(j == 1)
            w.sg[j].non[name] = dict(state="free", set=set(), a=cutto(u64(w.row.k) * a, 17), u=pts)
        w.nonces[name] = x
        if test:      # the shares, and four coefficients of u as sums of products on points
            y, at, good = w.share(np.outer(U(w.s1), E5[0]), 17), np.arange(1280), 0
            for t in (0, 1, 100, 255):
                other, sg = y[:, at // 256 * 256 + (at - t) % 256], U(np.where(at % 256 >= t, 1, -1))
                terms = [(sg * (const * (mul(w.L[j], other[j - 1]) @ mat(DUAL[0]) @ TR) + sum(fac * (mul(mul(P_[j - 1][at // 3], other[j - 1]), w.L[j]) @ OUT)[at, at % 3] for fac, P_ in parts))).sum() for j in w.S]
                good += int(cutto(np.array(terms).sum(), 17)) == u[t] % 2 ** 17
            return bool((sum(s.non[name]["a"].astype(np.int64) for s in w.sg.values()) % 2 ** 17 == w.row.k * x % 2 ** 17).all()), good
        return name

    def pool(w, number=None, want=None):
        """Three kits in the lanes of one set of wires. The first may be drawn again until its verdict on a number is the one wanted."""
        while True:
            rho, E = w.rng.integers(0, 2 ** 62, 3, dtype=u64), w.row.coin(w.rng, 3)
            cell = w.row.cell(rho, E)
            if want is None or w.row.verdict(cell[:1], cutto(number + rho[:1], 62))[0] == want:
                break
        n = np.arange(62, dtype=u64)[:, None]
        val, root, iv = lifted(w.rng, rho >> n & u64(1), u64(62) - n)
        z = w.rng.integers(0, 2 ** 64, (6, 5), dtype=u64)
        z -= 0 if WRONG else np.outer((z @ TR) * u64(pow(5, -1, 2 ** 64)), E5[0])
        pts, names = w.share(np.concatenate([val @ IN, z, (cell == np.arange(64, dtype=u64)[:, None]).astype(u64) @ IN]), 62), [w.name("kit") for _ in range(3)]
        for l, name in enumerate(names):
            w.kits[name] = dict(name=name, lane=l, fac=iv[:, l] << n[:, 0], const=int(cutto(-(root[:, l] * iv[:, l] << n[:, 0]).sum(keepdims=True), 62)[0]), roots=root)
            for j, s in w.sg.items():
                s.kit[name] = dict(w.kits[name], state="free", rho=pts[j - 1, :62], b1=pts[j - 1, 62 + l], b2=cutto(pts[j - 1, 65 + l], 1), cells=cutto(pts[j - 1, 68:], 1))
            w.kits[name].update(rho=rho, E=E, cell=cell)
        return names

    def block(w, i):      # a batch of blocks alone
        name, xi = w.name("block"), w.rng.integers(0, q, (w.f + 1, 1536 // ST))
        bits = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
        w.blocks[name] = i, xi.sum(0) % q, ((((-xi) % 16) << b) + (bits >> (23 - b))).sum(0) % 2 ** (b + 4) >> (b - 5)
        for s in w.sg.values():
            s.blk[name] = "free"
        return name

    def batch(w, nonces, cores=True):
        """One attempt for each listed nonce. With no cores an attempt has no block and a random top."""
        rid, first, rng = w.rng.bytes(64), w.sg[1], w.rng
        free = [[n for n, v in first.blk.items() if v == "free" and w.blocks[n][0] == i] for i in range(ST)]
        plan = [(w.name("attempt"), n, [free[i].pop() if free[i] else w.block(i) for i in range(ST)] if cores else []) for n in nonces]
        if not all([s.join(rid, plan) or j in w.C for j, s in w.sg.items()]):
            return []
        ys = {j: [s.enter(rng, a, n) for a, n, _ in plan] for j, s in w.sg.items()}
        for j, s in w.sg.items():
            s.passed(rid, plan, ys[j])
        for i, (a, n, bs) in enumerate(plan):
            t = w.atts[a] = dict(nonce=n, y=sum(y[i] for y in ys.values()), w1=rng.integers(0, 16, 1536))
            if cores:
                xi, top, om, cen = np.concatenate([w.blocks[x][1] for x in bs]), np.concatenate([w.blocks[x][2] for x in bs]), (q - 1) >> r, (w.Lo - w.Up) // 32
                yp, u = np.rint(rng.normal(0, w.V2 ** .5, (w.T, 1536))).astype(np.int64).sum(0), rng.integers(0, 16, (w.f + 1, 1536)).sum(0)
                d = rng.integers(0, q, (w.T, 1536)); d[-1] = (w.mv(t["y"]) + yp + (u - xi) * pow(16, -1, q) + G2 + cen - d[:-1].sum(0)) % q
                J = ((d // om).sum(0) + w.T // 2 + 2 >> 2 << 2) % 2 ** r
                t.update(w1=(((top + (J >> 2)) >> 5) + u) % 16, xq=(xi + 16 * J * om) % q, rest=yp - centred(d.sum(0) - J * om) + G2 + cen, u=u)
                for s in w.sg.values() if (d == q - 1).any() else ():      # void: its blocks are dropped
                    s.blk.update({x: "dropped" for x in bs}); s.close(a)
        return [a for a, _, _ in plan]

    def opened(w, a, msg):
        """Top. Gives the challenge, the shift and the number of the test, or nothing."""
        t = w.atts[a]
        if not all([s.top(a, msg, t["w1"]) for s in w.sg.values()]):
            return None
        g = w.sg[1].att[a]; t["c"], t["ct"], t["nu"] = g["c"], g["ct"], times(g["c"], w.s1)
        t["number"] = w.row.number([w.nonces[t["nonce"]] @ t["nu"]], [t["nu"] @ t["nu"]])
        return t

    def stages(w, a, kit, shift=0, lie=False):
        """Low part and Mask. Gives the number of blocks spent, and D if all go on. The reply is D plus a shift."""
        t, n = w.atts[a], 1536 // ST
        psi = t["psi"] = (t["xq"] - 16 * times(t["c"], w.s2)) % q if "xq" in t else np.zeros(0, np.int64)
        for i in range(ST):
            name = kit() if i == ST - 1 else None
            const = name and w.kits[name]["const"]
            out = [s.stage(a, i, name, name and lie and (const + shift) % 2 ** 62) for s in w.sg.values()]
            if None in out:
                return i, None
            D = name and (sum(out) + const) % 2 ** 62
            for s in w.sg.values():
                s.reply(a, i, psi[i * n:(i + 1) * n], name and (D + shift) % 2 ** 62)
            if any(a not in w.sg[j].att for j in w.H):
                return i + 1, None
        t["kit"] = w.kits[name]
        return ST, D

    def step(w, a, what, got=None, who=None):
        """One round of step 4 with true messages. got holds the messages of the round before."""
        pts = got and isinstance(got[1], tuple) and {l: v[0] for l, v in got.items()}
        out = {j: getattr(w.sg[j], what)(a, *([] if got is None else [pts, {l: v[1][j] for l, v in got.items() if l != j}] if pts else [{l: v[j] for l, v in got.items() if l != j}])) for j in who or w.S}
        return None if any(v is None for v in out.values()) else out

    def release(w, a):
        got = None
        for what in ("echo", "listed", "second", "respond"):
            got = w.step(a, what, got)
            if got is None:
                return what
        return centred(sum(got.values()))


def honest(T, f, k, count, seed):
    w, ready, lean, st = World(T, f, k, seed), [], [], dict.fromkeys("made opened blocks kits calls true passed ok wrong off turned".split(), 0)
    shares, coefs = w.nonce(test=True)
    check(f"marked: among {T} the shares of a nonce sum to k x modulo 2^17, and {coefs} of 4 coefficients of u are true as sums of products on points", shares and coefs == 4)

    def kit():
        w.spare = w.spare or w.pool(); st["kits"] += 1
        return w.spare.pop()
    for i in range(count):
        msg = b"m%d" % i
        while st["made"] < 12 * count:
            while not any(a in w.sg[1].att for a in ready):      # six attempts on two nonces
                free = [n for n, v in w.sg[1].non.items() if v["state"] == "free"][:2]
                ready = w.batch((free + [w.nonce() for _ in range(2 - len(free))]) * M0); st["made"] += len(ready)
            a = ready.pop(0)
            st["opened"] += a in w.sg[1].att
            t = w.opened(a, msg) if a in w.sg[1].att else None
            if not t:
                continue
            n, D = w.stages(a, kit); st["blocks"] += n
            if D is None:
                continue
            z, row, k_ = w.release(a), w.row, t["kit"]; st["calls"] += 1; pass_ = bool(row.verdict(k_["cell"][k_["lane"]], u64(D))); st["true"] += z == "respond" if isinstance(z, str) and not pass_ else pass_ and not isinstance(z, str)
            theta = -(2 * row.step * (w.nonces[t["nonce"]] @ t["nu"]) + t["nu"] @ t["nu"]) / (18 * row.step ** 2)
            room = int(k_["E"][k_["lane"]]) * row.L / 2 ** 41 - row.lam - (-(D / 2 ** 62 + row.lam / row.L)) % (1 / 64) * row.L
            st["off"] += pass_ != (room + theta >= 0) and abs(room + theta) > 2 ** -17; st["turned"] += pass_ != (room - theta >= 0)
            if isinstance(z, str):
                continue
            st["passed"] += 1; lean.append(z @ t["nu"] / np.sqrt(t["nu"] @ t["nu"] * (9 * row.step ** 2 + T * w.V1)))
            xq = (16 * (w.mv(z) - times(t["c"], w.t) + t["rest"]) + t["u"]) % q
            X = xq + q * ((t["u"] - xq) % 16); st["wrong"] += int(((X // q != t["w1"]) | (X % q != t["psi"])).sum())
            hh = decompose(ps, (w.mv(z) - times(t["c"], w.t1 << 13)) % q)[0] != t["w1"]
            if abs(z).max() < G1 - 196 and hh.sum() <= 55:
                st["ok"] += stock_verify(ps, w.pk, b"", msg, sig_encode(ps, t["ct"], z, hh))
                break
    want = exp(-w.row.lam) * (1 - exp(-w.row.L / 64)) / (w.row.L / 64)
    check(f"marked: in {st['true']} of {st['calls']} honest calls step 4a gave true, and responses left exactly on a pass", st["true"] == st["calls"])
    check(f"marked: {st['off']} of {st['calls']} verdicts miss the test of Lemma 6 ({st['turned']} with the sign of theta turned)", st["off"] == 0)
    if not WRONG:
        check("%d of %d signatures verify; attempts made %.2f, opened %.2f, cores %.2f, nonces %.2f, kits %.2f | test %.3f (model %.3f) | false lifts %d in %d releases, which lean %.2f +- %.2f" % (
            st["ok"], count, *(x / count for x in (st["made"], st["opened"], st["blocks"] / ST, st["calls"], st["kits"])), st["passed"] / st["calls"], want, st["wrong"], st["passed"], np.mean(lean), np.std(lean) / len(lean) ** .5),
            st["ok"] == count and st["wrong"] == 0 and abs(st["passed"] / st["calls"] - want) < 0.08)


print("1. Signing, in batches of six attempts on two nonces and in two stages")
if WRONG:
    honest(5, 2, 480, 12, 1)
    print(len(bad), "of 3 marked checks fail")
    sys.exit(len(bad) != 3)
honest(5, 2, 480, 200, 1)
honest(17, 8, 480, 150, 2)

print("2. The test on values, with integers modulo 2^62 and the short coin, at k = 320: the lean of a response along its shift, in deviations")
rng, row, count = np.random.default_rng(8), Row(320), 400000
s1 = key(rng)[0]
pool = sorted((times(c, s1) for c in (sample_in_ball(ps, rng.bytes(48)) for _ in range(200)) if (star(c, c)[1:128] ** 2).sum() <= GMAX), key=lambda v: v @ v)
nu = np.array([pool[-1], pool[len(pool) // 2]]); size = np.sqrt((nu ** 2).sum(1))
xn = np.concatenate([(lambda m, s: (m * (1. - 2 * s)) @ nu.T)(*places(rng, (2000, 1280))) for _ in range(count // 2000)])


def tested(i, shift=0):
    rho = rng.integers(0, 2 ** 62, count, dtype=u64)
    return row.verdict(row.cell(rho, row.coin(rng, count)), cutto(row.number(xn[:, i], int(nu[i] @ nu[i])) + rho + u64(shift << 56), 62))


noise, wide, first, second, false = rng.normal(0, HIDDEN ** .5, count), (9 + HIDDEN) ** .5, tested(0), tested(1), tested(0, 21)
lean, kept = ((xn[:, 0] / size[0] + noise + x / row.step) / wide for x in (size[0], nu[0] @ nu[1] / size[0]))
res = {n: (v.mean(), v.std() / len(v) ** .5) for n, v in (("test", lean[first]), ("no test", lean), ("a second release on the nonce, along the first shift", kept[first & second]), ("the same with no first release", kept[second]), ("a verdict on D plus 21 cells", lean[false]))}
check("; ".join("%s %.4f +- %.4f" % (n, *v) for n, v in res.items()) + "; pass rates %.3f and %.3f" % (first.mean(), false.mean()),
      abs(res["test"][0]) < 3 * res["test"][1] and res["no test"][0] > 3 * res["no test"][1] and res["a second release on the nonce, along the first shift"][0] < -3 * res["test"][1] and abs(res["the same with no first release"][0]) < 3 * res["test"][1] and res["a verdict on D plus 21 cells"][0] < -0.9)
pair = np.array([a @ c for a, c in combinations(pool, 2)]) / (9 * row.step ** 2)
likely = lambda v: log2(np.convolve(np.bincount((v - v.min()).astype(int)), np.ones(201) / 201, "valid").max() / len(v))
print("   two verdicts on one nonce both pass with a chance whose logarithm follows the key by %.1e (deviation over pairs of shifts); the likeliest value of <c, u> has chance 2^%.1f, and 2^%.1f for a difference on two nonces" % (
    pair.std(), likely(xn[:, 1]), likely(xn[:, 1] - np.roll(xn[:, 1], 1))))


def ready(w, n, wants, shift=0, lie=False, nonce=None):
    """n attempts on one nonce, each through Mask under a kit of its own."""
    while True:
        atts = w.batch([nonce or w.nonce()] * n, cores=False)
        opened = [w.opened(a, b"m") for a in atts]
        if not atts or all(opened):
            break
    return [(a, t, w.stages(a, lambda: w.pool(t["number"], want)[0], shift, lie)[1]) for a, t, want in zip(atts, opened, wants)]


true_z = lambda t, z: not isinstance(z, str) and z is not None and bool((z == centred(t["y"] + t["nu"])).all())
verdict = lambda w, t, D: int(w.row.verdict(t["kit"]["cell"][:1], np.array([D], u64))[0])
through = lambda w, pts, n, at: {l: value(pts, l, n) if l not in pts else pts[l] for l in at}
ONE = E5[0] * u64(pow(5, -1, 2 ** 64))      # an element of trace 1


def upto(w, a, last):
    got = None
    for what in ("echo", "listed", "second")[:last]:
        got = w.step(a, what, got)
        if got is None:
            break
    return got


def left_open(w):
    (a, t, _), (a2, t2, _) = ready(w, 2, (1, 1))
    return true_z(t, w.release(a)) and true_z(t2, w.release(a2))


def set_free(w):
    (a, t, _), = ready(w, 1, (1,))
    return true_z(t, w.release(a)) and any(true_z(t2, w.release(a2)) for a2, t2, _ in ready(w, 1, (1,), nonce=t["nonce"]))


def invert(m):      # a matrix modulo 2^64
    rows = [[int(x) for x in r] + [int(i == j) for j in range(len(m))] for i, r in enumerate(m)]
    for c in range(len(m)):
        at = next(i for i in range(c, len(m)) if rows[i][c] & 1)
        rows[c], rows[at] = rows[at], rows[c]
        rows[c] = [x * pow(rows[c][c], -1, 2 ** 64) % 2 ** 64 for x in rows[c]]
        rows = [x if i == c else [(y - x[c] * z) % 2 ** 64 for y, z in zip(x, rows[c])] for i, x in enumerate(rows)]
    return U([x[len(m):] for x in rows])


def bare_first(w, lanes_of_u=False):      # reads c s1 squared and the low 45 bits of the masks of all three kits, digit by digit
    (a, t, _), = ready(w, 1, (None,))
    k_, rest = t["kit"], value({l: v[0] for l, v in upto(w, a, 2).items()}, 0, 62)
    rest = rest - (k_["fac"][:, None] * mul(THETA[0], k_["roots"] @ IN)).sum(0)
    base, got = list(mul(THETA[0], IN)) + [DUAL[0]], np.zeros(4, object)
    for i in range(45):
        fit = [c for c in range(16) if ((sum(base[l] * u64(c >> l & 1) for l in range(4)) ^ rest >> u64(i)) & u64(1) == 0).all()]
        if len(fit) != 1:
            return False
        bits = [fit[0] >> l & 1 for l in range(4)]
        rest = rest - sum(base[l] * u64(bits[l]) * k_["fac"][i] * ~(u64(2) * k_["roots"][i, l]) for l in range(3)) - base[3] * u64(bits[3] << i)
        got += np.array([x << i for x in bits], object)
    if lanes_of_u:      # above bit 45 three coordinates hold the masks, and the other two hold the parts of <c, u> in the second and the third lane
        rest = cutto(rest - base[3] * u64((w.row.g * (got[3] * pow(w.row.g, -1, 2 ** 45) % 2 ** 45) - got[3]) % 2 ** 62), 62) >> u64(45)
        parts = rest @ invert(np.array(base[:3] + [mul(THETA[l], IN[l]) for l in (1, 2)]))
        return bool((cutto(parts[3:], 17) == cutto(lanes(U(t["c"] * star(w.nonces[t["nonce"]], w.s1))).sum(0)[1:], 17)).all())
    return all(got[l] == int(k_["rho"][l]) % 2 ** 45 for l in range(3)) and got[3] == w.row.g * int(t["nu"] @ t["nu"]) % 2 ** 45


def bare_second(w):      # reads whether the cells of the other two kits lie in the arc of this D
    (a, t, D), = ready(w, 1, (None,))
    v = value({l: x[0] for l, x in upto(w, a, 3).items()}, 0, 1)
    return bool((v == cutto(mul(THETA[0], w.row.verdict(t["kit"]["cell"], np.array([D] * 3, u64)).astype(u64) @ IN), 1)).all())


def false_d(w, lie=False):      # a response or a refusal on D plus 21 cells
    (a, t, D), = ready(w, 1, (None,), 21 << 56, lie)
    z = w.release(a)
    if true_z(t, z):
        n = t["nu"] / np.sqrt(t["nu"] @ t["nu"])
        leans.append((z - sum(w.noise[a, j] for j in w.C)) @ n / np.sqrt(9 * w.row.step ** 2 + len(w.H) * w.V1))
    return true_z(t, z) if verdict(w, t, (D + (21 << 56)) % 2 ** 62) else z == "respond"


def bent(w, own):      # a response on a refusal: the list goes through the signer's own point, or through the other honest points
    (a, t, _), = ready(w, 1, (0,))
    got, d, out = upto(w, a, 3), w.sg[1].att[a]["d"], []
    for j in w.H:
        keep = [j] + list(w.C[:w.f - 1]) if own else [l for l in w.H if l != j]
        pts = through(w, {0: ONE} | {l: got[l][0] for l in keep}, 1, w.S)
        out.append(w.sg[j].respond(a, pts, {l: w.sg[l].mac("verdict", d, j, pts[l]) if l in w.C else got[l][1][j] for l in w.S if l != j}))
    if any(z is None for z in out):
        return False
    mine = [(w.sg[j].att[a]["y"] + times(t["c"], w.s1_terms[j]) + w.sg[j].pad("release", d, 1280, q).astype(np.int64)) % q for j in w.C]
    return true_z(t, centred(sum(out + mine)))


def mirrored(w, mixed):      # on a refusal a signer gets its own point and MAC back from all other honest signers, or from those that the coordinator picks so that the trace is 1
    (a, t, _), = ready(w, 1, (0,))
    got, d, out = upto(w, a, 3), w.sg[1].att[a]["d"], []
    for j in w.H:
        rest = [l for l in w.H if l != j]
        lists = [(back, {l: got[j if l in back else l][0] for l in w.H}) for n in range(len(rest), 0, -1) for back in combinations(rest, n)][:None if mixed else 1]
        back, pts = next((x for x in lists if tr(value(x[1], 0, 1), 1)), lists[0])
        pts = through(w, pts, 1, w.S)
        out.append(w.sg[j].respond(a, pts, {l: w.sg[l].mac("verdict", d, j, pts[l]) if l in w.C else got[j][1][l] if l in back else got[l][1][j] for l in w.S if l != j}))
    mine = [(w.sg[j].att[a]["y"] + times(t["c"], w.s1_terms[j]) + w.sg[j].pad("release", d, 1280, q).astype(np.int64)) % q for j in w.C]
    return sum(z is not None for z in out), all(z is not None for z in out) and true_z(t, centred(sum(out + mine)))


def bent_first(w):      # true on a false D
    (a, t, D), = ready(w, 1, (None,), 21 << 56)
    got, d = upto(w, a, 2), w.sg[1].att[a]["d"]
    for j in w.H:
        pts = through(w, {0: cutto(ONE * u64((D + (21 << 56) - t["kit"]["const"]) % 2 ** 62), 62)} | {l: got[l][0] for l in w.H if l != j}, 62, w.S)
        if w.sg[j].second(a, pts, {l: w.sg[l].mac("list", d, j, pts[l]) if l in w.C else got[l][1][j] for l in w.S if l != j}) is None:
            return False
    return True


def two_verdicts(w):
    runs = [(a, t, D, upto(w, a, 2)) for a, t, D in ready(w, 2, (None, None))]
    if any(x[3] is None for x in runs):
        return False
    read = [w.step(a, "second", got, (j,) + w.C) for j, (a, t, D, got) in zip(w.H, runs)]
    return all(x and tr(value({l: v[0] for l, v in x.items()}, 0, 1), 1) == verdict(w, t, D) for x, (a, t, D, _) in zip(read, runs))


print("3. Moves of the coordinator with f corrupt signers among 2f + 1: successes under all rules, and with the named rules dropped")
leans = []
for T, f, moves in ((5, 2, (("close the set, bound", "a second release on a spent nonce, by an attempt that stays open and with no test on bound", left_open, 8, 0), ("spent is final", "a second release, after a close has set the nonce free", set_free, 8, 0),
                            ("blind b1", "the first list gives the squared shift and 45 bits of the masks of three kits", bare_first, 8, 0), ("blind b2", "the second list tells whether the cells of two other kits lie in the arc of this D (a guess fits once in 16)", bare_second, 160, 20),
                            ("4b on true", "a verdict on a false D", false_d, 60, 0), ("constant from memory", "a verdict on a false D, with a constant from the request", lambda w: false_d(w, True), 60, 0),
                            ("MAC in 4b", "a response on a refusal, with lists bent through each own point", lambda w: bent(w, True), 8, 0), ("mark in 4a", "two verdicts on one nonce", two_verdicts, 8, 0))),
                    (5, 2, ()), (17, 8, ()),
                    (5, 2, (("join on free or bound", "a second release, after a join has taken the spent nonce", set_free, 8, 0), ("blind b1", "the first list also gives the parts of <c, u> in two of the three lanes", lambda w: bare_first(w, True), 8, 0)))):
    moves = moves or (("own point", "a response on a refusal, with lists bent through the other honest points", lambda w: bent(w, False), 6, 0), ("own point", "true on a false D in the same way", bent_first, 6, 0))
    w = World(T, f, 480, 3, corrupt=f)
    for rule, what, move, n, most in moves:
        got = []
        for w.drop in ((), rule.split(", ")):
            got.append(sum(bool(move(w)) for _ in range(n)))
        check(f"T = {T}, {rule}: {what}: {got[0]} and {got[1]} of {n}", got[0] <= most and got[1] == n)
w, got = World(5, 2, 480, 4, corrupt=2), []
for w.drop in (("close the set",), ("bound",)):
    got.append(sum(bool(left_open(w)) for _ in range(8)))
check(f"T = 5, a second release by an attempt that stays open, with only the close or only the test on bound dropped: {got[0]} and {got[1]} of 8", got == [0, 0])
w.C, w.H = (1, 2), (3, 4, 5)
for mixed, n, what in ((False, 500, "a constant list under its own MACs"), (True, 200, "a constant list or, where its trace is 0, a list that mixes its own point and MAC with true ones")):
    got = []
    for w.drop in ((), ("ends in order",)):
        got.append(np.array([mirrored(w, mixed) for _ in range(n)]).sum(0))
    check(f"T = 5 with signers 1 and 2 corrupt, ends in order: a signer responds on a refusal to {what}: {got[0][0]} and {got[1][0]} of {3 * n}; all three do, and the response shows: {got[0][1]} and {got[1][1]} of {n}",
          not got[0].any() and got[1][1] > 0 and (mixed or abs(got[1][0] - 750) < 60))
check("the %d responses on a false D lean %.2f +- %.2f deviations" % (len(leans), np.mean(leans), np.std(leans) / len(leans) ** .5), np.mean(leans) < -0.6)

print("4. Deposits and blinds on seeds modulo P, two corrupt. The wraps open exactly if e + a = 0")
rnd, g480, near = np.random.default_rng(5), 330 * 2 ** 16 // 480, lambda v: (P >> 17) * v + (v >> 16)
lag = lambda j, nodes, at=0: int(np.prod([(at - l) * pow(j - l, -1, P) % P for l in nodes if l != j], dtype=object)) % P
pad = lambda h, l, *label: int.from_bytes(H("hand", h, l, *label), "little") % P
dot = lambda c, v: sum(int(x) * y for x, y in zip(c, v)) % P
s1, gam = key(rnd)


class Wire:
    """Values from the seeds of a set-up. less is the part that the corrupt pair knows, and the rest is the hidden piece times phi."""
    def __init__(s, holders, C, pieces, plus):
        phi = {U_: {j: lag(0, (0,) + U_, j) for j in (0,) + holders} for U_ in pieces}
        s.at = {j: [(x + sum(v[i] * phi[U_][j] for U_, v in pieces.items())) % P for i, x in enumerate(plus)] for j in (0,) + holders}
        s.hid, s.phi = pieces[C], phi[C]
        s.less = {j: [(x - y * s.phi[j]) % P for x, y in zip(s.at[j], s.hid)] for j in s.at}


drawn = lambda holders, C, n: Wire(holders, C, {U_: [int(x) for x in rnd.integers(0, P, n)] for U_ in combinations(holders, 2)}, [0] * n)


def u_hat(holders, C):
    u, pieces = star((lambda m, s: m * (1 - 2 * s.astype(np.int64)))(*places(rnd, 1280)), s1), {U_: rnd.integers(0, 2 ** 17, 256) for U_ in combinations(holders, 2)}
    e = (u - sum(pieces.values())) % 2 ** 17
    w = Wire(holders, C, {U_: [near(int(x)) for x in v] for U_, v in pieces.items()}, [near(int(x)) for x in e])
    w.u, w.base = u, (-e - sum(v for U_, v in pieces.items() if U_ != C)) % 2 ** 17      # the hidden piece is u plus this, modulo 2^17
    return w


def ratios(diff, less, phi, span):
    """diff[i] = k (less[i] + phi v[i]) for an unknown k and v = 330 q r + a small term. Gives all r, if one r[0] fits two further places."""
    lo, small = span
    r0 = np.arange(lo, 2 ** 17, dtype=np.int64)
    for eps in small:
        good = np.ones(len(r0), bool)
        for i in (1, 2):
            al = diff[i] * pow(diff[0], -1, P) % P
            a, be = al * (P >> 17) % P, ((al * less[0] - less[i]) * pow(phi, -1, P) + al * eps + al * (P >> 17) * lo) % P
            v = (a * 512 % P * ((r0 - lo) >> 9) + a * ((r0 - lo) & 511) + be + 2) % P
            good &= v % (P >> 17) < 5
        for x in r0[good]:
            k_ = diff[0] * pow(less[0] + phi * ((P >> 17) * int(x) + eps), -1, P) % P
            return np.array([((d * pow(k_, -1, P) - l) * pow(phi, -1, P) + 2) % P // (P >> 17) for d, l in zip(diff, less)])


five, S3, C = (1, 2, 3, 4, 5), (1, 2, 3), (1, 2)
deposit = lambda h, panel, lam, w, *label: [(lag(h, panel) * lam.at[h][0] * x + sum(pad(h, l, *label, i) for l in S3)) % P for i, x in enumerate(w.at[h])]
known = lambda h, *label: [sum(pad(h, l, *label, i) for l in S3 if l in C) for i in range(256)]
for what, named in (("pool", lambda pool, batch: (batch,)), ("batch", lambda pool, batch: (pool,))):
    got = []
    for label in (lambda pool, batch: (pool, batch), named):
        lam, w1, two = [drawn(five, C, 1) for _ in range(2)], u_hat(five, C), what == "batch"
        w2 = u_hat(five, C) if two else w1
        names = [label(0, 0), label(0, 1) if two else label(1, 0)]
        diff = [(a - b - c + d) % P for a, b, c, d in zip(deposit(4, five, lam[0], w1, *names[0]), deposit(4, five, lam[not two], w2, *names[1]), known(4, *names[0]), known(4, *names[1]))]
        less = [(a - b * two) % P for a, b in zip(w1.less[4], w2.less[4])]
        found = ratios(diff, less, w1.phi[4], (-2 ** 17, (-1, 0, 1)) if two else (0, (0, 1)))
        got.append(0 if found is None else int(((found - w1.base + w2.base * two - w1.u + w2.u * two) % 2 ** 17 == 0).sum()))
    check(f"hand pads that do not name the {what}: two deposits of a helper give {got[1]} of 256 coefficients of {'u less that of another nonce' if two else 'u'}, and {got[0]} if they name it", got == [0, 256])


def opens(holders, C, panel, own, other, right, kept):
    """The signers read their points of the nonce from memory. panel is that of the pool and own that of the batch, and other says that an honest helper deposits lambda u
    for another nonce. kept names the rules that stand. The adversary guesses <c, u> (less that of the other nonce), fits a false D to this guess and shifts e."""
    two, own = own != panel, panel if "weights" in kept else own
    lam, a, rh, w1 = drawn(holders, C, 1), drawn(holders, C, 1), drawn(holders, C, 1), u_hat(holders, C)
    w2, gm = u_hat(holders, C) if other else w1, drawn(holders, C, 1)
    c = sample_in_ball(ps, rnd.bytes(48)); fixed = lambda j: (g480 * gm.at[j][0] + rh.at[j][0]) % P
    D, helpers = (dot(c, w1.at[0]) + fixed(0)) % P, [h for h in panel if h not in S3]
    G1_, G2_ = (dot(c, [near(int(x)) for x in w.base]) + (P >> 17) * (int(c @ w.u) + (not right) * (w is w1)) for w in (w1, w2))      # it reads u through <c, u> only
    err = {h: (lag(h, own) * (dot(c, w2.less[h]) + w2.phi[h] * G2_) - lag(h, panel) * (dot(c, w1.less[h]) + w1.phi[h] * G1_)) % P for h in helpers if h not in C}
    shift = sum(v * lam.phi[h] for h, v in err.items()) % P or 1
    Dstar, rest = (D + shift) % P, (sum(v * lam.less[h][0] for h, v in err.items()) - lam.less[0][0] * shift) % P
    batch = lambda asked: "own" if "batch" in kept and not asked else "asked"
    e = sum(lag(i, panel) * lam.at[i][0] * (dot(c, w1.at[i]) + fixed(i) - Dstar) - lag(i, S3) * a.at[i][0] - sum(dot(c, [pad(h, i, batch(False), p) for p in range(256)]) + pad(h, i, "none") for h in helpers)
            for i in S3 if i in C or not ("signer" in kept and two))      # an honest signer refuses a kit and a nonce of two sets of preparers in step 3
    for h in helpers:
        cheat = h in C
        e += lag(h, panel) * lam.at[h][0] * (fixed(h) - Dstar) + sum(pad(h, l, "none") for l in S3)
        if cheat or not ("helper" in kept and two):      # an honest helper refuses a pair of two panels
            e += dot(c, deposit(h, panel if cheat else own, lam, w1 if cheat else w2, batch(other and not cheat)))
    return (e - rest + a.at[0][0]) % P == 0


six, RULES = (1, 2, 3, 4, 5, 6), {"helper", "signer", "weights", "batch"}
panels = (six, (1, 5), five, (1, 2, 3, 4, 6), False)
for what, args, gone in (("a pool and a batch of two panels, with no test at helper or signer and with weights over the panel of the batch", panels, {"helper", "signer", "weights"}), ("Open with the batch from the request", (five, (1, 2), five, five, True), {"batch"})):
    got = [sum(opens(*args, right, kept) for _ in range(12)) for right, kept in ((True, RULES), (True, RULES - gone), (False, RULES - gone))]
    check(f"{what}: the wraps open on a false D in {got[0]} of 12 runs under all rules, and else in {got[1]} on a right guess and in {got[2]} on a wrong one", got[0] == got[2] == 0 and got[1] > 7)
got = [sum(opens(*panels, True, {"batch", rule}) for _ in range(12)) for rule in ("helper", "signer", "weights")]
check(f"two panels, on a right guess, if only the test at the helper, the test at the signer or the weights from the record of the pool stand: {got[0]}, {got[1]} and {got[2]} of 12", got == [0, 0, 0])
good, off, pairs = 0, 0, list(combinations(range(1, 8), 2))
for C in pairs:      # second kind: the nonce from one set-up, kit, blind and key from another
    one, two = six, five + (7,)
    hide = lambda holders: next(U_ for U_ in combinations(holders, 2) if set(C) & set(holders) <= set(U_))
    w1, (rh, gm, bl), keeper = u_hat(one, hide(one)), (drawn(two, hide(two), 1) for _ in range(3)), next(i for i in S3 if i not in hide(two))
    ky = Wire(two, hide(two), {U_: [int(rnd.integers(0, P)) * (keeper not in U_)] for U_ in combinations(two, 2)}, [0])
    c = sample_in_ball(ps, rnd.bytes(48)); wire = lambda j: dot(c, w1.at[j]) + g480 * gm.at[j][0] + rh.at[j][0]
    total = lambda D: sum(lag(j, five) * (ky.at[j][0] + bl.at[j][0] * (wire(j) - D)) for j in five) % P
    good += total(wire(0)) == ky.at[0][0]; off += total(wire(0) + 1) == ky.at[0][0]
check(f"items of two set-ups in one attempt: the sum gives the key on a true D for {good} of {len(pairs)} corrupt pairs, and on D + 1 for {off} (control); no attack is played", good == len(pairs) and off == 0)
sys.exit(1 if bad else 0)
