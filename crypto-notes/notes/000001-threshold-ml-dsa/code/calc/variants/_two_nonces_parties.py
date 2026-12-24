"""The key, the ideal batch and the parties for a toy of two nonces."""
import copy
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
take = lambda module, names: [getattr(importlib.import_module(module), n) for n in names.split()]
CELL, P, Q, SETS, VAR, dither_width = take("_moulin", "CELL P Q SETS VAR dither_width")
Matrix, centre, decompose, encode_signature, expand_a, pack, power2round, rotations = take("_mldsa", "Matrix centre decompose encode_signature expand_a pack power2round rotations")
Offsets, noise, pick, rd = take("_pick", "Offsets noise pick rd")

SET = SETS["small"]
GS, DITHER = (np.repeat(x, (1280, 1536)) for x in (SET["g"], dither_width("small")))
PS, LN = (31, 37, 61), 8                  # the primes of M, lowest digit first, and the lanes of a label
M, G = 31 * 37 * 61, 61
EMAX = 226 * P // M
ROWS = ((31, 12000, 826), (31, 11000, 862), (49, 10000, 1023), (49, 9000, 1082), (60, 9000, 1162))      # widths and rates at the standard key
gen = lambda *a: np.random.default_rng(int.from_bytes(flow(16, "draw", a), "little"))
gauss = lambda g, width, size: np.rint(g.normal(0, width, size)).astype(np.int64)
times = lambda c, v: (rotations(c) @ np.asarray(v).reshape(-1, 256).T).T.ravel()
mulp = lambda a, b: (np.asarray(a).astype(object) * b % P).astype(np.int64)
crt = lambda v: sum(int(x) * (M // p) * pow(M // p, -1, p) for x, p in zip(v, PS)) % M


def admitted(d, c):
    lo, hi = d * P // G - EMAX, -(-(d + 1) * P // G) + EMAX
    dn = (lo - min((c + 1) * CELL, P) + 1) % P
    return SET["window"][0] <= dn and dn + hi - lo + min((c + 1) * CELL, P) - 1 - c * CELL < SET["window"][1]


ADMIT = np.array([[admitted(d, c) for c in range(120)] for d in range(G)], np.int64)


def lagrange(j, S, m, at=0):
    out = 1
    for l in S:
        out = out * ((l - at) * pow(l - j, -1, m) if l != j else 1) % m
    return out


def deal(g, x, f, who, m):
    co, out = [g.integers(0, m, np.shape(x)) for _ in range(f)], {}
    for j in who:
        y = 0
        for c in reversed(co):
            y = (y + c) * j % m
        out[j] = (y + x) % m
    return out


def split(g, x, who, m):
    parts = {j: g.integers(0, m, np.shape(x)) for j in who[1:]}
    return {who[0]: (x - sum(parts.values())) % m, **parts}


def ball(seed, weight):
    b, d, k = hashlib.shake_256(seed).digest(400), np.zeros(256, np.int64), 8
    for i in range(256 - weight, 256):
        while b[k] > i:
            k += 1
        d[i], d[b[k]], k = d[b[k]], 1 - 2 * (int.from_bytes(b[:8], "little") >> i + weight - 256 & 1), k + 1
    return d


class Key:
    def __init__(k, seed):
        g = np.random.default_rng(seed)
        while True:
            k.s = g.integers(-4, 5, 2816)
            k.turn = [rotations(p).T for p in k.s.reshape(11, 256)]
            auto = [r @ p for r, p in zip(k.turn, k.s.reshape(11, 256))]
            k.gamma = (sum(auto[:5]) + 16 * sum(auto[5:]))[:128]
            if k.gamma[0] <= SET["caps"][0] and (k.gamma[1:] ** 2).sum() <= SET["caps"][1]:
                break
        rho = g.bytes(32)
        a = expand_a(rho)
        k.A, k.offsets = Matrix(a), Offsets(a)
        k.t = k.image(k.s)
        k.t1 = power2round(k.t)[0]
        k.pk = rho + pack(k.t1, 10)

    def image(k, y): return (k.A.times(y[..., :1280].T).T + y[..., 1280:]) % Q
    def mu(k, m): return hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + m).digest(64)
    def hints(k, z, c, w1): return decompose((k.A.times(z) - times(c, k.t1 * 8192 % Q)) % Q)[0] != w1

    def encode(k, z, w1, ct, c, tested=True):
        z = centre(z, Q)
        h = k.hints(z, c, w1)
        return encode_signature(ct, z, h & (h.cumsum() <= 55)) if not tested or h.sum() <= 55 and np.abs(z).max() < 2**19 - 196 else None

    def verifies(k, m, sig):
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(k.pk).verify(sig, m[2 + m[1]:], m[2:2 + m[1]])
            return True
        except InvalidSignature:
            return False


KEY = Key(1)


class Engine:
    """The ideal part: the batch with its test of fit, the switch, true openings, the channel of P5 and the hand-off."""

    def __init__(e, net, holders, signers, f, n, void):
        g = e.g = np.random.default_rng(net.rng.integers(2**62))
        word = lambda b: int(g.integers(2**b))
        e.x, e.E = gauss(g, VAR**0.5, (n, 2816)), [noise(word) for _ in range(n)]
        r = [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(n)]
        y = np.rint(e.x / (2 * GS) + g.normal(0, 1, (n, 2816)) * DITHER * ((2 * f + 1) / (f + 1)) ** 0.5).astype(np.int64)
        e.hat, e.mask = g.integers(0, Q, (n, 2816)), g.integers(0, Q, (n, 1280))
        e.pub = (y - e.hat) % Q
        e.wpub, e.what = KEY.image(e.pub), KEY.image(e.hat)
        u = np.array([sum(t @ p for t, p in zip(KEY.turn, (GS * x).reshape(11, 256))) for x in e.x])
        V = np.concatenate([(np.array(e.E) + r - 14700 * int(KEY.gamma[0]))[:, None], -12 * u, np.tile(-600 * KEY.gamma[1:], (n, 1))], 1) % P
        e.o = (2 * V * M + P) // (2 * P) % M
        cells = np.array([np.arange(120) == x >> 37 for x in r], np.int64)
        pts = dict(hat=deal(g, e.hat, f, holders, Q), mask=deal(g, e.mask, f, holders, Q), cells=deal(g, cells, f, holders, P))
        helped = len(signers) == f + 1
        o, handed = [deal(g, e.o % p, f, holders, p) for p in PS], [split(g, e.o % p, signers, p) if helped else {} for p in PS]
        e.part = {j: {k: v[j] for k, v in pts.items()} | dict(o=[x[j] for x in o], handed=[x.get(j) for x in handed], wpub=e.wpub, void=void) for j in holders}
        e.signers, e.keys, e.products = signers, {}, {}

    def post(e, g, points, delta):
        e.keys[g] = points
        if delta is not None:
            e.products[g] = [split(e.g, e.o[:, None, :] % p * x[None, :, None] % p, e.signers, p) for x, p in zip(delta, PS)]

    def v(e, a, w): return int(e.o[a] @ w) % M
    def statistic(e, a, c): cs = times(c, KEY.s); return (-12 * int((GS * e.x[a].astype(object) * cs).sum() + (GS * GS * cs * cs).sum()) + e.E[a]) % P


def short(n, m, *a):
    """Values from a hash on a place and short secrets."""
    x = repr(a[:-1]).encode() + (a[-1] if isinstance(a[-1], bytes) else np.asarray(a[-1], np.int64).tobytes())
    return (np.frombuffer(hashlib.shake_256(x).digest(8 * n), np.uint64) >> np.uint64(2)).astype(np.int64) % m


def keyed(ident, i, d, label): return hashlib.shake_256(repr((ident, i, d)).encode() + label.tobytes()).digest(32)
def lanes(ident, i, d, key, j): return short(LN, PS[j], "row", ident, i, d, j, key)
def cover(ident, d, g, key): return short(2, P, "cover", ident, d, g, key)
def reject(ident, seed): return short(4, 2**62, "reject", ident, seed)
def shut(x, *a): return x ^ short(len(x), 2**62, "lock", *a)


def table(ident, zero, delta):
    """The rows of the two lower levels and the keys of the top digit (step P6)."""
    lam, rows = list(zero), []
    for i in (0, 1):
        keys = [keyed(ident, i, d, (lam[i] + d * delta[i]) % PS[i]) for d in range(PS[i])]
        for j in range(i + 1, 3):
            b = -lanes(ident, i, 0, keys[0], j)
            rows += [(b + d * delta[j] + lanes(ident, i, d, keys[d], j)) % PS[j] for d in range(1, PS[i])]
            lam[j] = (lam[j] - b) * pow(PS[i], -1, PS[j]) % PS[j]
    return np.concatenate(rows), [keyed(ident, 2, d, (lam[2] + d * delta[2]) % G) for d in range(G)]


def walk(ident, rows, v, label):
    rows, label, at = rows.reshape(-1, LN), list(label), 0
    for i in (0, 1):
        d = v % PS[i]
        key = keyed(ident, i, d, label[i])
        for j in range(i + 1, 3):
            x = (rows[at + d - 1] if d else 0) - lanes(ident, i, d, key, j)
            label[j], at = (label[j] - x) * pow(PS[i], -1, PS[j]) % PS[j], at + PS[i] - 1
        v //= PS[i]
    return v, keyed(ident, 2, v, label[2])


def offer(net, dg, a, U, w0, w1, mu):
    """The factor, the shift and the pick of one listing."""
    seed, shift = H("H_d", dg, a), net.builds("shift")
    at = H(seed, U, shift, w0, w1, mu)
    if at not in net.offers:
        d = ball(bytes([seed[0] % 16]) if net.few else seed, U)
        b = np.frombuffer(flow(2000, "shift", seed), np.uint8)
        plus = ((b[b < 252][:1280] % 9).astype(np.int64) - 4) * shift
        chosen = pick(mu, rd((w0 + times(d, w1) + KEY.A.times(plus)) % Q), KEY.offsets)
        net.offers[at] = dict(d=d, plus=plus, pick=None if net.thin and chosen[2][1] % 3 == 0 else chosen)
    return net.offers[at]


def digest(net, B, S, attempts, mu):
    f = net.builds
    return H("dg", B["bd"] if f("batch in dg") else 0, S if f("S in dg") else 0, attempts, mu if f("mu in dg") else 0)


def view(net, B, S, attempts, mu, w1=None):
    """The digests and the chain of a request. All parties and the coordinator form them alike."""
    f, n, dg = net.builds, B["n"], digest(net, B, S, attempts, mu)
    all_ = [dict(offer(net, dg, a, B["row"][0], B["w0"][a % n], (B["w1"] if w1 is None else w1)[a % n], mu), a=a) for a in attempts]
    chain = [x for x in all_ if x["pick"]]
    return dg, H("dg2", dg, [x["pick"][2] for x in chain] if f("challenges in dg2") else 0), chain


def weights(x): return np.r_[1, x["pick"][3], x["pick"][4][1:]]
def values(x, shape): return isinstance(x, np.ndarray) and x.shape == shape


class Holder(Party):
    def __init__(s, net, j, corrupt, store):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.batches, s.approvals, s.setting, s.builds = j, store, {}, [], None, net.builds

    def set_form(s, kind, row):
        try:
            s.need(row=row in ROWS)
            s.setting = kind, row
        except Refused as e:
            s.net.refused.append((s.j, "set_form", e.args[0]))

    def held(s, ok):
        if not ok:
            raise Refused("held")

    def batch(s, bid, *parts):
        s.held(bid in s.batches and all(k in s.batches[bid] for k in parts))
        return s.batches[bid]

    def pad(s, S, m, n, *label):
        out = np.zeros(n, np.int64)
        for l in set(S) - {s.j}:
            x = gen(s.store["pair"].get(l, b""), m, label).integers(0, m, n)
            out = (out + x if l > s.j else out - x) % m
        return out

    @step("bid", "name", "kind", "row", "holders", "n", "adders?")
    def task(s, bid, name, kind, row, holders, n, adders=None):
        s.held(s.setting and name == s.store["name"] and bid not in s.batches and s.j in holders)
        T, N, f = (s.store[k] for k in "TNf")
        s.need(form_of_the_task=(kind, row) == s.setting, sizes=f == T - 1 if kind == "helped" else 2 * f < T and (kind == "plain" or f <= 2 * T - N - 1))
        nonce = s.fresh()
        s.need(new_nonce=nonce not in s.store["nonces"])
        s.store["nonces"].add(nonce)
        signers = holders[:s.store["T"]] if kind == "helped" else holders
        s.batches[bid] = dict(task=(name, kind, row, holders, n), kind=kind, row=row, holders=holders, S=signers, n=n, Sp=holders[:f + 1] if kind == "plain" else signers, nonce=nonce,
                              adders=adders if adders and not s.builds("count of pieces") else len(holders), seed=s.fresh())
        return dict(nonce=s.batches[bid]["nonce"])

    @step("bid", "nonces")
    def commit(s, bid, nonces):
        """The batch with T1, up to the commit point."""
        B = s.batch(bid)
        s.held("th" not in B and nonces.get(s.j) == B["nonce"])
        rid = H("rid", B["task"], nonces)
        B["engine"] = s.net.engine(rid, B["holders"], B["S"], s.store["f"], B["n"])
        B.update(B["engine"].part[s.j], rid=rid, th=rid)
        if not s.builds("mask for each attempt"):
            B["mask"] = np.tile(B["mask"][0], (B["n"], 1))
        if not s.builds("mask of its own"):
            B["mask"] = B["hat"][:, :1280]
        B["terms"] = np.concatenate([-B["mask"], KEY.A.times(B["mask"].T).T], 1) % Q
        return dict(done=True)

    @step("bid")
    def second(s, bid):
        """Step T2."""
        B = s.batch(bid, "th")
        s.need(T2_once="sent" not in B)
        B["sent"] = B.get("sent", 0) + 1
        n, f, among = B["n"], s.store["f"], B["holders"][:s.store["f"] + 1] if B["kind"] == "any" else B["S"]
        piece = gauss(gen(B["seed"], "piece", B["sent"]), np.repeat(B["row"][1:], (1280, 1536)) / (B["adders"] - f) ** 0.5, (n, 2816))
        s.net.pieces.setdefault((bid, s.j), []).append(piece)
        pad = s.pad(B["holders"], Q, (n, 2816), B["rid"] if s.builds("pad reads the digest") else b"", "second" if s.builds("label of its own") else "w")
        if not s.builds("place for each attempt"):
            pad = np.tile(pad[0], (n, 1))
        if not s.builds("place for each part"):
            pad = np.concatenate([pad[:, :1280], pad[:, :1536]], 1)
        if s.corrupt:
            B["piece"] = piece
        return dict(x=(piece + (lagrange(s.j, among, Q) if s.j in among else 0) * B["terms"] + pad) % Q)

    @step("bid", "p", "o")
    def sums(s, bid, p, o):
        B = s.batch(bid, "sent")
        s.held(values(p, (B["n"], 1280)) and values(o, (B["n"], 1536)))
        s.need(sums_once="w1" not in B)
        s.held(min(p.min(), o.min()) >= 0 and max(p.max(), o.max()) < Q)
        B["w1"] = (KEY.A.times(p.T).T + o) % Q
        B["th"] = H(B["th"], p, B["w1"] if s.builds("w1 in the digest") else 0)
        if "bd" in B:
            B["bd"] = B["th"]
        return dict(done=True)

    @step("bid")
    def opening(s, bid):
        """The padded sum of the true opening in P4. Its pad reads the digest after the entry of the key, which is later than that of T2."""
        B = s.batch(bid, "th")
        B["w terms"] = KEY.image(B["hat"])
        late = H(B["rid"], "entry of the key") if s.builds("later digest in P4") else B["rid"]
        return dict(x=(lagrange(s.j, B["holders"], Q) * B["w terms"] + s.pad(B["holders"], Q, B["n"] * 1536, late, "w").reshape(-1, 1536)) % Q)

    @step("bid", "w")
    def opened(s, bid, w):
        B = s.batch(bid, "w terms")
        s.held("w0" not in B and np.array_equal(w, B["engine"].what))
        B["w0"], B["th"] = (w + B["wpub"]) % Q, H(B["th"], w, B["wpub"])
        return dict(done=True)

    @step("bid")
    def keys(s, bid):
        """Step P5, and the hand-off."""
        B = s.batch(bid, "w0")
        s.held(s.j in B["Sp"] and "D" not in B)
        g, f = gen(B["seed"], "keys"), s.store["f"]
        B["D"], B["D'"] = [g.integers(0, p, LN) for p in PS], g.integers(0, P, 2)
        pts = [deal(g, x, f, B["holders"], p) for x, p in zip(B["D"], PS)], deal(g, B["D'"], f, B["holders"], P)
        B["engine"].post(s.j, {l: ([x[l] for x in pts[0]], pts[1][l]) for l in B["holders"]}, B["D"] if B["kind"] == "helped" else None)
        return dict(done=True)

    def garble(s, B, a, ident, among, Sp, *label):
        """Table, reject digest and rows of one attempt."""
        out, top, own = [], None, None
        if s.j in Sp:
            g = gen(B["seed"], "table", ident if s.builds("draws for each listing") else 0)
            own = dict(K=[g.integers(0, p, LN) for p in PS], s0=g.integers(0, P, 2))
            own["s1"] = (own["s0"] + B["D'"]) % P
            rows, top = table((ident, s.j), own["K"], B["D"])
            out = [rows, reject((ident, s.j), own["s0"])]
            own["top"] = top
        bits = mulp(ADMIT @ B["cells"][a] % P, lagrange(s.j, among, P))
        for g in Sp:
            x = np.stack([mulp(bits, int(y)) for y in B["keys"][g][1]], 1) + (own["s0"] if g == s.j else 0) + s.pad(among, P, (G, 2), "rows", label, a, g)
            out.append((x + (np.stack([cover((ident, s.j), d, g, top[d]) for d in range(G)]) if top else 0)).ravel() % P)
        return own, np.concatenate(out)

    @step("bid")
    def tables(s, bid):
        """Steps P6 and P7. The batch is then ready."""
        B = s.batch(bid, "w0", "w1")
        e = B["engine"]
        s.held("bd" not in B and set(e.keys) == set(B["Sp"]))
        B["keys"], out = {g: e.keys[g][s.j] for g in B["Sp"]}, {}
        B["products"] = {g: [x.get(s.j) for x in e.products[g]] for g in e.products}
        B["live"] = [a for a in range(B["n"]) if a not in B["void"]]
        B.update(own={}, marks=set(), lists={}, plain=set(), bd=B["th"])
        for a in B["live"] if B["kind"] != "any" else ():
            B["own"][a], out[a] = s.garble(B, a, (B["rid"], a), B["holders"], B["Sp"], B["rid"])
        if B["kind"] == "helped" and s.keeps("erasure after the hand-off"):
            del B["o"], B["keys"]
        if B["kind"] == "helped" and s.j not in B["S"] and s.keeps("erasure at a helper"):      # this is the last message of a helper
            del s.batches[bid]
        return dict(x=out)

    def approved(s, m):
        s.need(approval=any(x == m and (name == s.store["name"] or not s.builds("approval names the sharing")) for name, x in s.approvals), first_byte=m[:1] != b"\xff")

    @step("bid", "attempts", "m", "S?", "mu?", "w1?")
    def request(s, bid, attempts, m, S=None, mu=None, w1=None):
        B = s.batch(bid, "bd")
        n, f, free = B["n"], s.store["f"], B["kind"] == "any"
        if free:
            s.held(S and s.j in S)
            s.need(size_of_S=len(S) >= s.store["T"], S_rises=rising(S), S_among_the_holders=set(S) <= set(B["holders"]))
            Sp = sorted(set(S))
            marks = s.j in Sp[:f + 1] or s.builds("all signers mark")
        else:
            S, Sp = S if S and not s.builds("S from the record") else B["S"], B["Sp"]
            s.need(signers_only=s.j in B["S"])
            s.held(s.j in S and (S == B["S"] or "o" in B))
            marks = s.j in Sp
        s.approved(m)
        mu = mu if mu and not s.builds("mu") else KEY.mu(m)
        s.held(len(attempts) > 0)
        s.need(each_once=len(set(attempts)) == len(attempts), of_the_batch=set(attempts) <= set(B["live"]), free=not (marks and B["marks"] & set(attempts)))
        s.held({a % n for a in attempts} <= set(B["live"]))
        dg, dg2, chain = view(s.net, B, S, attempts, mu, None if s.builds("commitments from the record") else w1)
        s.held(chain)
        among, out, lock, mine = sorted(set(S)), [], b"", {}
        for x in chain:
            a, w, parts, own = x["a"] % n, weights(x), [], None
            label = dg2 if s.builds("pad reads dg2") else B["bd"], x["a"] if s.builds("pad reads the attempt") else 0
            if free:
                own, made = s.garble(B, a, (B["rid"], a, dg), among, [g for g in Sp if g in B["keys"]], *label)
            elif s.j in Sp:
                own = B["own"][a]
            for i, p in enumerate(PS):
                if B["kind"] == "helped" and S == B["S"]:
                    y = [[B["handed"][i][a] @ w]] + [B["products"][g][i][a] @ w for g in Sp]
                else:
                    v, L = B["o"][i][a] @ w % p, lagrange(s.j, among, p)
                    y = [[L * v]] + [L * v * (B["keys"][g][0][i] if g in B["keys"] else np.zeros(LN, np.int64)) for g in Sp]
                y = np.concatenate([np.asarray(z) + (own["K"][i] if g == s.j else 0) for g, z in zip([0] + list(Sp), y)])
                parts.append((y + s.pad(among, p, len(y), "body", label)) % p)
            if own:
                z = B["hat"][a, :1280] + times(x["d"], B["mask"][a]) + times(x["pick"][3], s.store["s1"]) + short(1280, Q, "z", dg2, x["a"], own["s1"])
                body = np.concatenate(parts + [(z + s.net.spoil.get(s.j, 0)) % Q] + ([made] if free else []))
                out.append(shut(body, dg2, s.j, x["a"], lock) if lock else body)
                lock, mine[x["a"]] = H("chain", dg2, lock, own["s0"]), own
            else:
                out.append(np.concatenate(parts))
        if marks:
            B["marks"] |= set(attempts if s.builds("marks on all attempts") else attempts[:1])
            B["lists"][dg] = dict(attempts=attempts, own=mine)
        return dict(bodies=out)

    @step("bid", "dg", "a", "seed")
    def reclaim(s, bid, dg, a, seed):
        B = s.batch(bid, "bd")
        s.held(dg in B["lists"])
        R = B["lists"][dg]
        own = R["own"].get(a) or next((x["own"][a] for x in B["lists"].values() if a in x["own"]), None)
        same = lambda b: own and all(x == y for x, y in zip(seed, own[b]))
        s.need(in_the_chain=a in R["own"], whole_seed=values(seed, (2,)), seed=lambda: same("s1") or not s.builds("accept seed only") and same("s0"))
        B["marks"] -= set(R["attempts"][R["attempts"].index(a) + 1 if a in R["attempts"] and s.builds("later attempts only") else 0:])
        if s.builds("forget the list"):
            del B["lists"][dg]
        return dict(done=True)

    @step("bid", "a", "m")
    def other(s, bid, a, m):
        """The phase of six rounds, with marks of its own, up to the opening of v."""
        B = s.batch(bid, "bd")
        s.need(one_online_phase=False)
        s.approved(m)
        s.held(a in range(B["n"]) and a not in B["plain"])
        B["plain"].add(a)
        return dict(v=[B["o"][i][a] @ weights(dict(pick=pick(KEY.mu(m), rd(B["w0"][a]), KEY.offsets))) % p for i, p in enumerate(PS)])

    def retire(s):
        """The application hands on a valid key file of a higher order."""
        s.batches, s.approvals = {} if s.keeps("key file ends batches") else s.batches, [] if s.keeps("key file ends approvals") else s.approvals

    def save(s): s.copy = copy.deepcopy(s.batches, {id(B["engine"]): B["engine"] for B in s.batches.values()})

    def restart(s):
        s.batches, s.approvals = ({}, []) if s.keeps("memory only") else (s.copy, s.approvals)
