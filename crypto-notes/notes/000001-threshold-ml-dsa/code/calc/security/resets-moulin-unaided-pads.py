"""Unaided Moulin under copies: what the pads share, online, prep and load are for (proofs/resets-moulin-unaided.md, section 9).

Run: python3 resets-moulin-unaided-pads.py   (about two minutes on four cores)

The committee is 3 of 4. Party 3 and the coordinator are corrupt, and each batch has the signers 1, 2 and 3. The adversary sees all messages, forms all replies, gives approvals, and
copies and restarts honest processes (section 1 there). The judge grants a win for a signature that the package cryptography accepts on a message that is not signed, if each session
of the key keeps a good signer. It reads the traces of all processes for this, and does not read which pads are dropped.
Real: an ML-DSA-65 key; in key generation dealt points, Encrypt, the lists for C11 and the store; coins, digests, echoes and pads; of the engine Ka, Kb, the three ciphertexts that hold
the mask m, JointKey and E1, at its degree and moduli; loading, Lift, Pick, the four online rounds with their rows over F_{P^3}, the cover and Assemble.
Ideal: pair keys; the values that key generation opens; products, program and final check of a batch, and the check on the key rows, which pass on true sums only; Gaussian draws.
The rows of a batch come from this ideal part, and only m comes from the upload. A row holds shares of its values in place of masks and ties, only the part of K that holds s1 is dealt
and loaded, and a request holds one attempt. Hash, PRF and draws are SHAKE256 and generators of numpy. Left out: the other fields of the upload, tosses, C9, the openings of the program,
the conversion in key generation with its pad, the pads check and reveal, the tests on other records of a disk, Swap, and versions with other keys to party 3.
So a play that fails here shows that this play fails, and no more.
"""
import copy
import functools
import hashlib
import importlib
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _mldsa65 import GAMMA1, Key, Q, apply, centre, challenge, conjugate, divide, finish, high, intt, lagrange, message_hash, zmul
from _mldsa65 import mul as mulq

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
layer, picks = importlib.import_module("_moulin"), importlib.import_module("_pick")
P, SET, CELL = layer.P, layer.SETS["small"], layer.CELL
n, p0, REST, UPS = 16384, 2**50 - 591, (2**34 - 143) * (2**34 - 207) * (2**46 - 1103), 29 << 54
Q1, Q2 = p0 * REST, p0 * (2**34 - 143) * (2**34 - 207)
N, T, BAD, S, ATTEMPTS, ROWS = 4, 3, 3, (1, 2, 3), 4, 429
ONE, TWO, NEVER = b"approved by one signer", b"approved by the other signer", b"never approved"


def raw(x):
    if isinstance(x, dict):
        return raw(sorted(x.items()))
    if isinstance(x, (list, tuple)):
        return b"(" + b"".join(len(y).to_bytes(4, "little") + y for y in map(raw, x)) + b")"
    return x.astype(np.int64).tobytes() if isinstance(x, np.ndarray) else x if isinstance(x, bytes) else repr(x).encode()


flow = lambda size, *a: hashlib.shake_256(raw(a)).digest(size)
H = lambda *a: flow(32, "hash", a)
gen = lambda *a: np.random.default_rng(int.from_bytes(flow(16, a), "little"))
enc = lambda x, k=15: b"".join(int(a).to_bytes(k, "little") for a in x)
dec = lambda b, k=15: np.array([int.from_bytes(b[i:i + k], "little") for i in range(0, len(b), k)], object)
words = lambda m, count, *a: dec(flow(30 * count, a), 30) % m if m > P else (np.frombuffer(flow(8 * count, a), np.uint64) % np.uint64(m)).astype(np.int64)
gauss = lambda g, width, count: np.rint(g.normal(0, width, count)).astype(np.int64) + (g.integers(-64, 64, count) if width > 2**40 else 0)
vec = lambda x, shape, m=P: isinstance(x, np.ndarray) and x.shape == shape and bool(((0 <= x) & (x < m)).all())


# Fields and rings.
def mul(a, b):
    a, b = np.atleast_1d(a) % P, np.atleast_1d(b) % P
    return (a * b - (a.astype(float) * b / P).astype(np.int64) * P) % P


def fmul(x, y):
    """Products in F_P[Y]/(Y^3 - 7), on the last axis."""
    m = lambda i, j: mul(x[..., i], y[..., j])
    return np.stack([m(0, 0) + 7 * (m(1, 2) + m(2, 1)), m(0, 1) + m(1, 0) + 7 * m(2, 2), m(0, 2) + m(1, 1) + m(2, 0)], -1) % P


RT, TWIST, Y = pow(7, (P - 1) // (2 * n), P), np.exp(1j * np.pi * np.arange(n) / n), np.eye(3, dtype=np.int64)
ROOTS = np.array([pow(RT, k, P) for k in range(2 * n)], np.int64)
EXT = np.array([[(j - b) * (j - c) * pow((a - b) * (a - c), -1, P) % P for a, b, c in ((1, 2, 3), (2, 1, 3), (3, 1, 2))] for j in range(1, ROWS + 1)], np.int64)
POWERS = np.array([[pow(j, k, P) for j in range(1, ROWS + 1)] for k in range(427)], np.int64)
ext = lambda x: mul(EXT, x).sum(1) % P
cover = lambda d: (mul(POWERS[..., None], d).sum(1) % P).T.ravel()[:1280]
negacyclic = lambda a, s: np.rint((np.fft.ifft(np.fft.fft(a * TWIST) * np.fft.fft(s * TWIST)) / TWIST).real).astype(np.int64)


def times(x, s, m):
    """A wide element, as bytes, times a small one, modulo m."""
    b = np.frombuffer(x, np.uint8).reshape(n, -1, 3).astype(np.int64)
    return sum(r.astype(object) << 24 * k for k, r in enumerate(negacyclic((b[..., 0] | b[..., 1] << 8 | b[..., 2] << 16).T, s))) % m


def masks(phases):
    """Values 3b, 3b + 1 and 3b + 2 of the mask m lie in slot 3b of the three mask ciphertexts of the first stack."""
    out = []
    for x in phases:
        x = mul(x, ROOTS[:n]).reshape(1, n)
        while x.shape[1] > 1:
            half = x.shape[1] // 2
            odd = mul(x[:, half:], ROOTS[::n // x.shape[0]][:x.shape[0], None])
            x = np.vstack([x[:, :half] + odd, x[:, :half] - odd]) % P
        out.append(x.ravel()[:1281:3])
    return np.array(out).T.ravel()[:1280]


CT, KA = [enc(words(Q1, n, "crs", "ct", j), 21) for j in (3, 4, 5)], enc(words(Q2, n, "crs", "ka"))


@functools.lru_cache(8)
def uploaded(early):
    g = gen(early, "engine", 1)
    sk, uk, e0, e1 = (gauss(g, 4.2, n) for _ in range(4))
    ct, ph = [], []
    for a in CT:
        nz = gauss(g, 7.66 * P, n)
        sa = (times(a, sk, Q1) + nz) % Q1
        res = (sa + p0 // 2) % p0 - p0 // 2
        ct.append(enc((sa - res) // p0 % REST))
        ph.append((nz - res).astype(np.int64))
    return dict(ct=ct, ka=enc((times(KA, sk, Q2) + e0) % Q2), kb=enc((UPS * sk.astype(object) - times(KA, uk, Q2) + e1) % Q2)), (sk, uk, e0, e1), masks(ph)


@functools.lru_cache(8)
def joint(early, ka, kb):
    (sk, uk, e0, e1), g = uploaded(early)[1], gen(early, "engine", 2)
    kd, kd2 = (gauss(g, float(layer.chain_variance(13, 3 * layer.CHAIN[12])) ** .5, n) for _ in range(2))
    lk, fk = kd - negacyclic(sk, sk), kd2 - negacyclic(e1, sk) - negacyclic(e0, uk)
    return (times(kb, sk, Q2) + times(ka, uk, Q2) + UPS * lk.astype(object) + fk) % Q2


class Public:
    """The public key, Pick and Assemble."""

    def __init__(K, key):
        K.pk, K.A, K.t1, K.table, K.seen = key.pk, key.A, key.t1, picks.Offsets(intt(key.A)), {}

    def pick(K, msg, W):
        at = msg, W.tobytes()
        if at not in K.seen:
            x = picks.pick(message_hash(K.pk, msg), np.stack([W % 2**14, (W >> 21) % 2**14], 1).ravel(), K.table)
            K.seen[at] = x and dict(k=x[0], w1=x[1].reshape(6, 256), ct=x[2], c=x[3], form=-12 * np.r_[x[3], 49, 2 * x[4][1:]] % P)
        return K.seen[at]

    def assemble(K, x, z): return finish(K.A, K.t1, x["w1"], x["ct"], x["c"], centre(z + picks.Offsets.vector(x["k"])).reshape(5, 256))

    def sign(K, s1, msg):
        """A signature from s1 and the public key alone, or None."""
        s1, g = centre(s1).reshape(5, 256), gen("forge")
        for _ in range(300 if np.abs(s1).max() < 5000 else 0):
            y = g.integers(-GAMMA1 + 1, GAMMA1 + 1, (5, 256)) // 2
            w1 = high(apply(K.A, y))
            ct, c = challenge(message_hash(K.pk, msg), w1)
            if sig := finish(K.A, K.t1, w1, ct, c, y + zmul(c, s1)):
                return sig


class World:
    """The hosts with their secrets and disks, the ideal parts and the judge."""

    def __init__(w, seed, drop):
        w.secret, w.drop, g = H("world", seed), set(drop), gen("key", seed)
        while True:                                                                 # a key that passes the key test
            key = Key(g)
            w.s = np.r_[key.s1, key.s2]
            w.gamma = sum((1 if i < 5 else 16) * zmul(x, conjugate(x)) for i, x in enumerate(w.s))[:128]
            if w.gamma[0] <= SET["caps"][0] and (w.gamma[1:] ** 2).sum() <= SET["caps"][1]:
                break
        w.s1, w.K, w.disk, w.traces, w.sets, w.asked, w.approved, w.held, w.rows = key.s1.ravel(), Public(key), {i: [] for i in range(1, N + 1)}, {}, {}, {}, [], {}, {}

    def host(w, i): return H(w.secret, "hk", i)
    def pair(w, sid, i, j): return H(w.secret, "pair", sid, min(i, j), max(i, j))
    def put(w, sid, name, i, x): w.held.setdefault((sid, name), {})[i] = x
    def total(w, sid, name): return sum(w.held[sid, name].values())

    def opened(w, sid):
        """What key generation opens: K - R, dq, the seed of the weights, and the values at 0 for C11."""
        wide, sd = w.total(sid, "wide"), H(w.secret, "sd", sid)
        return dict(KR=(w.s1 - w.total(sid, "R")) % P, dq=(w.s1 - wide[:1280]) % Q, sd=sd), (weights(sid, sd) @ (wide[:1280] % Q) + wide[1280:]) % Q

    def engine(w, sid, i):
        """Shares of the rows of each attempt, drawn once for a session."""
        if sid not in w.rows:
            g, scale, w.rows[sid] = gen(w.secret, "rows", sid), np.repeat(SET["g"], (5, 6))[:, None], {j: [] for j in S}
            rand = lambda *shape: g.integers(0, P, shape)
            for _ in range(ATTEMPTS):
                x, r = gauss(g, layer.VAR ** .5, 2816), int(g.integers(P))
                u = sum(zmul(conjugate(a), b) for a, b in zip(w.s, scale * x.reshape(11, 256)))
                v = dict(x=x % P, test=np.r_[u, SET["g"][0] ** 2 * w.gamma, picks.noise(lambda b: int(g.integers(2**b))) + r] % P, mw=rand(768),
                         cells=(np.arange(120) == r // CELL).astype(np.int64), phi=rand(3), D=rand(3), Dc=rand(3), Dw=rand(256, 3), Dr=rand(ROWS, 3))
                v |= dict(Mtest=mul(v["test"][:, None], v["D"]), Mw=mul(v["mw"][:, None], np.repeat(v["Dw"], 3, 0)), Mcells=mul(v["cells"][:, None], v["Dc"]), Mr=mul(ext(v["phi"])[:, None], v["Dr"]))
                parts = {k: [rand(*y.shape) for _ in S[1:]] for k, y in v.items()}
                for t, j in enumerate(S):
                    w.rows[sid][j].append({k: parts[k][t - 1] if t else (y - sum(parts[k])) % P for k, y in v.items()})
        return w.rows[sid][i]

    def good(w, sid, i):
        traces = w.traces.get((sid, i), [()])
        longest = max(traces, key=len)
        return all(longest[:len(x)] == x for x in traces)

    def budget(w): return all(any(w.good(sid, i) for i in set(of) - {BAD}) for sid, of in w.sets.items())
    def signed(w, msg): return any(m == msg and who >= set(S) - {BAD} for (m, _), who in w.asked.items())

    def valid(w, msg, sig):
        try:
            MLDSA65PublicKey.from_public_bytes(w.K.pk).verify(sig, msg, b"")
            return True
        except InvalidSignature:
            return False

    def judge(w, msg, sig): return dict(valid=bool(sig) and w.valid(msg, sig), signed=w.signed(msg), budget=w.budget())


weights = lambda sid, sd: np.frombuffer(flow(21 * 1280, "weights", sid, sd), np.uint8).reshape(21, 1280).astype(np.int64) - 128
stream = lambda key, i, j, m, count, label, *of: words(m, count, key, label, min(i, j), max(i, j), of)
wins = lambda verdict: verdict["valid"] and not verdict["signed"] and verdict["budget"]


class Refused(Exception):
    pass


def step(at):
    """A step runs in its turn, enters the trace, and gives None if a check fails. A failed check ends the session, and online the request."""
    def mark(f):
        def run(s, **msg):
            before = s.trace
            try:
                s.need(s.at == at)
                s.trace, s.at = s.trace + (H(f.__name__, msg),), at + 1
                return f(s, **copy.deepcopy(msg))
            except Refused as e:
                if e.args:                                                          # C12 changes no state
                    s.trace, s.at = before, at
                else:
                    s.at = 7 if s.at and s.at > 7 else None
            finally:
                if s.sid:
                    s.w.traces.setdefault((s.sid, s.i), []).append(s.trace)
        return run
    return mark


class Process:
    """Steps replace values and never change them in place, so a shallow copy is a copy of the memory."""

    def __init__(s, w, i, string, version=None):
        s.w, s.i, s.string, s.share, s.at, s.sid, s.consents = w, i, string, None if version is None else w.disk[i][version], 0, None, ()
        s.trace = (H(string, s.share),)

    def copy(s): return copy.copy(s)

    def need(s, ok):
        if not ok:
            raise Refused()

    def view(s, *common): s.dg = H("view", s.dg, common)
    def tags(s, name): return {j: H(k, "echo", name, s.i, j, s.dg) for j, k in s.keys.items()}
    def echo(s, name, tags): s.need(all(tags.get(j) == H(k, "echo", name, j, s.i, s.dg) for j, k in s.keys.items()))      # C4

    def pad(s, m, count, label, *of):
        if (label if label != "online" else "online %d" % of[0]) in s.w.drop:
            return 0
        return sum(stream(k, s.i, j, m, count, label, *of) * (1 if j > s.i else -1) for j, k in s.keys.items()) % m

    @step(0)
    def nonce(s, task):
        s.need(s.share is None or task[1:] == (S, s.share["name"]) and s.i in S)      # C1
        s.task, s.mine = task, H(s.w.host(s.i), "nonce", s.string, task)
        return s.mine

    def start(s, nonces, among):
        s.need(nonces.get(s.i) == s.mine)                                           # C2
        s.sid = s.dg = H("sid", s.task, nonces)
        s.early, s.dither = (H(s.w.host(s.i), "coins", s.string, s.sid, x) for x in ("early", "dither"))
        s.w.sets[s.sid] = among


class Keygen(Process):
    @step(1)
    def deal(s, nonces):
        s.start(nonces, range(1, N + 1))
        s.keys, g = {j: s.w.pair(s.sid, s.i, j) for j in range(1, N + 1) if j != s.i}, gen(s.early, "deal")
        R, wide = g.integers(0, P, 1280), gauss(g, float(layer.chain_variance(13)) ** .5, 1301)
        s.w.put(s.sid, "R", s.i, R), s.w.put(s.sid, "wide", s.i, wide)
        polys = [[x % m] + [g.integers(0, m, len(x)) for _ in range(T - 1)] for x, m in ((R, P), (wide, Q))]
        at = lambda j: [sum(a * j**k for k, a in enumerate(f)) % m for f, m in zip(polys, (P, Q))]
        s.own = at(s.i)
        return {j: [(x + words(m, len(x), k, "encrypt", s.sid, s.i, j, m)) % m for x, m in zip(at(j), (P, Q))] for j, k in s.keys.items()}

    @step(2)
    def take(s, handed):
        s.need(set(handed) == set(s.keys) and all(vec(x[0], (1280,)) and vec(x[1], (1301,), Q) for x in handed.values()))
        s.f, s.fq = ((s.own[t] + sum(x[t] - words(m, len(x[t]), s.keys[j], "encrypt", s.sid, j, s.i, m) for j, x in handed.items())) % m for t, m in enumerate((P, Q)))
        return s.tags("final")

    @step(3)
    def convert(s, KR, dq, sd, tags):
        s.echo("final", tags)
        s.view(KR, dq, sd)
        s.got = dict(KR=KR, dq=dq, sd=sd)
        return s.tags("seed-open")

    @step(4)
    def seeded(s, tags):
        s.echo("seed-open", tags)
        s.need(raw(s.got) == raw(s.w.opened(s.sid)[0]))                             # the ideal checks on opened values
        s.sh, s.sq, s.listed = (s.f + s.got["KR"]) % P, (s.fq[:1280] + s.got["dq"]) % Q, (weights(s.sid, s.got["sd"]) @ s.fq[:1280] + s.fq[1280:]) % Q
        return s.listed

    @step(5)
    def lists(s, zero, listed):
        s.need((listed[s.i] == s.listed).all())                                     # C2
        s.view(zero, listed)
        s.points = np.array([zero] + [listed[j] for j in range(1, N + 1)])
        return s.tags("check")

    @step(6)
    def store(s, tags):
        s.echo("check", tags)
        s.need((s.points[0] == s.w.opened(s.sid)[1]).all())
        s.need(not (np.diff(s.points, T, 0) % Q).any())                             # C11
        s.w.disk[s.i].append(dict(name=s.dg, sh=s.sh, sq=s.sq, keys={j: H(k, "stored", s.sid) for j, k in s.keys.items()}))
        return s.dg, len(s.w.disk[s.i]) - 1


class Batch(Process):
    @step(1)
    def upload(s, nonces):
        s.start(nonces, S)
        s.keys = {j: k for j, k in s.share["keys"].items() if j in S}
        out, _, s.M = uploaded(s.early)
        s.w.put(s.sid, "upload", s.i, out), s.w.put(s.sid, "M", s.i, s.M)
        return out

    @step(2)
    def key(s, ct, ka, kb):
        s.view(ct, ka, kb)
        s.true = dict(ct=ct, ka=ka, kb=kb) == summed(s.w.held[s.sid, "upload"])
        x = (joint(s.early, ka, kb) + s.pad(Q2, n, "prep", 2, s.dg)) % Q2
        s.w.put(s.sid, ("ko", s.dg), s.i, x := enc(x + 2**40 >> 41))
        return x, s.tags("toss-1")

    @step(3)
    def multiply(s, ko, tags):
        s.echo("toss-1", tags)
        s.true &= ko == enc(sum(map(dec, s.w.held[s.sid, ("ko", s.dg)].values())))
        s.view(ko)
        x = ((dec(ko) << 41) + Q2 // 2) % Q2 - Q2 // 2
        ms = (2 * x + UPS) // (2 * UPS)
        s.need(max(np.abs(ms).max(), np.abs(x - UPS * ms).max()) <= len(S) * 27 << 38)      # E1
        return s.tags("final")

    @step(4)
    def load(s, tags):
        s.echo("final", tags)
        s.need(s.true)                                                              # the ideal final check
        (LP, Lq), s.A, out = ({j: x for j, x in zip(S, lagrange(S, 0, m))} for m in (P, Q)), [], []
        lw = H("lagrange", LP, Lq)
        padded = np.array([A["x"] for A in s.w.engine(s.sid, s.i)]).ravel() + s.pad(P, 2816 * ATTEMPTS, "nonce-pad", s.dg, lw)
        for a, (A, x) in enumerate(zip(s.w.engine(s.sid, s.i), padded.reshape(ATTEMPTS, 2816))):
            g = gen(s.dither, a, s.dg)
            e = np.concatenate([gauss(g, float(layer.chain_variance(*d)) ** .5, k) for d, k in zip(SET["dither"], (1280, 1536))])
            y = (e + centre(-mul(Q, mul(np.repeat(SET["lift"], (1280, 1536)), x)) - e, P)) % Q
            v = picks.rd((apply(s.w.K.A, y[:1280].reshape(5, 256)).ravel() + y[1280:]) % Q)
            s.A.append(A | dict(y=y[:1280]))
            out.append(v[0::2] + (v[1::2] << 21) - A["mw"])
        s.s1 = (Lq[s.i] * s.share["sq"] + s.pad(Q, 1280, "share", None if "digest under share" in s.w.drop else s.dg, lw)) % Q
        x = np.concatenate([mul(LP[s.i], s.share["sh"]) - s.M] + out)
        return (x + s.pad(P, len(x), "load", s.dg, lw)) % P

    @step(5)
    def loaded(s, D):
        s.need(vec(D, (1280 + 768 * ATTEMPTS,)))
        s.view(D)
        s.d, s.dw = D[:1280], D[1280:].reshape(ATTEMPTS, 768)
        return s.tags("check")

    @step(6)
    def ready(s, tags):
        s.echo("check", tags)
        s.need(not ((s.d + s.w.total(s.sid, "M") - s.w.s1) % P).any())              # the ideal check on the key rows
        s.batch, s.spent = s.dg, ()
        return True

    def approve(s, msg):
        s.consents += (msg,)
        s.w.approved.append((s.i, msg))

    def send(s, k, x): return (x + s.pad(P, len(x), "online", k, s.dg)) % P

    @step(7)
    def one(s, a, msg):
        if msg not in s.consents or a in s.spent or a not in range(ATTEMPTS):
            raise Refused("C12")
        at = s.consents.index(msg)
        s.consents, s.spent, s.msg, s.R = s.consents[:at] + s.consents[at + 1:], s.spent + (a,), msg, s.A[a] | dict(dw=s.dw[a])
        s.dg = H("sign", s.batch, a, msg)
        s.w.asked.setdefault((msg, s.dg), set()).add(s.i)
        return s.send(1, s.R["mw"] + s.R["dw"] * (s.i == S[0]))

    @step(8)
    def two(s, W):
        s.need(vec(W, (768,)))
        s.view(W)
        s.W, s.x = W, s.w.K.pick(s.msg, W)
        s.need(s.x)
        s.dg = H("pick", s.dg, s.x["k"], s.x["ct"])
        return s.send(2, mul(s.x["form"], s.R["test"][:-1]).sum(keepdims=True) + s.R["test"][-1])

    @step(9)
    def three(s, v):
        s.need(vec(v, (1,)))
        s.view(v)
        R, admitted = s.R, [picks.admits(int(v[0]), j, SET["window"]) for j in range(120)]
        digits = (fmul(Y, R["Mw"].reshape(-1, 3, 3)).sum(1) - fmul((s.W - R["dw"]).reshape(-1, 3), R["Dw"])).sum(0)
        test = mul(s.x["form"][:, None], R["Mtest"][:-1]).sum(0) + R["Mtest"][-1] - mul(v, R["D"])
        return s.send(3, digits + test + R["Mcells"][admitted].sum(0) - R["Dc"] - R["phi"])

    @step(10)
    def four(s, d):
        s.need(vec(d, (3,)))
        s.view(d)
        z, s.at = (s.R["y"] + mulq(s.x["c"], s.s1.reshape(5, 256)).ravel()) % Q, 7
        return s.send(4, z + cover((s.R["Mr"] + mul(ext(d)[:, None], s.R["Dr"])) % P))


def summed(up): return dict(ct=[enc(sum(dec(u["ct"][j]) for u in up.values()) % REST) for j in range(3)], **{f: enc(sum(dec(u[f]) for u in up.values()) % Q2) for f in ("ka", "kb")})


# The adversary. It calls steps, copies and restarts honest processes, and reads the memory of party 3 only.
class Lead:
    def __init__(L, w):
        L.w, L.K, L.strings = w, w.K, 0
        ps = {i: Keygen(w, i, L.string()) for i in range(1, N + 1)}
        nonces = {i: p.nonce(task=("key",)) for i, p in ps.items()}
        dealt = {i: p.deal(nonces=nonces) for i, p in ps.items()}
        L.early = {i: ps[i].copy() for i in (1, 2)}                                 # copies of two receivers, before the reply that hands dealt points
        L.sid, (L.open, zero) = ps[BAD].sid, w.opened(ps[BAD].sid)
        L.log = []
        tags = L.ask(ps, L.log, "take", {i: dict(handed={j: dealt[j][i] for j in ps if j != i}) for i in ps})
        tags = L.ask(ps, L.log, "convert", L.hand(tags), **L.open)
        listed = L.ask(ps, L.log, "seeded", L.hand(tags))
        tags = L.ask(ps, L.log, "lists", zero=zero, listed=listed)
        L.name = L.ask(ps, L.log, "store", L.hand(tags))[BAD][0]

    def string(L):
        L.strings += 1
        return L.strings

    def ask(L, ps, log, name, private={}, **common):
        out = {i: getattr(p, name)(**common, **private.get(i, {})) for i, p in ps.items()}
        log.append((name, common, private))
        return out

    def hand(L, tags): return {i: dict(tags={j: t[i] for j, t in tags.items() if j != i}) for i in tags}

    def replay(L, p, log):
        for name, common, private in log:
            out = getattr(p, name)(**common, **private.get(p.i, {}))
        return out

    def version(L, h, eps):
        """A copy of receiver h takes points that are shifted by eps, with masks that keep its list for C11, and stores another version."""
        name, common, private = L.log[0]
        handed = dict(private[h]["handed"])
        handed[4] = [handed[4][0], (handed[4][1] + np.r_[eps, -weights(L.sid, L.open["sd"]) @ eps]) % Q]
        return L.replay(L.early[h].copy(), [(name, common, {h: dict(handed=handed)})] + L.log[1:])[1]

    def batch(L):
        """A true run up to a ready batch, with its replies, the messages of three rounds, and copies taken after round 1."""
        strings = {i: L.string() for i in S}
        ps, log = {i: Batch(L.w, i, strings[i], 0) for i in S}, []
        nonces = L.ask(ps, log, "nonce", task=("batch", S, L.name))
        up = L.ask(ps, log, "upload", nonces=nonces)
        early, sums = {i: p.copy() for i, p in ps.items()}, summed(up)
        ko = L.ask(ps, log, "key", **sums)
        at = [ps[BAD].dg]
        tags = L.ask(ps, log, "multiply", L.hand({i: x[1] for i, x in ko.items()}), ko=enc(sum(dec(x[0]) for x in ko.values())))
        load = L.ask(ps, log, "load", L.hand(tags))
        at.append(ps[BAD].dg)
        tags = L.ask(ps, log, "loaded", D=sum(load.values()) % P)
        assert all(L.ask(ps, log, "ready", L.hand(tags)).values())
        return dict(ps=ps, log=log, strings=strings, early=early, sums=sums, up=up, ko=ko, load=load, at=at)

    def strip(L, B, h, x, m, label, *of):
        """Takes off the stream that h shares with party 3."""
        c = B["ps"][BAD]
        return x % m if np.isscalar(c.pad(m, 1, label, *of)) else (x - stream(c.keys[h], h, BAD, m, len(x), label, *of)) % m

    def sign(L, B, a, msg):
        """An honest coordinator."""
        ps, log = B["ps"], []
        total = lambda name, **x: sum(L.ask(ps, log, name, **x).values()) % P
        for p in ps.values():
            p.approve(msg)
        W = total("one", a=a, msg=msg)
        z = total("four", d=total("three", v=total("two", W=W)))
        return L.K.assemble(L.K.pick(msg, W), z % Q)


weight = lambda m: dict(zip(S, lagrange(S, 0, m)))
LW = H("lagrange", weight(P), weight(Q))
right = lambda x, y, m: int(((x - y) % m == 0).sum())


def honest(w):
    L = Lead(w)
    B = L.batch()
    sigs = [x for a in range(ATTEMPTS) if (x := L.sign(B, a, ONE))]
    return w.judge(ONE, sigs and sigs[0]), None, "%d of %d attempts sign" % (len(sigs), ATTEMPTS)


def bisect(L, B, h):
    """z of party h under two challenges, from 46 restarts on chosen versions. No other signer sends in these rounds."""
    g, out = gen("false W", h), []
    first = B["ps"][h].copy()
    first.approve(TWO)
    first.one(a=0, msg=TWO)
    while len(out) < 2:
        W = g.integers(0, P, 768)
        if not (x := L.K.pick(TWO, W)):
            continue
        last = lambda p: [p.two(W=W), p.three(v=np.zeros(1, np.int64)), p.four(d=np.zeros(3, np.int64))][2]
        base, low, top = last(first.copy()), np.zeros(1280, np.int64), np.full(1280, Q)
        for _ in range(23):
            mid = (low + top) // 2
            eps = divide((Q - mid).reshape(5, 256), x["c"] * weight(Q)[h]).ravel() % Q
            p = Batch(L.w, h, B["strings"][h], L.version(h, eps))
            L.replay(p, B["log"])
            p.approve(TWO)
            p.one(a=0, msg=TWO)
            passed = centre(last(p) - base, P) <= 0                                 # z + (q - mid) passes q just if z >= mid
            low, top = np.where(passed, mid, low), np.where(passed, top, mid)
        out.append((low, x["c"]))
    (z, c), (z2, c2) = out
    s1 = divide((z - z2).reshape(5, 256), c - c2)
    return s1.ravel() % Q, (z - mulq(c, s1).ravel()) % Q


def versions(w, batches=2):
    """Parties 1 and 2 are bisected, in two batches or in one."""
    L = Lead(w)
    Bs, s1, found = [L.batch() for _ in range(batches)], weight(Q)[BAD] * w.disk[BAD][0]["sq"], []
    for h, B in ((1, Bs[0]), (2, Bs[-1])):
        piece, y = bisect(L, B, h)
        bare = L.strip(B, h, piece, Q, "share", None if "digest under share" in w.drop else B["at"][1], LW)
        s1 = s1 + bare
        found.append((right(piece, B["ps"][h].s1, Q), right(y, B["ps"][h].A[0]["y"], Q), right(bare, weight(Q)[h] * w.disk[h][0]["sq"], Q)))      # the judge's count
    cost = [(w.approved.count((h, TWO)), len(w.disk[h]) - 1) for h in (1, 2)]
    return w.judge(NEVER, L.K.sign(s1 % Q, NEVER)), set(found), "of 1280 in s1^(i), y^(i) and L_i sq_i, for two parties: %s; approvals and further versions: %s" % (found, cost)


def no_message(w):
    """A copy after round 1 takes a false sum Kb, which moves its key step by 2^60 sk. Then sk opens the upload, and the masks open the loading."""
    L = Lead(w)
    s1, found = mul(weight(P)[BAD], w.disk[BAD][0]["sh"]), []
    for h in (1, 2):
        B = L.batch()
        kb = dec(B["sums"]["kb"])
        kb[0] = (kb[0] + 2**60) % Q2
        lie = B["sums"] | dict(kb=enc(kb))
        side, mine = B["early"][h].copy(), B["early"][BAD].copy()
        (ko, _), (_, tags) = side.key(**lie), mine.key(**lie)
        ended = side.multiply(ko=ko, tags={BAD: tags[h], 3 - h: B["ko"][3 - h][1][h]}) is None
        moved = L.strip(B, h, dec(ko) << 41, Q2, "prep", 2, mine.dg) - L.strip(B, h, dec(B["ko"][h][0]) << 41, Q2, "prep", 2, B["at"][0])
        sk = np.clip((moved + Q2 // 2) % Q2 - Q2 // 2 + 2**59 >> 60, -64, 64).astype(np.int64)
        M = masks([(((p0 * dec(x) - times(a, sk, Q1) + Q1 // 2) % Q1 - Q1 // 2) % P).astype(np.int64) for a, x in zip(CT, B["up"][h]["ct"])])
        bare = (L.strip(B, h, B["load"][h], P, "load", B["at"][1], LW)[:1280] + M) % P
        s1 = s1 + bare
        found.append((ended, right(M, B["ps"][h].M, P), right(bare, mul(weight(P)[h], w.disk[h][0]["sh"]), P)))      # the judge's count
    verdict = w.judge(NEVER, L.K.sign(centre(s1, P) % Q, NEVER))
    return verdict, set(found), "%d approvals; the side branch ends at the echo, and of 1280 in M^(i) and L_i sh_i: %s" % (len(w.approved), found)


def solve(rows, target):
    """Factors that give the target as a sum of rows, modulo P."""
    A, used = np.c_[np.array(rows).T, target] % P, []
    for c in range(len(rows)):
        r = len(used) + np.flatnonzero(A[len(used):, c])
        if len(r):
            k = len(used)
            A[[k, r[0]]] = A[[r[0], k]]
            A[k] = mul(A[k], pow(int(A[k, c]), -1, P))
            f = A[:, c].copy()
            f[k] = 0
            A = (A - mul(f[:, None], A[k])) % P
            used.append(c)
    out = np.zeros(len(rows), np.int64)
    out[used] = A[:len(used), -1]
    return None if A[len(used):, -1].any() else out


def other_message(w, branches=392):
    """Party 2 approves ONE, and party 1 approves TWO only. In rounds 2 and 3 a message of party 1 is affine in c, in c c* and in W', so copies under other W' give its message for ONE."""
    L = Lead(w)
    B = L.batch()
    (h, good, mine), true = (B["ps"][i] for i in (1, 2, BAD)), np.zeros(3, int)
    for a in range(ATTEMPTS):
        g, twin = gen("false W", a), mine.copy()
        for p, msg in ((h, TWO), (twin, TWO), (good, ONE), (mine, ONE)):
            p.approve(msg)
        # The twin follows a branch to form its digests. "bare" takes the stream with party 3 off a message of h, and "back" adds the one for the request on ONE.
        bare = lambda x, k, t: L.strip(B, 1, x, P, "online", k, t.dg)
        back = lambda x, k: (x - L.strip(B, 1, 0 * x, P, "online", k, mine.dg)) % P
        twin.one(a=a, msg=TWO)
        W = (good.one(a=a, msg=ONE) + mine.one(a=a, msg=ONE) + back(bare(h.one(a=a, msg=TWO), 1, twin), 1)) % P
        x, ps, rows, got = L.K.pick(ONE, W), [], [], []
        while len(ps) < branches:
            move = g.integers(0, P, 2)
            W2 = (W + np.r_[move, np.zeros(766, np.int64)]) % P
            if y := L.K.pick(TWO, W2):
                ps.append((h.copy(), twin.copy(), y["c"]))
                rows.append(np.r_[y["form"], move])
                ps[-1][1].two(W=W2)
                got.append(bare(ps[-1][0].two(W=W2), 2, ps[-1][1]))
        by = solve(rows, np.r_[x["form"], 0, 0])
        mix = lambda xs: mul(by[:, None], np.array(xs)).sum(0) % P
        v = (good.two(W=W) + mine.two(W=W) + back(mix(got), 2)) % P
        got = [bare(p.three(v=v), 3, t) for p, t, _ in ps if t.three(v=v) is not None]
        d = (good.three(v=v) + mine.three(v=v) + back(mix(got), 3)) % P
        z1, z2 = (bare(p.four(d=d), 4, t) for p, t, _ in ps[:2] if t.four(d=d) is not None)
        s1 = divide((centre(z1 - z2, P) % Q).reshape(5, 256), ps[0][2] - ps[1][2])
        z = (good.four(d=d) + mine.four(d=d) + back(z1 + mulq(x["c"] - ps[0][2], s1).ravel(), 4)) % P
        sig, h = L.K.assemble(x, z % Q), ps[0][0]
        whole = lambda k: sum(p.R[k] for p in (h, good, mine)) % P                  # the judge's counts, to the end of this play
        true += [(W == (whole("mw") + h.R["dw"]) % P).all(), v[0] == (mul(x["form"], whole("test")[:-1]).sum() + whole("test")[-1]) % P, not ((d + whole("phi")) % P).any()]
        if sig:
            break
    found = (true[0] == a + 1, true[1] == a + 1, true[2] > 0, right(s1.ravel(), h.s1, Q), w.approved.count((1, ONE)))
    text = "attempts %d, with %d copies and one approval of each signer; W true in %d, v the scalar of the pick in %d, a reply that cancels the cover in %d; of 1280 in s1^(i): %d; approvals of this message by party 1: %d"
    return w.judge(ONE, sig), {found}, text % (a + 1, branches, *true, *found[3:])


# A row holds the play, the dropped pads, the outcome and the judge's counts that must come back.
ONLINE, ALL = ["online %d" % k for k in (1, 2, 3, 4)], 1280
TABLE = [("honest run", honest, [], "signed", None),
         ("honest run with no pad", honest, ONLINE + ["prep", "nonce-pad", "share", "load"], "signed", None),
         ("versions in two batches, without the pad share", versions, ["share"], "win", (ALL, ALL, ALL)),
         ("the same with a pad share that does not read the digest", versions, ["digest under share"], "win", (ALL, ALL, 0)),
         ("control: the same under all pads", versions, [], "nothing", (ALL, ALL, 0)),
         ("control of the judge: versions of both honest signers in one batch, under all pads", functools.partial(versions, batches=1), [], "no good signer", (ALL, ALL, 0)),
         ("copies on another message, without the pad online", other_message, ONLINE, "win", (True, True, True, ALL, 0)),
         ("control: the same under all pads", other_message, [], "nothing", (False, False, False, 0, 0)),
         *[("control: the same with the pad of round %d alone" % k, other_message, [x for x in ONLINE if x != "online %d" % k], "nothing", (k != 1, k != 2, k == 4, ALL * (k != 4), 0)) for k in (1, 2, 3, 4)],
         ("a side branch and the loading in two batches, without the pads prep and load", no_message, ["prep", "load"], "win", (True, ALL, ALL)),
         ("control: the same under all pads", no_message, [], "nothing", (True, 0, 0)),
         ("control: the same without the pad load only", no_message, ["load"], "nothing", (True, 0, 0)),
         ("control: the same without the pad prep only", no_message, ["prep"], "nothing", (True, ALL, 0))]


def job(t):
    verdict, found, text = TABLE[t[0]][1](World(t[1], TABLE[t[0]][2]))
    return "win" if wins(verdict) else "nothing" if not verdict["valid"] else "signed" if verdict["signed"] and verdict["budget"] else "no good signer", verdict["budget"], found, text


if __name__ == "__main__":
    jobs = [(k, seed) for k in range(len(TABLE)) for seed in (1, 2)]
    with Pool(4) as pool:
        done = dict(zip(jobs, pool.map(job, jobs, 1)))
    ok = True
    said = {"win": "forgery", "nothing": "no signature", "signed": "a signature on a signed message", "no good signer": "a forgery with no good signer"}
    for (k, seed), (got, budget, found, text) in done.items():
        good = got == TABLE[k][3] and budget == (got != "no good signer") and found in (None, {TABLE[k][4]})
        ok &= good
        print("ok  " if good else "FAIL", "%s, seed %d: %s; %s" % (TABLE[k][0], seed, said[got], text))
    print("all checks hold" if ok else "a check failed")
    sys.exit(0 if ok else 1)
