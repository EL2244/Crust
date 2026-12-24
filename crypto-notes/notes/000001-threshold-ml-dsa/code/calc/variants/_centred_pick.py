"""Whole signatures of Moulin's signing layer on real keys, under the plain pick or the pick with a centred row (proofs/block-sessions.md, section 5).

It follows moulin/rates.py draw by draw, with the parameter set as an argument: keys, hashes, offsets, hints and encodings are real, shares and dithers are summed normal values,
and a stock verifier checks each signature. The estimate multiplies the exact rate of the test by the mean, over attempts, of the chance that hints and z fit for a fresh normal response.
A file has the bytes of specs/glaze-centred.md, section 4, Centre is that of its section 5 on the top four bits of a place in a cell, and v_1 is Centre on row 0 of a_1, with no search for a better one."""
import random
import sys
from importlib import import_module
from math import sqrt
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa
from scipy.special import ndtr

import _block_walk as W

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "code" / "calc" / "moulin"), str(ROOT / "specs" / "reference")]
M, K, L, R = (import_module(m) for m in ("_moulin", "_pick", "_mldsa", "rates"))
Q, P, rd = M.Q, M.P, K.rd
REDUCED = bytes([1]) * 32, ROOT / "specs" / "reference" / "glaze-centred-reduced.bin"      # the seed of the matrix, and a file on a reduced basis
PLAIN = dict(var=M.VAR, g=(5, 20), lo=M.SMALL[0], hi=M.SMALL[1], d=M.SETS["small"]["dither"], th=M.THRESHOLDS)
sgn = lambda x, n: (x + 2 ** (n - 1)) % 2**n - 2 ** (n - 1)


def use(form):
    for m in (M, K, R):
        m.VAR, m.UNIT, m.THRESHOLDS = form["var"], 6 * form["var"], form["th"]
    M.SETS["here"] = M.parameter_set("standard", form["g"], M.CAPS, 0, (form["lo"], form["hi"]), form["d"])
    return M.SETS["here"]


class File:
    def __init__(s, path):
        raw = np.frombuffer(Path(path).read_bytes(), np.uint8).astype(np.int64)
        s.dual, mu = np.stack([raw[:65536] & 15, raw[:65536] >> 4], 1).reshape(512, 256), sgn(raw[65536:225088:2] + 256 * raw[65537:225088:2], 16)
        s.mu = np.split(mu, np.cumsum(511 - np.arange(191)))
        rows = sgn(raw[225088::3] + 256 * raw[225089::3] + 65536 * raw[225090::3], 24).reshape(513, 256)
        s.y, s.v0 = rows[:512], rows[512]

    def centre(s, places):
        """Steps 2 to 4 of Centre, on rows of places in sixteenths of a cell."""
        g = (places @ s.dual.T + 8) % 16 - 8
        for j in range(191, -1, -1):
            g[:, j] = sgn(g[:, j] - 16 * (sgn(512 * g[:, j] + g[:, j + 1:] @ s.mu[j] + 4096, 32) >> 13), 16)
        return sgn(g @ s.y, 24) >> 4

    def on(s, w14): return s.centre((np.atleast_2d(w14) + 32 >> 6) % 16)


def tables(a, matrix, v0, v1):
    """The products of X^e v_0 and X^e' (v_1, 1) with A, in the form of the plain offsets."""
    times = lambda v: matrix.times(np.r_[v, np.zeros(1024, np.int64)]).reshape(6, 256)
    return K.Offsets(np.stack([times(v0), (times(v1) + a[:, 1]) % Q], 1))


def pick(mu, w14, offsets):
    """Steps 2 and 3 of Pick, with the refusal of equal points before any hash."""
    order = np.argsort(offsets.scores(w14), kind="stable")[:16].tolist()
    if len({((offsets.moved(w14, k) + 512) % 2**14 // 1024).tobytes() for k in order}) == 16:
        return K.pick(mu, w14, offsets)


def block(rng):
    """The 238 nonces of a block on 18 directions (specs/signs-on-lines.md, section 5), with uniform secret and public signs."""
    sign = lambda *shape: 2 * rng.integers(0, 2, shape, np.int8).astype(np.int64) - 1
    place, points, sums = np.arange(18 * W.PRIME**2), sign(W.LEVELS, W.PRIME, W.PRIME), np.zeros((2, 18, W.PRIME, W.PRIME), np.int64)
    kept = (place < 446906) | (place >= 446906 + 82)
    number = np.cumsum(kept) - 1
    kind = ((number >= 422512).astype(int) + (number >= 445897)).reshape(18, W.PRIME, W.PRIME)
    for a in range(18):
        for m in range(W.LEVELS):
            sums[int(m >= 4), a] += W.WEIGHTS[kind[a], m] * np.roll(points[m], (-a * m, -a * a * m), (0, 1)) * sign(W.PRIME, W.PRIME)
    short, long = (x.ravel()[kept] + own * sign(W.LINES) for x, own in zip(sums, (40, 22)))
    return (W.mixer(short * long // 4)[:W.COORDS] * sign(W.COORDS)).reshape(W.BLOCK, 2816)


def play(job):
    """One key and its attempts. Modes: exact (one block on lines), unit (u = 0, v_0 = 1, v_1 = 0), zero (v_0 = 0), lost (Assemble leaves u out), other (the file under another matrix)."""
    form, signers, seed, file, mode = job
    s, rng, coins = use(form), np.random.default_rng(seed), random.Random(seed)
    key, turns = R.new_key(rng, s)
    rho = rng.bytes(32)
    rho = file[0] if file and mode not in ("unit", "other") else rho
    a = L.expand_a(rho)
    matrix = L.Matrix(a)
    t1, t0 = L.power2round((matrix.times(key[:1280]) + key[1280:]) % Q)
    pk = rho + L.pack(t1, 10)
    verifier = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    t0_turns, t1_turns = (np.concatenate([L.rotations(t[i:i + 256]) for i in range(0, 1536, 256)]).astype(np.float64) for t in (t0, t1))
    g, e = (np.repeat(x, (1280, 1536)) for x in (s["g"], M.dither_width("here")))
    x = block(rng) if mode == "exact" else np.rint(rng.normal(0, sqrt(form["var"]), (R.PER_KEY, 2816))).astype(np.int64)
    y = np.rint(x * (1 - 1 / P) / (2 * g) + rng.normal(0, 1, x.shape) * np.sqrt(signers * e * e + signers / 12)).astype(np.int64)
    w = (matrix.times(y[:, :1280].T).T + y[:, 1280:]) % Q
    rest, w14 = w.copy(), np.zeros_like(w)
    for _ in range(signers):
        part = rng.integers(0, Q, w.shape)
        rest, w14 = (rest - part) % Q, w14 + rd(part)
    w14 = (w14 + rd(rest)) % 2**14
    v0, v1, u, plain = np.eye(256, dtype=np.int64)[0], np.zeros(256, np.int64), np.zeros((len(x), 256), np.int64), K.Offsets(a)
    if file and mode != "unit":
        f = File(file[1])
        v0, v1, u = f.v0 * (mode != "zero"), f.on(rd(a[0, 1]))[0], f.on(w14[:, :256])
    offsets = tables(a, matrix, v0, v1) if file else plain
    moved = matrix.times(np.c_[u, np.zeros((len(x), 1024), np.int64)].T).T
    widths, edge = M.widths("here", signers), M.GAMMA1 - M.BETA - 0.5
    out = dict(n=len(x), fits=[], hints=[], none=0, same=0, released=0, signed=0, refused=0, changed=0, row=[], offset=[], square=(x.astype(float) ** 2).mean(), fail=np.zeros(5))
    for i in range(len(x)):
        message = rng.bytes(16)
        mu = L.message_representative(pk, message)
        chosen = (pick if file else K.pick)(mu, (w14[i] + rd(moved[i])) % 2**14, offsets)
        if mode == "unit":
            other = K.pick(mu, w14[i], plain)
            out["same"] += (chosen and chosen[:3:2]) == (other and other[:3:2])
        if chosen is None:
            out["none"] += 1
            out["fits"].append(0.0), out["hints"].append(0.0)
            continue
        k, w1, c_tilde, c, _ = chosen
        o = plain.vector(k)
        o[:256] = u[i] + L.rotations(v0) @ o[:256] + L.rotations(v1) @ o[256:512]
        cs, ct0 = (turns @ c).astype(np.int64), (t0_turns @ c).astype(np.int64)
        distance = L.centre(w[i] + moved[i] + offsets.product(k) + ct0 - w1 * 2 * M.GAMMA2, Q)
        hints = R.hint_counts(distance, widths[1])[:M.OMEGA_HINTS + 1].sum()
        box = lambda shift: np.prod(ndtr((edge - shift) / widths[0]) - ndtr((-edge - shift) / widths[0]))
        out["hints"].append(hints), out["fits"].append(hints * box(o))
        out["row"].append((distance[:256] ** 2).mean()), out["offset"].append((o[:256] ** 2).mean())
        masks = [r for r in (coins.getrandbits(44), coins.getrandbits(44)) if r < P]
        theta = -12 * int((g * x[i] * cs).sum() + (g * g * cs * cs).sum())
        if not (masks and K.admits((theta + K.noise(coins.getrandbits) + masks[0]) % P, masks[0] >> 37, s["window"])):
            continue
        out["released"] += 1
        due = 1 - hints, 1 - box(o), 1 - box(0 * o)
        o[:256] -= u[i] * (mode == "lost")
        z = L.centre(y[i, :1280] + cs[:1280] + o, Q)                                                        # Assemble, on public values
        h = L.decompose((matrix.times(z) - (t1_turns @ c).astype(np.int64) * 8192) % Q)[0] != w1
        failed = h.sum() > M.OMEGA_HINTS, np.abs(z).max() >= M.GAMMA1 - M.BETA
        out["fail"] += failed + due
        if any(failed):
            continue
        signature = L.encode_signature(c_tilde, z, h)
        for label, candidate in (("signed", signature), ("changed", signature[:100] + bytes([signature[100] ^ 1]) + signature[101:])):
            try:
                verifier.verify(candidate, message)
                out[label] += 1
            except InvalidSignature:
                out["refused"] += label == "signed"
    return out


def cell(pool, form, signers, keys, file=None, mode="", first=0):
    """The chance p that an attempt signs, with one deviation over keys, the attempts for a signature with theirs, and the counts.
    fail: released responses that fail on hints and on z, the estimates of both counts, and that for z with no offset."""
    runs = pool.map(play, [(form, signers, first + 1000 * signers + i, file, mode) for i in range(keys)])
    use(form)
    fixed, each = (1 - M.VOID) * M.test_rate("here"), np.array([np.mean(r["fits"]) for r in runs])
    out = {k: sum(r[k] for r in runs) for k in ("n", "none", "same", "released", "signed", "refused", "changed", "fail")}
    root = lambda k: sqrt(np.mean(np.concatenate([r[k] for r in runs] + [[0]])))
    p, error = fixed * each.mean(), fixed * each.std(ddof=1) / sqrt(keys)
    return out | dict(p=p, error=error, attempts=p and 1 / p, spread=p and error / p**2, test=fixed, row=root("row"), offset=root("offset"), square=np.mean([r["square"] for r in runs]))
