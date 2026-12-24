"""Parts that the plays on Nilas and Flurry share.

The references in specs/reference give each function of the specifications at the sizes of ML-DSA-65. Three inner loops are replaced by faster forms of the same functions (cSHAKE256, the base draw and the product by A), and the parties that use them reproduce the vector files of the crates.
The verifier is OpenSSL's. A net holds the random bytes of one play, the rules that are dropped and the refusals of honest parties.
"""
import importlib
import multiprocessing
import random
import sys
from pathlib import Path

import numpy as np
from Cryptodome.Hash import cSHAKE256
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _mldsa65 import intt, inverse, ntt

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(NOTE / "specs" / "reference"))
R = importlib.import_module("nilas")
Obj, Q, K, L, H, X, pack, unpack, mul, centre, Enc, Dec = (getattr(R, n) for n in "Obj Q K L H X pack unpack mul centre Enc Dec".split())


def G(label, x): return cSHAKE256.new(data=x, custom=R.PREFIX + label.encode())


HIGH = np.array([t >> 63 for t in R.THR], np.uint64)
def Draw(st, u, n):
    """The base draw compares 127 bits. The top 64 decide unless they tie with a threshold."""
    words = np.frombuffer(st.read(4096 * len(u) * n), "<u8").reshape(-1, 2)
    below, upto = np.searchsorted(HIGH, words[:, 1], "left"), np.searchsorted(HIGH, words[:, 1], "right")
    for k in np.flatnonzero(below != upto):
        v = (int(words[k, 1]) << 64 | int(words[k, 0])) >> 1
        below[k] = sum(t <= v for t in R.THR)
    base = (len(R.THR) - below) * (1 - 2 * (words[:, 0] & np.uint64(1)).astype(np.int64))
    return (base.reshape(n, len(u), 256) * np.array(u)[:, None]).sum(1)


TRANSFORMED = {}
def matvec(A, v):
    if id(A) not in TRANSFORMED: TRANSFORMED[id(A)] = (A, ntt(A))
    return intt((TRANSFORMED[id(A)][1] * ntt(v) % Q).sum(1))


R.G, R.Draw, R.matvec = G, Draw, matvec
def rho_of(domain): return R.seed_of(R.PREFIX, domain)
def A_of(domain): return R.ExpandA(rho_of(domain))
def Challenge(domain, w, mu, row): R.CONFIG.domain = domain; return R.Challenge(w, mu, row)


def stock(pk, M, sig, ctx=b""):
    """OpenSSL's verifier for ML-DSA-65."""
    try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, M, ctx)
    except (InvalidSignature, ValueError): return False
    return True


def sign_with(s1, pk, M, ctx=b"", tries=40):
    """A signature from the first part of the key and public values alone, or None. It needs a short s1 with A s1 near t."""
    if s1 is None or R.size(s1 := centre(np.asarray(s1, np.int64), Q)) > 1 << 13: return None
    A, t1, mu, rng = R.ExpandA(pk[:32]), unpack(pk[32:], 10), R.mu_of(H(pk, 64), ctx, M), np.random.default_rng(0)
    for _ in range(tries):
        y = rng.integers(-1 << 18, 1 << 18, (L, 256))
        w1 = R.HighBits(matvec(A, y))
        c = R.SampleInBall(ctilde := H(mu + pack(w1, 4), 48))
        v = (matvec(A, z := y + mul(c, s1)) - mul(c, t1 << 13)) % Q
        h = (R.HighBits(v) != w1).astype(np.int64)
        if h.sum() <= 55 and (R.UseHint(h, v) == w1).all() and R.size(z) < R.GAMMA1 - R.BETA: return R.sigEncode(ctilde, z, h)
    return None


def forges(s1, pk, M, ctx=b""): return (sig := sign_with(s1, pk, M, ctx)) is not None and stock(pk, M, sig, ctx)


def divide(v, d):
    """v / d in the ring modulo q, centred, or None if d has no inverse."""
    return None if not (e := ntt(d)).all() else centre(intt(ntt(v) * inverse(e) % Q), Q)


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
def at_roots(v): return np.fft.fft(v * TWIST)
def from_roots(V): return (np.fft.ifft(V) / TWIST).real


class Refused(Exception):
    """An honest step refuses. The argument names the test."""


class Net:
    def __init__(n, seed, drop=()): n.rng, n.drop, n.met, n.refused = random.Random(seed), set(drop), set(), []
    def fresh(n, size=64): return n.rng.randbytes(size)
    def keeps(n, rule): n.met.add(rule); return rule not in n.drop
    def need(n, rule, ok):
        if n.keeps(rule) and not ok: raise Refused(rule)
    def base(n, why, ok):
        """A test that no play drops."""
        if not ok: raise Refused(why)


def step(f):
    """A step of an honest party. It takes and gives bytes and names only, and a refusal gives None."""
    def run(s, *a, **k):
        assert all(isinstance(x, (bytes, str, int, type(None))) for x in (*a, *k.values())), "a message is not plain"
        try: return f(s, *a, **k)
        except (Refused, R.Abort) as e: s.net.refused.append(e.args[0])
    return run


def once(job):
    play, seed, drop, args = JOBS[job]
    out = play(n := Net(seed, drop), *args)
    return out, sorted(set(n.refused)), n.met


JOBS, BAD = [], []
def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text, flush=True)
    BAD.extend([] if holds else [text])


def table(rows, seeds=3):
    """A row is (text, rules, play) or (text, (event, control), play).
    With rules, names joined by ", ", the play runs with them dropped and under all rules, and if there are several also with each one kept.
    With an event the play takes True, or False for its control, and all rules hold. A play gives True if the gain shows."""
    JOBS.clear()
    for _, how, play in rows:
        names = how.split(", ") if isinstance(how, str) else None
        sides = [(names, ()), ((), ())] + [(set(names) - {r}, ()) for r in names if len(names) > 1] if names else [((), (True,)), ((), (False,))]
        JOBS.extend((play, s, drop, args) for drop, args in sides for s in range(seeds))
    with multiprocessing.get_context("fork").Pool(4) as pool: done = iter(pool.map(once, range(len(JOBS)), 1))
    for text, how, _ in rows:
        names = how.split(", ") if isinstance(how, str) else []
        got = [[next(done) for _ in range(seeds)] for _ in range(2 + (len(names) if len(names) > 1 else 0))]
        wins, why = [sum(bool(o) for o, _, _ in side) for side in got], sorted({r for _, rs, _ in got[1] for r in rs})
        first, second = ("without: " + how, "under all rules") if names else how
        more = "".join(" | with %s alone kept: %d" % (r, w) for r, w in zip(names, wins[2:]))
        met = all(r in m for r in names for _, _, m in got[0])
        check("%s | %s: %d of %d | %s: %d%s%s" % (text, first, wins[0], seeds, second, wins[1], ", refused at " + ", ".join(why) if why else ", no refusal", more),
              wins[0] == seeds and not any(wins[1:]) and met)


def end(): sys.exit(1 if BAD else 0)
