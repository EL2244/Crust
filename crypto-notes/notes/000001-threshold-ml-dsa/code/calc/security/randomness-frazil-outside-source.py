"""Frazil for outside signers with a known source at one helper (security/randomness-seeds.md, other forms).

Run:  python3 randomness-frazil-outside-source.py   (under a minute)

All bytes that one honest helper draws after the set-up are known, and its own key is 32 such bytes. So its noise is known. Where T1 = h + 1, it can be the only honest maker of the part that masks c s1, at all places of an attempt.
A release on such an attempt lies on the grid of the table up to c s1, which the remainder gives, by least squares over the releases so far. In the controls the own key also hashes the share, as in the specification, or one good maker stands beside them.
The play runs on ../variants/outside_tables_toy.py at full size, whose batches and key generation are ideal. Here the noise of a maker comes from its private seed.
"""
import hashlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the toy needs these)
import mpmath  # noqa: F401
import numpy as np

toy = Path(__file__).resolve().parents[1] / "variants" / "outside_tables_toy.py"
sys.path.insert(0, str(toy.parent))
T = {"__file__": str(toy), "__name__": "toy"}
exec(toy.read_text().split("good = [run(")[0], T)
MT, KEY, Q, source, plain = T["MT"], T["KEY"], T["Q"], T["rng"], T["split"]
noise = lambda *a: np.random.default_rng(list(hashlib.shake_256(repr(a).encode()).digest(32)))


class Source:
    """The toy's generator, but that the noise of makers comes from their private seeds."""

    def __getattr__(s, x): return getattr(source, x)
    def normal(s, mean, dev, shape): return np.array([r.normal(mean, dev, shape[1]) for r in s.seeds[:shape[0]]])


class Helpers(T["World"]):
    def attempt(w, n):
        makers = w.rule(w.C.T2, n[2])
        fresh = {a: source.bytes(48) for a in makers}
        T["rng"].seeds, w.terms = [noise(fresh[a], w.own_key[a], a, n) for a in makers], []
        out = super().attempt(n)
        w.items[n].update(makers=makers[:w.C.T1], fresh=fresh, terms=dict(zip(makers, w.terms[0])))
        return out


def forge(s1):
    mu = MT.message_representative(KEY.pk, b"never approved")
    for _ in range(300 if abs(s1).max() <= 4 else 0):
        y = source.integers(1 - 2 ** 19, 2 ** 19, 1280)
        w1, ct, c, _ = MT.challenge(mu, MT.rd(KEY.A.times(y % Q)))
        if KEY.finish(b"never approved", y + MT.times(c, s1), w1, ct, c):
            return True
    return False


def play(M, h, T1, T2, share):
    """Gives the releases on attempts of these makers after which s1 signs, or None after four."""
    w, hit = Helpers.__new__(Helpers), h + 1
    T["split"] = lambda *a: (lambda v: (w.terms.append(v), v)[1])(plain(*a))
    T["World"].__init__(w, M, h, 3, T1, T2, 11, KEY)
    drawn = {a: source.bytes(32) for a in w.H}
    top, size = np.zeros((5, 256), complex), np.zeros(256)
    w.own_key, C, releases = {a: (drawn[a], w.pt["s1"][a].tolist() if share else 0) for a in w.H}, w.C, 0
    while releases < 4:
        lid = w.start(b"x", 1)
        x = w.at(lid, 0)
        s = T["ask"](w, lid, 0)
        it = w.items[x["items"][0]]
        if s[2] and set(it["makers"]) == set(range(1, T1 + 1)):
            releases += 1
            z, cheats = w.unlock(lid, 0, s[0], s[1][0]), range(1, hit)
            known, terms = sum(it["y"][a] for a in cheats), sum(it["terms"][a] for a in cheats)
            e = noise(it["fresh"][hit], (drawn[hit], 0), hit, x["items"][0]).normal(0, C.V1 ** .5, 1280)
            left = np.array([MT.centre(z - known - np.rint(Q * ((C.k1 * v - terms) % 2 ** C.n) / 2 ** C.n + e).astype(np.int64), Q) for v in range(-15, 16)])
            turned = np.fft.fft(x["p"][3] * MT.TW)
            top, size = top + turned.conj() * np.fft.fft(left[abs(left).argmin(0), np.arange(1280)].reshape(5, 256) * MT.TW), size + abs(turned) ** 2
            if forge(np.rint((np.fft.ifft(top / size) * MT.TW.conj()).real).astype(np.int64).ravel()):
                return releases
        w.drop(lid)


T["rng"], ok = Source(), []
print("Releases on attempts whose makers are the cheaters and this helper, until s1 signs: an own key of drawn bytes | an own key on the share too | drawn bytes, and one good maker more")
for M, h, T1, T2 in ((3, 1, 2, 3), (4, 1, 2, 3), (5, 2, 3, 5), (7, 2, 3, 4)):
    a, b, d = ([play(M, h, T1 + more, T2, share) for _ in range(3)] for share, more in ((0, 0), (1, 0), (0, 1)))
    ok.append(a == [1] * 3 and b == d == [None] * 3)
    print(f"{'ok  ' if ok[-1] else 'FAIL'} {M} helpers, {h} corrupt, T1 = {T1}, three signers: {a} | {b} | {d}", flush=True)
sys.exit(0 if all(ok) else 1)
