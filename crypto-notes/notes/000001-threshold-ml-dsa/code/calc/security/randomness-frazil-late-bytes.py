"""Frazil with noise from the own key, if all holders are copied: when the noise repeats (proofs/resets-seeds.md, section 4, rules (E4) and (F2)).

Run:  python3 randomness-frazil-late-bytes.py   (about a minute on four cores)

All four holders are copied in each batch, after Join, so both groups hold the outputs of one name. Each group goes on with an honest coordinator and a sound source, and they sign two messages on one attempt.
The adversary is anyone who reads both signatures. If the noise repeats, their difference is (c - c')s1 up to small hidden shifts, and least squares over pairs gives s1.
The play runs on the parties of ../variants/_moulin_tables_points.py at full size, 3 of 4. Batches are ideal, and the private seed of an attempt hashes the own key, the name and, under (E4), the late bytes.
Seals, tags and the late strings in the last digest are left out. With all guards copied they change only inputs of hashes (argued).
"""
import copy

from _frazil_values import *

globals().update({k: v for k, v in vars(importlib.import_module("_moulin_tables_points")).items() if not k.startswith("_")})
bad, KEY, MOST = [], Key(np.random.default_rng(84)), 24


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Sealed(Party):
    def late(s):
        """The draw of the late bytes."""
        s.bytes = s.source.bytes(64) if s.W.late else None

    def commit(s, name):
        s.rng = np.random.default_rng(list(H("seed", s.own_key, s.j, name, s.bytes)))
        return super().commit(name)


def sign(W, msg, item):
    """Commit and one list on one position. Gives the signature, or None."""
    (a, k, coin), c = item, Coordinator(W)
    c.held[a] = c.add(a, {j: p.commit(a) for j, p in W.p.items()})
    [p.take(a, c.held[a]["w"]) for p in W.p.values()]
    R = c.start((1, 2, 3), msg, [(a, k)], coin)
    if c.step(R, 1) and (W.form == 2 or c.step(R, 0)) and c.open(R, 0):
        return KEY.finish(msg, R["z"][0], *c.pick(R, 0)[1:4])


def read(sig):
    bits = np.unpackbits(np.frombuffer(sig[48:3248], np.uint8), bitorder="little").reshape(1280, 20)
    return sample_in_ball(sig[:48]), 2 ** 19 - bits @ (1 << np.arange(20))


def pairs(a):
    """Gives the pairs of signatures after which s1 signs, or None."""
    form, late, after, seed = a
    W = World(form, 4, 1, 3, set(), seed, (), KEY)
    W.late, top, size, got = late, np.zeros((5, 256), complex), np.zeros(256), 0
    for p in W.p.values():
        p.__class__, p.own_key, p.source = Sealed, W.rng.bytes(32), np.random.default_rng(W.rng.integers(2 ** 62))
        p.approved |= {b"one", b"two"}
    while got < MOST:
        item = W.new("attempt"), W.new("kit") if form == 3 else None, W.new("coin")
        if after:
            [p.late() for p in W.p.values()]
        twin = copy.deepcopy(W, {id(KEY): KEY, id(W.C): W.C})
        for p in twin.p.values():
            p.source = np.random.default_rng(W.rng.integers(2 ** 62))
        if not after:
            [p.late() for group in (W, twin) for p in group.p.values()]
        both = sign(W, b"one", item), sign(twin, b"two", item)
        for p in W.p.values():
            p.items, p.lists = {}, {}
        if all(both):
            (c, z), (d, y) = map(read, both)
            turned = np.fft.fft((c - d) * TW)
            top, size, got = top + turned.conj() * np.fft.fft((z - y).reshape(5, 256) * TW), size + abs(turned) ** 2, got + 1
            if signs(KEY, np.rint((np.fft.ifft(top / size) * TW.conj()).real).astype(np.int64).ravel()):
                return got


print(f"Pairs of published signatures until s1 signs a new message, in four runs, of at most {MOST}")
cases = (("late bytes, copied after their draw", 1, 1), ("no late bytes", 0, 0), ("control: late bytes, copied before their draw", 1, 0))
got = spread(pairs, [(form, late, after, i) for form in (3, 2) for _, late, after in cases for i in range(4)])
for n, (form, (name, late, after)) in enumerate((form, case) for form in ("three", "two") for case in cases):
    part = got[4 * n:4 * n + 4]
    check(f"{form} rounds, {name}: {part}", not any(part) if late > after else all(part) and max(part) <= 14)
sys.exit(1 if bad else 0)
