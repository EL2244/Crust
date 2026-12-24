#!/usr/bin/env python3
"""A forgery on unaided Moulin over a KEM with weak keys, under a cap on all ciphertexts and under caps at birth (proofs/adaptive-late-committees.md, section 4).

Run: python3 adaptive-moulin-unaided-weak-keys.py   (about three minutes on four cores)

The parties run the second program of the crate at full size, on the plain engine (see _moulin_unaided_plays.py). The KEM is ML-KEM-1024 with a leak added, which ML-KEM is not known to have:
a key is weak with chance 1/64 and shows it, and a ciphertext to a weak key shows its secret with chance 1/8. Honest machines show 256 keys. The game counts the honest ciphertexts to them,
under a total of 24 or under a cap for each key that is set before the key is shown, and an honest party starts no run past a cap. One adversary plays all games. It names a list of T + 1 = 4 lines
around a weak key, with one more honest line and two lines of its own, and starts runs on it. It never reads the holder of the key, which confirms the list and gets no message of a session.
"""
import hashlib

import numpy as np

from _moulin_unaided_plays import WHOLE, Group, Rule, build, each, judge_key, lagrange, onward, place, q

KEYS, CAP, A, B = 256, 24, 64, 8
SENT = {}      # the secrets that the adversary's own processes have encapsulated
OWN = build(Rule("the adversary's code", ("channel", "kem.decaps(dk, ct)", "(dk(ct) if callable(dk) else kem.decaps(dk, ct))"),
                 ("channel", "        return cts\n", "        self.keep(cts)\n        return cts\n")))
OWN.channel.Run.keep = lambda run, cts: SENT.update({ct: run._ss[j] for j, ct in cts.items()})


def chance(data, n): return int.from_bytes(hashlib.sha256(data).digest()[:8], "little") % n == 0
def weak(ek): return chance(b"key" + ek, A)


def leak(holder, ct):
    """The added leak. It is the only code that reads the holder's secret key."""
    return WHOLE.fips203.decaps(holder.dk, ct) if weak(holder.ek) and chance(ct, B) else None


def around(name, holder):
    stand_in = place(OWN, 2, name + "/stand-in", True)
    stand_in.ek = holder.ek
    return Group(WHOLE, name, 3, 4, places=[place(WHOLE, 1, name + "/honest"), stand_in, place(OWN, 3, name + "/3", True), place(OWN, 4, name + "/4", True)])


def attempt(g, holder, force=False):
    """One key generation. Returns None if the adversary ends it after the ciphertexts, else whether it signs, or the check at which the honest party stops."""
    s = g.open_keygen().run(until=1)
    secret = leak(holder, s.message(1, 1, "kem")[2])
    if secret is None and not force:
        return None
    g[2].dk = lambda ct: SENT.get(ct) or secret or bytes(32)
    s.run(lie=onward)
    if 1 not in s.out:
        return s.aborts.get(1)
    g.name = s.out[1]
    return judge_key(g.pk, sum(g[i].shares[g.name].sq * w % q for i, w in zip((2, 3, 4), lagrange([2, 3, 4], q))) % q)


def game(caps, seed):
    """caps gives the cap of key number k. Returns the number of runs up to a forgery, or 0."""
    holders, runs = [place(WHOLE, 2, "holder %d/%d" % (seed, k)) for k in range(KEYS)], 0
    for k, h in enumerate(holders):
        g = around("list %d/%d" % (seed, k), h) if weak(h.ek) else None
        for _ in range(caps(k) if g else 0):
            if runs == CAP:
                return 0
            runs += 1
            if attempt(g, h) is True:
                return runs
    return 0


GAMES = 96
for caps, text, p in ((lambda k: CAP, "a total alone", (1 - (1 - 1 / A) ** KEYS) * (1 - (1 - 1 / B) ** CAP)),
                      (lambda k: int(k < CAP), "caps at birth, one ciphertext for each of 24 keys", 1 - (1 - 1 / A / B) ** CAP),
                      (lambda k: CAP * (k == 0), "caps at birth, 24 for one key", (1 - (1 - 1 / B) ** CAP) / A)):
    wins = [x for x in each([lambda s=s: game(caps, s) for s in range(GAMES)]) if x]
    print("%s: a forgery in %d of %d games, %.1f by the formula, after %.1f runs in the mean" % (text, len(wins), GAMES, GAMES * p, np.mean(wins or [0])), flush=True)
    assert abs(len(wins) - GAMES * p) < 4 * (GAMES * p * (1 - p)) ** .5 + 1
strong = next(h for k in range(KEYS) for h in [place(WHOLE, 2, "holder 0/%d" % k)] if not weak(h.ek))
stop = attempt(around("forced", strong), strong, True)
print("control, the adversary goes on with a secret that has not shown: the honest party stops at", stop)
assert stop == "C4"
