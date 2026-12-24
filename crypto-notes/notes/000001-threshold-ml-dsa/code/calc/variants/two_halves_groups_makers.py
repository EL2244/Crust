"""Others make the commitment: two outsiders, or helpers among the holders, beside what beats each.

Bytes per session, with no new keys, and with failed sessions for Rime alone. Run: python3 two_halves_groups_makers.py
"""
import importlib
import math
import os
import sys

from scipy.stats import norm

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "short-keys"))
rows = importlib.import_module("_rows")
Q, needed, nilas, width, z_sup, P65 = rows.Q, rows.needed, rows.nilas, rows.width, rows.z_sup, rows.P65

GAP, TAG = 11800, 32


def bits(dev, wrap=1e-3):
    """Bits of a modulus under which a response of this deviation wraps with chance at most wrap."""
    return next(b for b in range(10, 24) if 2560 * norm.sf(2 ** (b - 1) / dev) <= wrap)


def budget(pieces, b, s2, keys):
    """The budget at posterior 7.5 when this many second nonces, rounded to b bits, and keys shares fill the room."""
    var = (GAP**2 - keys * 49 * s2**2) / pieces - (Q / 2**b) ** 2 / 12
    return (var - 4) * (1 / 7.5**2 - 1 / s2**2)


nilas = nilas(17)
print("control: Nilas at 17 signers sends", nilas["sent"], "B (printed: 5104), budget", nilas["B"])
print("control: the rule for budgets gives", round(budget(17, 11, width(nilas["s2"]), 17), -2), "for Nilas's row")

print("\ntwo outsiders, T = 17: form, budget, signatures, bits of z, a signer sends, an outsider sends, all send")
for name, b_ in (("short pieces, Nilas's widths", None), ("masks, Nilas's budget", nilas["B"]), ("masks, full budget", budget(2, 10, 52.8, 1))):
    if b_ is None:
        y = width(nilas["y1"])
        bz = (2 * z_sup(2 * y * y + 49 * 90.5**2, P65)).bit_length()
        b_, signer, maker = nilas["B"], 160 * bz + 2 * TAG, 1920 + 112 + 17 * TAG
    else:
        bz = bits(math.sqrt(2 * needed(52.8, 7.5, b_) ** 2 + 49 * 52.8**2))
        signer = 160 * bz + 2 * TAG
        maker = 1920 + 112 + 17 * TAG + 160 * bz
    print(name, round(b_, -2), round(b_ / 52, -2), bz, signer, maker, 17 * signer + 2 * maker, sep=" | ")
for name, remote, local, runs in (("Whiteout", 6100, 6100, 1), ("Rime, accept bits first", 18800, 11200, 1.11), ("Rime, schedule for two signers", 23700, 11200, 1.11)):
    print("two servers gated by approvals on", name, "| a signer sends", round(2 * TAG * runs), "| servers", remote, local, "| all send", round(17 * 2 * TAG * runs + remote + local))

print("\nhelpers at 13 of 25, 12 corrupt: posterior of s1, bits of z, a signer in the mean, a helper, all send, mean over 25")
for post in (26.0, 7.5):
    s1 = 90.5 if post > 20 else 28.6
    y = needed(s1, post, nilas["B"])
    bz = bits(math.sqrt(13 * y * y + 49 * s1 * s1))
    own = bits(math.sqrt(y * y + 49 * s1 * s1))
    maker = 2112 + 112 + 13 * TAG
    total = 13 * (160 * bz + 13 * TAG) + 13 * maker
    print(post, bz, round(160 * bz + 13 * TAG + maker / 13), maker, total, round(total / 25),
          "| Nilas with the same trims:", 2224 + 160 * own, 13 * (2224 + 160 * own), round(13 * (2224 + 160 * own) / 25), sep=" ")
print("Nilas as specified on k rotating sets of 13 among 25: k, bytes of the busiest party in the mean")
for k in (1, 2, 3, 4, 6, 25):
    print(k, round(nilas["sent"] * math.ceil(13 * k / 25) / k))
