#!/usr/bin/env python3
"""Where the bounds of the opening theorem give out, the setup from a seed that the attacker picks (Section C.3),
the KEM's terms (Section A) and the finisher's traffic (Section F.3). Exponents are base 2."""

from math import ceil, log2

from certify import constants, lg, two, up
from core import adjugate
from sets import SETS

REQUESTS, KEM_FAILURE, CIPHERTEXT, CHECK, SHARE, DIGEST = 64, -174.8, 1568, 16, 32, 32  # ML-KEM-1024


def reaches_half(bound):
    """log2 of the x at which bound(x) = 1/2."""
    low, high = 0.0, 200.0
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(2.0**mid) < 0.5 else (low, mid)
    return low


print("queries at which a bound reaches 1/2")
print("  balance, K <= 5: classical %.1f," % reaches_half(lambda q: q * 2**-129.2), end=" ")
print("quantum %.1f" % reaches_half(lambda q: 8 * (q + 1) ** 2 * 2**-128.9))
print("  balance, K >= 8: classical %.1f" % reaches_half(lambda q: q * 2**-129.2 + q * q * 2.0**-256))
print("  last term of eps_1: %.1f" % reaches_half(lambda q: q * q * 2.0**-254))

# A request recomputes each member's id and key digest. An edge takes two rows, a pad and a check for each of its two
# posts, two shares and x. Twenty more cover the party's advert (3), lab, ctx, st, the lock, gamma, dg, chi, chi',
# the coefficients of the digits, five ties and two late rows.
others = max(2 * k + 9 * (k - 1) + 20 for k in range(2, 17))
term = log2(3) + 2 * (REQUESTS + 8) - 256
print("queries of one request outside H_c, K <= 16: at most %d" % others)
print("  at 2^8 each and 2^64 requests per advert, 3 Q^2 2^-256 is n_h^2 2^%.1f;" % term, end=" ")
print("n_h^2 2^-110 reaches 1/2 at n_h = 2^%.1f," % reaches_half(lambda n: n * n * 2.0**-110), end=" ")
each = REQUESTS + log2(2**-127.9 + 2.0**-128)
print("and passes the n_h 2^%.1f of the requests at n_h = 2^%.1f" % (each, 110 + each))

print("KEM: a hybrid from one challenge loses %d bits at K = 16;" % (REQUESTS + log2(16)), end=" ")
print("failures at the average rate cost n_h^2 2^%.1f" % (REQUESTS + KEM_FAILURE))

print("setup from a seed that the attacker picks: lg (d_cw + d_A), classical factor, quantum factor with it")
for name in SETS:
    c = constants(name)
    setup = two**-133 + c["A"]
    quantum = "none" if c["tie"] != 0 else "%.1f" % up(lg(c["quantum"] + setup))
    below = setup < c["classical"]
    print(
        "  set %s: %.1f, %.1f, %s; below the maximum: %s"
        % (name, up(lg(setup)), up(lg(c["classical"])), quantum, below)
    )

print("bytes of all posts and shares at a full roster")
for name in ("2", "5", "16"):
    s = SETS[name]
    k, d = s["K"], s["d"]
    word = log2(int(adjugate([s["g"].get(i, 0) for i in range(d)])[0]))
    row = ceil(d * log2(s["types"]["pad"][0]) / 8)
    if k == 2:  # one row and one word
        rows, seal = row, ceil(word / 8)
    elif s["digits"]:  # a digest in place of the rows, and three digits
        rows, seal = DIGEST, ceil(1.5 * word / 8)
    else:
        rows, seal = 2 * row, 2 * ceil(word / 8)
    post = CIPHERTEXT + rows + seal + CHECK + SHARE
    print("  class %s: %d x %d = %d" % (name, k * (k - 1), post, k * (k - 1) * post))
