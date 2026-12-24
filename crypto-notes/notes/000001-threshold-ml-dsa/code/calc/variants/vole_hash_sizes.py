#!/usr/bin/env python3
"""Sizes of Glaze's hash-based proof in forms that are not built.
Run: python3 vole_hash_sizes.py   (about a minute)

The length formula of glaze_proof_size.py, with the radix of the digits and the bits asked of each coin as variables. Each line takes the shortest
shape with 3 to 48 entries in a row, 5 to 60 coefficients in a column and 1 to 10 layers. At another radix a range takes the
least count of digits that holds it, and no test on wraps is made. Coins from a toss take no proof of work. With tests summed over the signers a party
fetches one sum of the polynomials of both tests, and from each prover the values of its masks at the opened positions. These lines take the shape
with the fewest bytes in both directions together. Work is the count of
values in the commitment, over that of the built shape. The forms with tosses have no proof.
Controls: the formula returns the five lines of glaze_proof_size.py and the measured means, and misses them at another radix.
"""
import json
import sys
from functools import cache
from math import ceil, lgamma, log, log2

from _vole_bytes import EL, HERE, P, nodes, proof_size

nodes, LOGP = cache(nodes), log2(P)
lb = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
up = lambda a, b: -(-a // b)
BUILT = (9, 4, 386, 59)  # degree; digits of an entry of a, of kappa, and of the values chosen after the toss


def relation(radix):
    """Digits for the ranges that Table 1 of proofs/glaze-vole.md has to hold."""
    digits = lambda *ranges: sum(ceil(log(x) / log(radix) - 1e-9) for x in ranges)
    return radix, digits(6561), digits(13718) + 127 * digits(729), digits(106585, 5479, 5479, 56001, 112001, 112001, 19 ** 10, 2 * 2141450959 + 1)


def size(s, mu, beta, log_n, lam=192, rel=BUILT, work=12, coins=None, digest=None):
    """Parts of the proof in bytes, the leaf, the masks at the opened positions and the values in the commitment, or None.
    coins: bits for the combination, the points, the degree test and the positions."""
    degree, per, key, post = rel
    comb, points, test, places = coins or (lam,) * 4
    rows, rho, n = sum(up(x, s) for x in (per * up(257, s) * s, 7, 128, key, post, 32, 32, 32, 258, 258)), ceil(comb / LOGP), 2 ** log_n
    lp = next(x for x in range(1, 99) if sum(log2((P - 2 ** 20 - i) / (i + 1)) for i in range(x)) - lb(max(degree * (s + x - 1), 3 * s + 2 * x - 3), x) >= points)
    dw, d1, dg = s + lp - 1, degree * (s + lp - 1) - s, 3 * s + 2 * lp - 3
    nu = rows * up(max(1, dw + 1 - lp), mu) + rho * (up(max(1, d1 + 1 - lp), mu) + up(max(1, dg + 1 - lp), mu))
    nc = up(nu, beta)
    q = next((x for x in range(1, 200) if nc + x < n // 2 and lb(n, x) - lb(nc + x, x) + work >= places), None)
    if lp > mu or q is None:
        return None
    eta = ceil((test + lb(n, nc + q + 1)) / LOGP)
    hb, sb = digest or (up(2 * lam, 8), up(lam, 8))
    parts = dict(tests=EL * (eta * (nc + q) + rho * (d1 + 1 + dg)), rest=EL * (post + 96 + 516 + lp * (nu + beta * q) + q * beta * mu) + nodes(q, n) * hb + q * sb + hb + 10)
    return parts, (per * 257 + 7) * EL + sb, eta * q * EL, n * (beta * (mu + lp) + eta)


whole = lambda x: sum(x[0].values()) + x[1]
fetched = lambda x, others: x[0]["rest"] + x[1] + x[2] + x[0]["tests"] / others
GRID = [(s, mu, beta) for s in range(3, 49) for mu in range(5, 61) for beta in range(1, 11)]
UNIT = size(16, 16, 4, 13)[3]


def best(log_n=13, others=0, **how):
    """kB received from one prover, kB sent, the shape and the work. With tests summed, others counts the provers."""
    count = lambda x: whole(x) + x[2] + others * fetched(x, others) if others else whole(x)
    _, shape, x = min(((count(x), g, x) for g in GRID for x in [size(*g, log_n, **how)] if x), key=lambda y: y[:2])
    return (fetched(x, others) if others else whole(x)) / 1e3, (whole(x) + (x[2] if others else 0)) / 1e3, shape, x[3] / UNIT


ALL_TOSSED = dict(work=0, coins=(128, 128, 136, 128))

if __name__ == "__main__":
    show = lambda name, x: print("%s | %.1f | %s | %.1f" % (name, x[0], x[2], x[3]), flush=True)
    built = whole(size(16, 16, 4, 13)) / 1e3
    print("form | kB with the leaf | entries in a row, in a column, layers | work")
    show("as built", (built, 0, (16, 16, 4), 1))
    shortest = best()
    show("the built relation, shortest shape", shortest)
    for radix in (6, 19, 83):
        show("radix %d, digits %d, %d and %d" % relation(radix), best(rel=relation(radix)))
    for log_n in (14, 16):
        show("2^%d points" % log_n, best(log_n))
    show("220 bits, digests of 55 bytes", best(lam=220))
    show("220 bits, digests of 64 bytes", best(lam=220, digest=(64, 32)))
    for bits in (128, 135):
        x = best(work=0, coins=(192, 192, bits + 8, bits))
        show("positions (%d bits) and degree test (%d) from tosses, %.0f%% under the built size and %.0f%% under the shortest" % (bits, bits + 8, 100 - 100 * x[0] / built, 100 - 100 * x[0] / shortest[0]), x)
    for name, how in (("all coins from tosses", ALL_TOSSED), ("all but the combination, which keeps 192 bits", dict(work=0, coins=(192, 128, 136, 128)))):
        for signers in (5, 13, 17):
            x = best(others=signers - 1, **how)
            show("summed tests, %s, %d signers: %.1f kB sent, %.0f%% under the built size received" % (name, signers, x[1], 100 - 100 * x[0] / built), x)
    rows = [json.loads(line) for line in (HERE.parents[2] / "benchmarks" / "rows" / "glaze.jsonl").read_text().splitlines()]
    measured = {r["setting"]["security"]: r for r in rows if r["what"] == "proof-bytes"}
    ours = lambda lam, s, mu, beta, log_n, **how: sum(size(s, mu, beta, log_n, lam, digest=(64, 32) if lam == 228 else None, **how)[0].values())
    for lam, r in measured.items():
        print("%d bits: the formula gives %.0f B; the mean of %d proofs is %.0f B, from %d to %d; off by %.2f%%" % (
            lam, ours(lam, 16, 16, 4, 13), r["runs"], r["value"], r["low"], r["high"], 100 * abs(ours(lam, 16, 16, 4, 13) / r["value"] - 1)))
    lines = [(192, 16, 16, 4, 13), (228, 16, 16, 4, 13), (192, 18, 18, 4, 13), (192, 16, 16, 5, 14), (192, 16, 16, 4, 12)]
    checks = [("the five lines of glaze_proof_size.py return to the byte", all(abs(ours(*x) - sum(proof_size(*x, 12)[0].values())) < 1 for x in lines)),
              ("both measured means return within 0.3%", len(measured) == 2 and all(abs(ours(k, 16, 16, 4, 13) / r["value"] - 1) < 0.003 for k, r in measured.items())),
              ("radix 19 returns the counts of Table 1", relation(19) == (19, 3, 385, 40)),
              ("control: at radix 19 the built shape misses the measured mean by over 5%", abs(ours(192, 16, 16, 4, 13, rel=relation(19)) / measured[192]["value"] - 1) > 0.05)]
    for name, ok in checks:
        print("ok  " if ok else "FAIL", name)
    sys.exit(0 if all(ok for _, ok in checks) else 1)
