#!/usr/bin/env python3
"""The prices and terms of proofs/glaze-joined-bound.md: added bytes and rounds, the guess under falls, and the small terms.
That page takes the guess of its Table 2 from part 2. From part 3 it takes the sum under Q_h 2^-242.4 in Lemma 3 and the engine's statistical term, 2^-66.7 without the guess and 2^-45.7 with it, which ideas/test-hidden/glaze-joined-hardened.md quotes too. From part 4 it takes the roots of Lemma 7 at N = 25. Of part 1 it states the rounds only: a bound pool takes twice the plain rounds and two more.
Run: python3 glaze_bound_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Bytes are kB sent; kB received, for each party and later signature, with the pool, on the count of glaze_joined_prices.py.
Control: with nothing added the count returns the printed prices of the plain form, and it misses them once the gates are added.
"""
from math import comb, log2, sqrt

from _glaze_narrower import ADDED
from glaze_joined_prices import NARROWER, ROWS, price

PLAIN = {201: (48, 163), 202: (87, 333), 203: (151, 466), 204: (54, 321), 205: (66, 429), 206: (74, 431), 207: (40, 109), 211: (81, 178),
         212: (509, 522), 213: (2297, 1385), 214: (205, 506), 221: (85, 435), 222: (61, 323), 223: (42, 161), 225: (49, 423),
         226: (55, 423), 227: (71, 433)}


def added(r, x):
    """Bytes that the rules add to a pool, a block and a call, and their sum for a signature."""
    s, nodes = r.signers, r.chain + 11
    gates = 32 * (s - 1)
    pool = (96 + nodes * gates, 96 * s + 32 * nodes + (nodes - 1) * (4 + 64 * s))   # with the string and the longer secret of the toss
    block = (2 * gates + 32, 64 * s + 32)
    call = (gates, 2 * 32 + 32 * s)
    blocks, calls = x["attempts"] / x["k"], 1 / x["passes"]
    total = [x["attempts"] * pool[i] / x["size"] + blocks * block[i] + calls * call[i] for i in (0, 1)]
    return pool, block, call, total


def lg(*terms):
    """log2 of a sum of powers of two."""
    top = max(terms)
    return top + log2(sum(2 ** (t - top) for t in terms))


if __name__ == "__main__":
    rows = list(ROWS) + list(NARROWER) + list(ADDED)
    plain = {r.no: price(r, k=r.k) for r in rows}
    near = lambda x, p: abs(x[0] - p[0]) <= 0.55 and abs(x[1] - p[1]) <= 0.55
    ok = all(near((plain[r.no]["sent"], plain[r.no]["got"]), PLAIN[r.no]) for r in rows)
    moved = [near((plain[r.no]["sent"] + added(r, plain[r.no])[3][0] / 1e3, plain[r.no]["got"] + added(r, plain[r.no])[3][1] / 1e3), PLAIN[r.no]) for r in rows]
    print("control: the plain prices %s on all %d rows; with the added bytes %d rows still meet them" % ("return" if ok else "are MISSED", len(rows), sum(moved)))
    fields = lambda s: ((32 * (s - 1) + 64 - 32) + 32 * (s - 1), (64 * s + 64 - 64) + 32, 32 * (s - 1), (32 + (64 - 32) * s) + 32)   # Reveal, Score; Prove, Answer
    same = all(added(r, plain[r.no])[1] + added(r, plain[r.no])[2] == fields(r.signers) for r in rows)
    print("cross count: the bytes of a block and a call, message by message, %s" % ("agree" if same else "DIFFER"))
    print("1. row | plain | bound | added, kB | added, % | B added to a pool; a block; a call (sent, received) | rounds of a pool, plain and bound")
    for r in rows:
        x = plain[r.no]
        pool, block, call, total = added(r, x)
        print("%d %s | %.1f; %.1f | %.1f; %.1f | %.2f; %.2f | %.1f; %.1f | %d, %d; %d, %d; %d, %d | %d, %d"
              % (r.no, r.name, x["sent"], x["got"], x["sent"] + total[0] / 1e3, x["got"] + total[1] / 1e3, total[0] / 1e3, total[1] / 1e3,
                 total[0] / 10 / x["sent"], total[1] / 10 / x["got"], *pool, *block, *call, r.chain + 10, 1 + (r.chain + 11) + (r.chain + 10)))
    shares = [(added(r, plain[r.no])[3][0] / 10 / plain[r.no]["sent"], added(r, plain[r.no])[3][1] / 10 / plain[r.no]["got"]) for r in rows]
    print("share added, %%: sent %.1f to %.1f, received %.1f to %.1f" % (min(x[0] for x in shares), max(x[0] for x in shares), min(x[1] for x in shares), max(x[1] for x in shares)))

    guess = lambda t, n, f: log2(comb(n, f) / comb(t - 1, f))
    print("2. the guess, log2 of C(N, f) / C(T - 1, f): T of N | f = T - 1 | T - 2 | T - 3")
    for t, n in ((5, 5), (7, 10), (13, 19), (17, 17), (17, 25)):
        print("%d of %d | %s" % (t, n, " | ".join("%.1f" % guess(t, n, t - j) for j in (1, 2, 3))))

    n, g = 25, guess(17, 25, 16)
    print("3. log2 of terms at N = 25 | Q_h = 2^128, R = 1 | 2^128, R = 2^20 | 2^180, R = 1 | 2^180, R = 2^20")
    terms = [("keys, R N^2 Q_h 2^-256", lambda q, r: r + 2 * log2(n) + q - 256),
             ("the wrapper, (R + 1) Q_h 2^-256 + Q_h^2 2^-509", lambda q, r: lg(lg(r, 0) + q - 256, 2 * q - 509)),
             ("runs, Q_h 2^-429, times R", lambda q, r: r + q - 429),
             ("false proofs, Q_h 2^-192.6 + 2 Q_h^2 2^-384", lambda q, r: lg(q - 192.6, 1 + 2 * q - 384)),
             ("the same times R, as in the plain theorem", lambda q, r: r + lg(q - 192.6, 1 + 2 * q - 384)),
             ("the guess times R Q_h 2^-242.4", lambda q, r: g + r + q - 242.4),
             ("the guess times R Q_h 2^-248", lambda q, r: g + r + q - 248),
             ("the guess times Q_h^2 2^-510", lambda q, r: g + 2 * q - 510),
             ("the guess times R 2^64 2^-130.7", lambda q, r: g + r + 64 - 130.7),
             ("the guess times R 2^-89.6", lambda q, r: g + r - 89.6)]
    for name, f in terms:
        print("%s | %s" % (name, " | ".join("%.1f" % f(q, r) for q in (128, 180) for r in (0, 20))))
    print("the rows of a guessed salt or seed, a closed leaf and the own positions sum to 2^%.2f" % lg(-255.0, -746, -242.5))
    print("if the guess also multiplied the term for false proofs, it would stand at Q_h 2^%.1f" % (g - 192.6))

    print("4. quantum queries, Q = 2^128, n = 2^104, N = 25: D; R | the three roots, squared | in units of DQ 2^-256 | collisions | DQ 2^-225")
    for d in (32, 64):
        for r in (0, 20):
            units = (4.01 * (sqrt(2 ** r) + sqrt(comb(n, 2)) + 1)) ** 2
            collide = 2 + 2 * log2(2 * sqrt(2) * 2 ** ((d + 128) / 2) + 2 ** 52) + lg(128, 104) - 512
            print("2^%d; 2^%d | %.1f | 2^%.1f | %.1f | %.1f" % (d, r, log2(units) + d + 128 - 256, log2(units), collide, d + 128 - 225))
    named = (3 * 4.01) ** 2
    print("with both ends named in each input under a pair key, at R = 1: 2^%.1f units" % log2(named))
