"""Counts and sums of section 6 in proofs/block-sessions.md (Lemma J1, Lemma J3 and Theorem 1').

Run: python3 block_join_bound.py
Each line prints pass or FAIL. Controls return the figures of proofs/moulin-unaided.md and proofs/moulin-engine-modules.md.
Then single constants are altered, and the script names the checks that fail. Logarithms are to base 2.
"""
import sys
from math import exp, lgamma, log, log2

q = 8380417
P = 240 * q * 2**13 + 1
N, BLOCK, LINES, POINTS = 16384, 238, 670400, 97 * 193**2
BASE = dict(attempts=BLOCK, p3=2**48 - 527, hL1=36 * 2**152, hfk=7 * 2**48, words=1536, rows3=128, blocks=2**52, runs=2**64)
# the rejection theorem on lines: order, kappa_0, kappa_1, kappa_2 (Table 1 of proofs/signs-on-lines.md)
SMALL, LARGE = (1680, 197 / 2**54, 395 / 2**65, 59 / 2.0**188), (1424, 305 / 2**54, 459 / 2**65, 119 / 2.0**187)
ROWS = {0: (-130.7, -271, -73.8), 1: (-130.7, -271, -73.8), 3: (-130.3, -269, -73.7)}


def keep(m): return m / 2 ** (m - 1).bit_length()


def cut(c, p, words=None):
    """log2 of Chernoff's bound on fewer than c kept words among 2c + 1024."""
    n = words or 2 * c + 1024
    x = c / n
    return -n * (x * log2(x / p) + (1 - x) * (log2(1 - x) - log2(1 - p))) if x < p else 0.0


def signing(core, row, blocks, a=2**14, Qs=2.0**60, Qc=2.0**22 + 1, Qh=2.0**180):
    """The signing layer's bound for Adv^sign as factor, power and value at the advantage core, without Q_s Q_h p_pt (2^-4225 at most). row = None gives Theorem A."""
    if row:
        al, k0, k1, k2 = row
        C, pw, e = exp((blocks * k0 + Qs * k1) / al), 1 - 1 / al, blocks * k2
    else:
        C, pw, e = 1.0022, 511 / 512, 2.0**-139
    pi3 = (1 + 2.0**-178) * (core + 2.0**-254) + Qh * Qh * 2.0**-513
    pi2 = 2.0**-200 + exp(Qs * 2**-87.4) * (C * pi3**pw + e)
    F = exp(Qc * (a - 1) * 2**-43.5 + Qc * 2**-88.5)
    return F * (exp(Qs * 2**-87.4) * C) ** (1 - 1 / a), pw * (1 - 1 / a), F * pi2 ** (1 - 1 / a)


def floor(s1, s2, iota, adv, runs, Qs=2.0**60, Qrs=2.0**22, coin=2.0 ** (180 - 512)):
    mac = (Qs + 2 * runs + 2 + 3 * Qrs) / P**3
    return runs * 2**s1 + 2.0**s2 + exp(runs * 2**iota) * (runs * 2.0**-300 + mac + coin + adv)


def run(c, out=print):
    ok = True

    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond)
        out(("pass " if cond else "FAIL ") + name + ": " + val)
    a = c["attempts"]
    chk("numbers of dithers fit 16 bits", 4 * (2 * (a - 1) + 1) + 3 < 2**16, str(4 * (2 * (a - 1) + 1) + 3))
    chk("attempts and their count fit a byte", a <= 255, str(a))
    squares = POINTS + 2 * LINES + 2816 * a + 764 * a
    later = 8835 + 3315 * a + 3 * 2946 + 135168 + 2 * LINES + (128 + 426 + 320 + 2816 + 2816 + 256 + 611 + 234 + 2 + 121) * a
    chk("the longest stream, the weights of a lane", squares + later < 2**24, f"{squares:,} + {later:,} = 2^{log2(squares + later):.2f}")
    primes = [2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103, c["p3"]]
    chk("primes refuse a word rarely", max(1 - keep(p) for p in primes) < 2**-26 and 1 - keep(c["p3"]) < 2**-38,
        f"at most 2^{log2(max(1 - keep(p) for p in primes)):.2f}; the prime of row 1 2^{log2(1 - keep(c['p3'])):.2f}")
    masks = [(24, 2 * 9 * 2**152), (24, 2 * c["hL1"]), (N, 2 * 3 * 2**47), (532480, 2 * 3 * 2**47), (532480, 2 * c["hfk"])]
    chk("interval masks refuse a try with 7/16 at most", max(1 - keep(m) for _, m in masks) <= 7 / 16, " ".join(f"{1 - keep(m):.4f}" for _, m in masks))
    plain = max(cut(k, min(keep(m) for m in [P, q] + primes)) for k in list(range(1, 5000)) + [2**e for e in range(13, 25)])
    chk("draws modulo P, q or a prime, at each length", plain < -3000, f"2^{plain:.0f}")
    chk("long interval masks refuse with 1/4 at most", max(1 - keep(m) for k, m in masks if k > 24) <= 1 / 4, " ".join(f"{1 - keep(m):.4f}" for k, m in masks if k > 24))
    worst = max([plain] + [cut(k, keep(m)) for k, m in masks])
    chk("caps of 2c + 1024 words", worst < -1000, f"2^{worst:.0f}")
    el = cut(256, 1 - 2.0**-26, c["words"])
    chk("an element of degree 256", el < -30000, f"2^{el:.0f}")
    tries = 1024 * log2(7 / 16)
    draws = log2(c["runs"] * (127 * 24 + 4096) + 2.0**60 * 128 * 4 * 127)
    chk("draws in all", draws < 100, f"2^{draws:.1f}")
    tot = max(100 + worst, 180 + worst, 180 + 24 + tries, 180 + el) + 2
    chk("all caps together", tot < -900, f"2^{tot:.0f}")
    R, ct = log2(c["runs"]), 38  # runs and ciphertexts
    ch = 2 * 2.0 ** (2 * R - 513) + 2 * 2.0 ** (2 * ct - 257) + 255 * 2.0 ** (R + ct - 256) + 255 * 2.0 ** (R - 256) + 2.0**tot
    chk("the small terms of the channels", ch < 2.0**-146.001, f"2^{log2(ch):.4f}")
    Qc = 2.0**22 + 1
    chk("rows of a write in row 3", c["rows3"] * 127 < 2**14, str(c["rows3"] * 127))
    seed = Qc * 2.0 ** (180 - 512) + (Qc + 1) * (c["rows3"] / 32) * 2.0**-294
    chk("seed openings in row 3", seed < 2.0**-269, f"2^{log2(seed):.2f}")
    chk("blocks hold 2^60 attempts at most", a * c["blocks"] <= 2**60, f"2^{log2(a * c['blocks']):.2f}")
    want = {"small": (1.05, 0.9993, -129.9), "large": (1.08, 0.9992, -127.9)}
    for name, row in (("small", SMALL), ("large", LARGE)):
        f, pw, zero = signing(0.0, row, c["blocks"])
        w = want[name]
        at = signing(2.0**-128, row, c["blocks"])[2]
        chk(f"Theorem A' at the caps, {name}", f <= w[0] and pw >= w[1] and log2(zero) <= w[2],
            f"factor {f:.4f}, power {pw:.6f}, term 2^{log2(zero):.2f}; 2^-128 becomes 2^{log2(f) - 128 * pw:.2f} beside the term, 2^{log2(at):.2f} with it")
        for r, (s1, s2, io) in ROWS.items():
            x, y = floor(s1, s2, io, zero, c["runs"]), floor(s1, s2, io, zero, 2.0**40, Qs=2.0**40)
            chk(f"  row {r}: one key, all advantages zero", log2(x) < (-65.4 if r == 3 else -65.6) and log2(y) < -89,
                f"2^{log2(x):.2f} at the caps, 2^{log2(y):.2f} at 2^40 runs and attempts; all factors {f * exp(c['runs'] * 2**io):.4f}")
    out(f"     factors in bits at the caps: RLWE {log2(5) + R:.2f}, MLWE_64 {log2(263) + R:.2f}, MLWE_38 and MLWE_24 {8 + log2(Qc) + R:.2f}, trapdoors {12 + log2(Qc + 1):.2f} and {14 + log2(Qc + 1):.2f}")
    f, pw, zero = signing(0.0, None, 0)
    chk("control: Theorem A", abs(f - 1.0078) < 5e-4 and abs(pw - 0.99798) < 1e-5 and -139 < log2(zero) < -138.9, f"{f:.4f}, {pw:.5f}, 2^{log2(zero):.2f}")
    x, y = floor(-130.7, -271, -75.78, zero, 2.0**64, coin=0), floor(-130.3, -269, -75.19, zero, 2.0**64, coin=0)
    chk("control: one key on the ring and on modules", -65.7 < log2(x) < -65.6 and -65.5 < log2(y) < -65.4, f"2^{log2(x):.2f}, 2^{log2(y):.2f}")
    return ok


def plants():
    edits = [("attempts", 256), ("attempts", 8200), ("p3", 2**47 + 1), ("hL1", 33 * 2**152), ("hfk", 2**48 + 1), ("words", 300), ("rows3", 160), ("blocks", 2**53), ("runs", 2**65)]
    seen = 0
    for k, v in edits:
        lines = []
        ok = run({**BASE, k: v}, lines.append)
        seen += not ok
        print(("seen   " if not ok else "MISSED ") + f"{k} = {v}: " + "; ".join(x[5:].split(":")[0].strip() for x in lines if x.startswith("FAIL")))
    return seen == len(edits)


if __name__ == "__main__":
    good = run(BASE)
    sys.exit(0 if plants() and good else 1)
