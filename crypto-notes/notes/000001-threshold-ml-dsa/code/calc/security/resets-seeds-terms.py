"""Terms of proofs/resets-seeds.md, as base-2 logarithms.

Run: python3 resets-seeds-terms.py   (a second)
Control: the plain terms return the figures that proofs/seed-engine-quantum.md prints for hashed and opened coins, and a field that is one
degree short does not.
"""
import sys
from math import ceil, comb, log2

q, p, P = 8380417, 1021, 330 * 2**17 * 8380417 + 1
add = lambda *t: max(t) + log2(sum(2.0 ** (x - max(t)) for x in t))
call = lambda d: log2(14) + add(-256, -d * log2(q), -26 * log2(p))
link = add(-9 * log2(q), log2(q + 1) + 43 - 256, -20 * log2(p))
Qh, Qt, Nb, ok = 128, 76, 62, []
up = lambda x: ceil(10 * x) / 10                                       # that file rounds up
ok += [up(Qh + call(11)) == -120.9, up(Nb + link) == -127.9, up(Qh + call(10)) != -120.9]
print("control: hashed coins %.1f, opened coins %.1f; one degree short %.1f" % (up(Qh + call(11)), up(Nb + link), up(Qh + call(10))))
plain = add(log2(3) + 2 * Qh - 512, Qt + add(-256, -11 * log2(q)), Qh + call(11), Nb + link)
print("2^128 calls, 2^76 tests, 2^62 names: plain engine %.2f, sealed %.2f (calls of the seal %d)" % (plain, add(plain, Qh - 256), Qh - 256))
print("keys with F as an oracle: set-up %.1f, its strings %d, prints %.1f, own keys %d" % (add(2 + Qh - 256, 1 + Qt - 256), 1 + 2 * Qh - 512, 2 * Qh - 513, Qh - 256))
keys = lambda n: add(log2(n) + Qh - 256, 1 + Qt - 256, 1 + 2 * Qh - 512, 2 * Qh - 513)
# four for the set-up, one each for keys of set-ups, own keys, seeds, layer keys and own keys under the hash
ok += [keys(9) < -124, not keys(9) < -125]
print("all keys, nine units: %.1f, under -124 and not under -125" % keys(9))
for t in (76, 96, 128):
    print("2^%d tests by all copies: Verdict and Join %.1f, tags %.1f, early Answers %.1f" % (t, t + add(-256, -11 * log2(q)), t + add(-11 * log2(q), -256), t + add(1 - 6 * log2(P), -255)))
ok.append(add(1 - 6 * log2(P), -255) < -254 and 1 - 6 * log2(P) < -289)
print("an early Answer: %.1f in the field of P and -255 on bits, together under -254: %s" % (1 - 6 * log2(P), ok[-1]))
print("tags of 24 bytes: calls of the seal %d" % (Qh - 192))
for D in (40, 64):
    print("quantum, 2^128 queries at depth 2^%d: seals %d, hashed coins %.1f" % (D, 2 + Qh + D - 256, up(2 + Qh + D + add(call(11), -255))))
# ExpandS on a private seed (specs/nunatak-cores.md, section 7) calls H once for each of 11 polynomials. A half-byte gives a coefficient with chance 9/16.
short = lambda n: log2(sum(comb(2 * n, i) * 9**i * 7**(2 * n - i) for i in range(256))) - 8 * n
ok += [short(481) < -256, not short(480) < -256]
print("ExpandS runs out of 481 bytes: %.1f for a call, %.1f for a seed, %.1f at 2^128 calls; control, 480 bytes: %.1f for a call" % (short(481), short(481) + log2(11), Qh + short(481), short(480)))
# Spare strings. Modulo p a string of ten bits has 32 spares (specs/seed-engine.md), and modulo P one of eight bytes has 16 (specs/serac.md; proofs/frazil.md for the second prime).
zero_p = lambda spares: (spares + 1) * log2((1024 - p) / 1024)
zero_P = lambda m, spares: (spares + 1) * (log2(2**64 - m * ((2**64 - 1) // m)) - 64)
for name, m in (("Serac", P), ("Frazil", 60392640 * q + 1)):
    both = add(Qh + 25 + zero_p(32), Qh + 13 + zero_P(m, 16))
    ok += [both < -124, not Qh + 25 + zero_p(31) < -124, not Qh + 13 + zero_P(m, 15) < -124]
    print("spares run out, P of %s: %.1f for a value modulo p, %.1f modulo P; at 2^128 digests of 2^25 and 2^13 values %.1f and %.1f, together %.2f; control, one spare less: %.1f and %.1f"
          % (name, zero_p(32), zero_P(m, 16), Qh + 25 + zero_p(32), Qh + 13 + zero_P(m, 16), both, Qh + 25 + zero_p(31), Qh + 13 + zero_P(m, 15)))
print("all checks hold:", all(ok))
sys.exit(0 if all(ok) else 1)
