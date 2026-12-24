"""The room of a carry at the hard sizes of mask and phases (proofs/engine-carries.md, Lemma 1), at PE's constants of 72 bits and at M2's of 44 bits.
Run: python3 engine_carries_fit.py   (seconds). It reads the constants of pooled_engine_figures.py.
Control: a modulus of 190 bits leaves a carry no room."""
import sys
import mpmath as mp
import pooled_engine_figures as G

mp.mp.prec = 300

good, n, L2, two = True, G.n, G.L2, mp.mpf(2)


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


print("The small sum of a carry at the hard sizes of mask and phases, in cells, with the error of fractions in 64 bits")


def small(c, t):
    D = mp.fprod(c["p"][:c["drop"]])
    beta = (1 + mp.mpf(c["d"])) * c["rows"] * n * ((mp.mpf(c["sig"]) * c["P"]) ** 2 + D**2 / 12)
    return t * G.top(c["pm"]) + (t * t + t) * beta


for name, c, ts in (("72 bits", G.NEW, (2, 5, 7, 13, 17)), ("44 bits", G.OLD, (128,))):
    for t in ts:
        x = t * small(c, t) / mp.fprod(c["p"]) + t * t * two**-60
        check("%s, %d parties: within 2^%.1f, under 2^-20" % (name, t, L2(x)), x < two**-20)
need = L2(4 * 17 * small(G.NEW, 17))
left = L2(mp.fprod(G.NEW["p"])) - 28      # Lemma 2(d) of proofs/moulin-unaided-engine.md asks for primes above 2^28
check("carries save no prime at 72 bits: Lemma 1 asks for a modulus of %.1f bits at 17 parties, and the modulus less a prime above 2^28 has under %.1f" % (need, left), left < need)
check("control: a modulus of 190 bits leaves no room at 17 parties", 17 * small(G.NEW, 17) / two**190 > 0.5)
print("ok" if good else "FAIL")
sys.exit(0 if good else 1)
