"""The lattice commitment of unaided Moulin, on messages (proofs/moulin-unaided.md, the appendix with Table B, and part B of Table C).

Run:  python3 lattice_commit_inputs.py   (about a minute)

Real: matrices of 7 by 142 modulo 1,048,573, commitments, echoes, digests, tosses, the three steps of Reveal over F_{P^3}, and the verifier of the package cryptography.
Ideal: the task with round 0 (who takes part, who commits, sid and the stored seed come as trusted values, and no play changes them), pair keys, and the engine,
whose rows hold the late seed and the masked public vector by coefficient. Key generation is the two calls on these rows with the range test of C10.
It has no test bits, share conversion, storing or last echo. SHAKE256 and SHA-256 stand for the hashes of the protocol.
A digit is read from the two low bits of its word. Plays use linear algebra over the ring and no lattice reduction.
In brackets a line names the tests that refused under all rules, and then those that refused with the rule dropped.
"""
import os
import re
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _lattice_commit_plays import *

bad, nets, SEED = [], [], flow(64, "stored seed")


def make(seed, drop=()):
    nets.append(World(seed, drop))
    return nets[-1]


def check(name, holds):
    """Each play of a row must work, but in the row of ten plays, where one works with chance 0.81."""
    holds = holds and all(a == b or b == "10" for a, b in re.findall(r"(\d+) of (\d+), and", name))
    by = [", ".join(sorted({r for n in nets if bool(n.drop) == gone for _, _, r in n.refused})) for gone in (False, True)]
    told = " [%s%s]" % (by[0] or "no test", "; dropped: " + by[1] if by[1] else "") if nets else ""
    nets.clear()
    print(("ok   " if holds else "FAIL ") + name + told, flush=True)
    bad.extend([] if holds else [name])


both = lambda how: [steer(how), steer(how, SEED)]
twice = lambda how: [keygen(how)] * 2
B = (("own matrix is formed", "each party forms its own matrix: a chosen total", both("zero")), ("own matrix is formed", "the same: a forgery", twice("zero")),
     ("matrices of others are formed", "it forms those of the others: a chosen total", both("gadget")), ("matrices of others are formed", "the same: a forgery", twice("gadget")),
     ("number in the matrix", "a matrix reads the number of its party: a chosen total", both("mirror")), ("number in the matrix", "the same: a forgery", [keygen("mirror")] * 10),
     ("all of rnd is drawn", "rnd has 142 polynomials, and not 6: a chosen total", both("short")), ("all of rnd is drawn", "the same: a forgery", twice("short")),
     ("own stream", "each rnd has its stream: a piece shows before it opens", [early] * 2), ("own stream", "the same: a forgery", twice("seen")),
     ("rnd is binary", "rnd is binary: a chosen total", both("wide")), ("rnd is binary", "the same: a forgery", twice("wide")),
     ("digits below 4, digits in the ring", "both bounds on digits, in words of three bytes: a chosen total", both("wrap")), ("digits below 4, digits in the ring", "the same: a forgery", twice("wrap")),
     ("last row", "the last row: a chosen total", both("any")), ("last row", "the same: a forgery", twice("any")),
     ("own entry", "the own entries stand: a chosen total", both("own")), ("echo", "tags of the echo: two honest parties take two totals", [split] * 2),
     ("check", "the check shares add up to zero: a forgery", twice("none")))
IDLE = (("digits below 4", "the bound 4 on digits alone", [steer("wrap"), keygen("wrap")]), ("digits in the ring", "the bound of the ring alone", [steer("wrap"), keygen("wrap")]),
        ("first six rows", "the first six rows", [steer("one row"), keygen("one row")]),
        ("form of the string", "the form of the string", twice("tail")))
FORMS = dict(copy=lambda x: x, complement=lambda x: 2**512 - 1 - x, rotation=lambda x: 4 * x % 2**512 + 3 - (x >> 510))

if __name__ == "__main__":
    controls(check, B, IDLE, [tosses((1, 2, 3), [1, 2, 3], [1, 2, 3, 4], None), tosses((1, 2, 4, 5), [1, 2, 4, 5], [1, 2, 3], SEED), tosses((1, 2, 129, 130, 131), [129, 130, 131], [4], SEED),
                              keygen(None), keygen(None), keygen(None)], make)
    for how, f in FORMS.items():
        out = [crossed(make(i), how) for i in range(3)]
        check("under all rules, the %s of an entry from another run opens at the same number: %d of 3" % (how, sum(map(bool, out))),
              all(x and (x[0], x[1]) == ((x[2] + f(x[3])) % 2**512, (f(x[2]) + x[3]) % 2**512) for x in out))
        if how == "copy":
            check("so two crossed runs of toss 2 end on one total, which differs from run to run: 3 of 3", all(x and x[0] == x[1] for x in out) and len({x[0] for x in out if x}) == 3)
        out = [crossed(make(i), how, 1) for i in range(3)]
        check("control, the %s at another number opens: %d of 3" % (how, sum(map(bool, out))), not any(out))
    print("     the complement of a check share has three values below P with chance %.2f" % ((2 - 2**44 / P) ** 3))
    print("     rows %d, plays %d, idle rows %d" % (len(B), sum(len(x[2]) for x in B), len(IDLE)))
    sys.exit(bool(bad))
