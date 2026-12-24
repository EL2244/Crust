"""The seedless stateless signer, on messages (proofs/stateless-dealing.md, Tables A to C).

Run:  python3 stateless_dealing_inputs.py   (about six minutes)

Seven parties, two corrupt, three dealers for a slot. The code runs on two coefficients and a field of degree 2, and at full size in stateless_dealing_full.py. It plays moves of a lying
coordinator beside two cheaters. A row passes if none of its plays works under all rules and one works with the rules of the row dropped, and its line gives both counts. Then come the drops
for which no play was found, and a count. The tests of the base that no row names stay in all plays.
Real: dealings, tests, tags, cookies and the circuit modulo q, with SHAKE for streams and hashes. Ideal: the dealer of the keys. The matrix is one element of
Z_q[X]/(X^2 + 1), a challenge is one of 600 such elements, the signer takes one label for each coefficient, and a signature is judged by the steps of FIPS 204 at this size.
A key of two coefficients has 81 values, so no play tries keys. A play on the key solves for s1 from what the cheaters saw, or takes the short one of at most 128 solutions, and the judge
compares the result with the true s1. To save runs, messages are picked in the clear by their verdict. Some plays plant zeros of zeta or honest values just under q, and counted runs no party.
"""
import sys

from _dealing_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def calm(form, forget=0, code=ONE):
    def run(n):
        n.code = code
        m = n.born(form).approve(b"m")
        sig = sign(n, m)[0]
        return n.valid(m, sig) and (not forget or sig == sign(n, m, forget=forget)[0]) and not n.refused
    return run


def edges(n):
    """A nonce value of zero, and honest values of slots just under q."""
    n.zero, n.high = (0,), (0, 1)
    m = n.born("rounded").approve(b"m")
    sig, a, runs = sign(n, m)
    return a > 0 and n.valid(m, sig) and np.array_equal(runs[-1].z, n.clear(m, a)["z"]) and not n.refused


def two(f, *a): return [lambda n: f(n, *a)] * 2


K, S2 = "the key", "a second signature"
TABLE = [("seed dealt", "A: the seed comes from the dealer: " + K, two(retake)), ("seed apart", "it is apart from the pair keys: " + K, two(seeds, "pair")), ("digest seed", "the digest covers it: " + K, two(seeds, "wiped"))]
TABLE += [("zeta " + k, "labels read %s: %s" % (k, K), two(twice, k)) for k in ("ver", "mu")]
TABLE += [("zeta attempt", "labels read the attempt: no signature comes", two(never)),
          ("V ver", "the history reads ver: " + K, two(versions)),
          ("dealers", "B: dealers are formed: " + K, two(lists)), ("value V", "a value reads the history: " + K, two(same, "V")), ("value place", "and the place: " + K, two(same, "place")),
          ("slot V", "values and streams of later slots read the history: " + K, two(redeal)),
          ("place whole", "one place for each slot of a dealing: " + K, two(exact, "place")), ("bit role", "a role for the zero of the test: two bits of each honest value", two(roles)),
          ("entry Z", "the header covers this zero: " + K, two(nonbit, "late")), ("U gamma header", "the challenge reads the header: " + K, two(nonbit, "late")),
          ("U own gamma", "it reads no other header: " + K, two(unmasked, "joint")), ("U theta", "the weights read all headers: " + K, two(nonbit, "theta")), ("U from one", "the first power is gamma: " + K, two(nonbit, "first")),
          ("U mask", "the zero of the test: " + K + ", by the size of this toy", two(unmasked, "bare")), ("U fits", "the degree of the test: " + K, two(nonbit, "bend")), ("U zero", "its value at 0: " + K, two(nonbit, "none")),
          ("T bits", "the degree of the bits: " + K, two(offcode)), ("below q", "honest values below q, in the clear: a value under a slot", two(counted)),
          ("residue bits", "the residue is formed from the bits: " + K, two(nonbit, "apart")), ("reduce all", "the reduction reaches (f + 1) q: " + K, two(ones)),
          ("masks late", "masks follow their values: " + K, two(flips)),
          ("one slot", "C: one slot for one value: " + K, two(exact, "one")), ("psi slot", "psi opens under its slot: " + K, two(exact, "bare")),
          ("range", "the range of D: " + K, two(lifted)), ("thresholds", "thresholds for v - R: the response of a failed attempt", two(turned)),
          ("check 1, slot late", "check 1, with late slots: " + K, two(timing)), ("check 2", "check 2: " + K, two(digits_)), ("E fits", "E fits: " + K, two(bent)), ("check 3", "check 3: psi", two(arcs)),
          ("check 4", "check 4: " + S2, two(verdicts, "fail")), ("check 4", "check 4: the response of a failed attempt", two(verdicts, "pass")), ("hints", "the count of hints: the same", two(verdicts, "hints"))]
IDLE = [("zeta kid", "the record in labels", two(twice, "kid")),
        ("check 1", "check 1 alone", two(timing)), ("slot late", "late slots alone", two(timing) + two(bent) + [redeal]), ("b0", "the bit for a zero", two(verdicts, "zero"))]

if __name__ == "__main__":
    controls(check, TABLE, IDLE, [calm("rounded"), calm("rounded", 0.02), edges, calm("rounded", 0, TWO)], World)
    got, bits = equations(World()), 23 * 9 * (1280 // 25)
    check("a count: with no zero the test of bits gives f e equations modulo q on the bits of an honest dealer, %d on 23 bits here, so %d on %d bits or more at 25 parties" % (got, 8 * 8, bits), got == F * 2)
    print("rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    sys.exit(bool(bad))
