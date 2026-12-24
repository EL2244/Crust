"""The seedless stateless signer at full size, among seven parties on messages, before a stock verifier (proofs/stateless-dealing.md).

Run:  python3 stateless_dealing_full.py   (about three minutes, 2.3 GB of memory)

The parties are those of stateless_dealing_inputs.py: seven, two of them corrupt, with three dealers for a slot. Keys, slots and windows have the sizes of the text, and the
extension field has degree 8. Dealings, tests, checks, pads, tags and cookies are real, and the dealer of the keys is ideal. The adders differ from those that the text prices.
Last comes the move against labels that omit the number j of the polynomial, which needs a key of several polynomials.
"""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from stateless_dealing_inputs import *

spec = spec_from_file_location("coresvp", Path(__file__).resolve().parent.parent / "margins" / "_coresvp.py")
spec.loader.exec_module(coresvp := module_from_spec(spec))


def gaps(n, r):
    """The number of j for which z_j - z_1 over c is the difference of these polynomials of s1."""
    z, s = r.z.reshape(5, 256), n.key["s1"].reshape(5, 256)
    return int((over((z[1:] - z[0]).ravel(), r.ball()).reshape(4, 256) == (s[1:] - s[0]) % Q).all(1).sum())


def full(form, count):
    n, good, changed, tried, clear, shown = World(0, full=True).born(form), 0, 0, 0, 0, 0
    view = World.clear
    for m in n.pick(lambda n, m: not view(n, m)["ok"] and view(n, m, 1)["ok"], count):      # the first attempt fails and the second passes, to save time
        sig, a, runs = sign(n, m)
        good, changed, tried = good + n.valid(m, sig), changed + n.valid(m + b"!", sig), tried + a + 1
        clear, shown = clear + np.array_equal(runs[-1].z, n.clear(m, a)["z"]), shown + gaps(n, runs[-1])
        r, rej, first = Run(n, m, a), runs[-1].rej, runs[-1].vals[4]
        del runs
        [x.restart() for x in n.P.values()]
    r.rej = rej      # the last attempt once more, on another history
    n.P[2].lie = {(0, "bit", 0): lambda v: 1 - v}
    same = r.end() == sig and not np.array_equal(r.vals[4], first)
    check("%s, full size: the stock verifier accepts %d of %d signatures, after %d attempts, and %d on another message" % (form, good, count, tried, changed), good == count and not changed)
    check("%s: after a restart of all, and a second dealing of a cheater, the same signature" % form, same)
    check("rounded: the response is that of the signer in the clear: %d of %d" % (clear, count), clear == count)
    return shown


under = full("rounded", 2)
n = World(1, ("zeta place",), True).born("rounded")
gone = gaps(n, signed(n))
check("rounded, labels without j: one signature gives s1 up to one polynomial, %d of 4 differences, and two signatures give %d under the rule" % (gone, under), gone == 4 and under == 0)
block = [coresvp.primal(256 * rank, np.log2(Q), [((20 / 3) ** .5, 256 * (6 + rank))])[0] for rank in (1, 5)]
check("t then leaves module LWE of rank 1, at a block size of %d, the least that the method prices, against %d for the whole key" % tuple(block), block[0] == coresvp.MIN_BLOCK)
sys.exit(bool(bad))
