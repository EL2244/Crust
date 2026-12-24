"""The stateless signer on the Gyre circuit at full size (proofs/stateless.md, Tables A to C).

Run:  python3 stateless_gyre_full.py   (about five minutes)

The parties of stateless_gyre_inputs.py sign at N = 4 and N = 7 with all products of an attempt and checks in a field of degree 16. A stock verifier judges.
"""
import sys

from _stateless_gyre_ends import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def lax(sig):
    """A decoder of hints that does not test the unused bytes."""
    h, used = sig[-61:], sig[-1]
    return sig[:-61] + h[:used] + bytes(55 - used) + h[55:]


n, runs = World(0, full=True).born(C=(1,), yes=()), []
count = lambda p: sum(sum(shape(p, L)[:2]) for L in LEVELS)
check("products of an attempt at N = 4 and 7: %d and %d" % (count(n.p), count(Size(True, 21))), (count(n.p), count(Size(True, 21))) == (113999, 121685))
for k in range(3):
    ctx, msg = b"context"[:3 * k], b"message %d" % k
    [x.approve(n.key["kd"], ctx, msg) for x in n.P.values()]
    runs.append((*sign(n, msg, ctx, me=2)[:2], ctx, msg))
check("N = 4: the stock verifier accepts %d of 3 signatures, after %d attempts" % (sum(n.signed(m, s, c) for s, _, c, m in runs), sum(a + 1 for _, a, _, _ in runs)), all(n.signed(m, s, c) for s, _, c, m in runs))
check("control: it accepts %d of them on another message" % sum(n.signed(m + b"!", s, c) for s, _, c, m in runs), not any(n.signed(m + b"!", s, c) for s, _, c, m in runs))
sig, a, ctx, msg = min(runs, key=lambda x: x[1])
for how, k in (("false", 6), ("silent", None)):
    [x.restart() for x in n.P.values()]
    n.evil, lead = cheat(how, k), Lead(n, me=2)
    same = lead.run(msg, ctx=ctx)[msg][0] == sig
    check("after a restart of all, beside a %s party: the same signature, named %s" % (how, sorted(lead.named)), same and lead.named == ({1} if k else set()))
other = sig[:-7] + b"\x01" + sig[-6:]
check("a second form of this signature: the stock verifier refuses it, and a decoder that skips unused bytes gives another seed",
      sig[-1] < 55 and not n.signed(msg, other, ctx) and n.signed(msg, lax(other), ctx) and G("seed", other) != G("seed", sig))
n = World(1, drop=["offset"], full=True).born(C=(1,))
check("control: with m + 288 in place of m + 511 no valid signature comes", sign(n, me=2)[0] is None)
n = World(3, full=True).born(7, 2)
sig, a, _ = sign(n)
check("N = 7: the stock verifier accepts the signature of attempt %d" % a, n.signed(M, sig))
sys.exit(bool(bad))
