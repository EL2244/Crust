"""The smoothed rounding and the secret rounding as messages between parties, with the tests of their tables of inputs, for OpenSSL's ML-DSA-65 verifier.

Run: python3 smoothed_inputs_toy.py
Each play fails under all rules and works with the rule of its row dropped, or it stands among those for which no play was found.
"""
import sys

from _rounding_engine import engine, masked, opened, seeds
from _rounding_plays import burnt, layer
from _rounding_three import *

done = []


def check(name, ok):
    done.append(bool(ok))
    print("ok  " if ok else "FAIL", name, flush=True)


def signs(N, T, f, form_, own=False, makers=None, **more):
    def play(net):
        w = World(net, describe(N, T, f, form_, L=40, **more), [N], seeds=seeds(net) if own else None)
        said = {j: p.report(kid=w.kid) for j, p in w.p.items()}
        return Reader(net, "r").publish(d=w.d, pk=w.rec["pk"], reports=said) and w.sign(range(N - T + 1, N + 1), b"hello", 2, **(dict(makers=makers) if makers else {}))[0] and not net.refused
    return play


def trio(form_): return lambda net: all(Three(net, form_, (3,), L=40).sign(roles, b"hello") for roles in ((1, 2, 3), (3, 1, 2))) and not net.refused


honest = [signs(5, 3, 2, "ideal"), signs(5, 4, 2, "ideal", degree=3), signs(3, 3, 2, "ideal"), signs(5, 3, 2, "ideal", lent=True), signs(5, 3, 2, "coarse", True), signs(4, 2, 1, "coarse", code=(1, 1)), signs(5, 3, 2, "coarse", code=(1, 1, 2, 2)),
          signs(4, 3, 1, "coarse", lasting=True), signs(4, 2, 1, "coarse", makers=[2, 3, 4], few=3), signs(5, 2, 1, "ideal", makers=[2, 4, 5], few=3, apart=True), signs(4, 2, 1, "fine"), signs(4, 2, 1, "fine", code=(1, 1)), signs(5, 3, 1, "packed"), lambda net: masked(net, (3, 4)), opened] + [trio(x) for x in ("pairs", "own", "pairs fine", "own fine")]
parts = layer(), engine(), three()
controls(check, sum((p[0] for p in parts), ()), sum((p[1] for p in parts), ()), honest)
check("limit: one false counter in a Hello ends the key in one batch", burnt(Net(0)))
print(f"{sum(done)} of {len(done)} checks hold")
sys.exit(0 if all(done) else 1)
