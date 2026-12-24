"""Bytes of the three forms of Pingo (specs/pingo.md, section 13), in the session model of pingo_costs.py.

Run: python3 shared_late_costs.py   (under a minute)
Rounds count from the message on. As in that model, spare commitments wait for the repeats of failed blocks.
Control: the model returns the printed rows of the plain form, and the added shares of shared_copies_costs.out for the bound form.
"""
import _pingo as model
from _adaptive import F, NEW, OLD, ROWS
from _pingo import at_rounds, other, schedules

plain, pool = model.prices, model.pool_bytes


def bound(signers, f, active, n, K, load=None):
    """Gates from all at Reveal with their sum at Score, passes from all at Prove, and the own salt at Answer."""
    up, down, few = plain(signers, f, active, n, K, load)
    share = load or active / signers
    toward = share * (active - 1) + (1 - share) * active
    up = [up[0], up[1] + 0.032 * toward, up[2] + 0.032 * (toward - (1 - share) * (f + 1))]
    down = [down[0], down[1] + share * 0.032 + (1 - share) * 0.004, down[2] + share * 0.032]
    return up, down, few


def echoed(signers, *a, **k):
    """A tag for each other signer, their sum back, and one round."""
    up, down, rounds = pool(signers, *a, **k)
    return up + 32 * (signers - 1), down + 32, rounds + 1


def price(t, a, row, form):
    model.ENTRIES, model.prices, model.pool_bytes = ((OLD, plain, pool), (OLD, bound, pool), (NEW, bound, echoed))[form - 1]
    passes = model.HINTS(row[4]) * model.z_rate(model.PS, row[3]) - model._fit.MARGIN
    points = schedules(t, F[t], a, row[1], passes, row[2])
    return at_rounds(points, 5), other(points, 5, 3), sum(model.proof_bytes(t, F[t], a))


print("Row | kB sent; received per signer and signature at five rounds, with spare commitments ready: forms 1, 2, 3 | form 3 over form 2 | over form 1 | bytes added to a proof")
PRINTED = {"5 5 3": (9.5, 1.4), "7 10 4": (13.7, 1.4), "9 13 7": (17.7, 2.5), "13 19 13": (26.1, 3.7), "17 25 17": (35.7, 3.6)}
for name, row in ROWS.items():
    kind, cell = name.split(" ", 1)
    if kind == "ramp":
        t, n, a = map(int, cell.split())
        x, y, z = (price(t, a, row, form) for form in (1, 2, 3))
        more = lambda u, v: f"+{100 * (u[0] / v[0] - 1):.1f}%; +{100 * (u[1] / v[1] - 1):.1f}%"
        print(f"   {t} of {n}, {a} active | {x[0]:.1f}; {x[1]:.1f}, {y[0]:.1f}; {y[1]:.1f}, {z[0]:.1f}; {z[1]:.1f} | {more(z, y)} | {more(z, x)} | {z[2] - y[2]}")
        assert cell not in PRINTED or (abs(x[0] - PRINTED[cell][0]) < 0.06 and abs(100 * (y[0] / x[0] - 1) - PRINTED[cell][1]) < 0.06)
        assert z[0] < 1.03 * y[0] and z[1] < 1.03 * y[1]
