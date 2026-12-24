"""Keys with fixed ties whose draws serve several signers of a set, beside the bound for simple sharings (proofs/lower-bounds/few-vectors.md, section 3).

Run: python3 call_price_shared_draws.py   (under a minute)
The key is that of proofs/glaze-group-keys.md, section 2, in the linear Gaussian model, with one change: draws of up to g0 members serve several signers,
for each g0 up to the size h of a group with a seed. The factor is the variance of a rest of T signers, at a budget of at most 1.
1. 17 of 25 on groups of three and of six. The bound for simple sharings is read from call_price_vectors.out. 2. Whole matrices at small sizes with g0 over 3:
the variance that the key keeps against each coalition, which sees the key less the rests of each set of T or more, and the largest rest.
"""
import re
from pathlib import Path

from scipy.linalg import null_space

from _group_keys import *

bound = {int(n): float(v) for n, v in re.findall(r"simple class, (\d+) seeds: \S+ (\S+)", (Path(__file__).parent / "call_price_vectors.out").read_text())}
ok, factor = True, {}
print("1. 17 of 25, h | seeds at a party | the bound for simple sharings | the factor at g0 = 1 to h | the largest budget")
for h in (3, 6):
    keys = [Key(17, 25, h, g0) for g0 in range(1, h + 1)]
    seeds, factor[h] = keys[0].counts()[0], [k.variance(17) for k in keys]
    ok = ok and max(k.budget() for k in keys) <= 1
    print("  %d | %s | %.3f | %s | %.4f" % (h, f"{seeds:,}", bound[seeds], ", ".join("%.3f" % x for x in factor[h]), max(k.budget() for k in keys)))
under = [g0 for g0, x in enumerate(factor[6], start=1) if x < bound[42504]]
print("  on groups of six the factor lies under the bound at g0 =", under, "; control, g0 = 1 is a simple sharing and lies under it:", 1 in under)
ok = ok and under and 1 not in under


def whole(t, n, h, g0, spoil=0):
    key = Key(t, n, h, g0)
    copies = [(z, x) for a in range(1, key.m + 1) for z in combinations(range(n), a) for x in windows(z, h)]
    place, variance = {c: k for k, c in enumerate(copies)}, np.array([float(key.alpha[len(z)]) for z, _ in copies])

    def vector(weights):
        v = np.zeros(len(copies))
        for c, w in weights.items():
            v[place[c]] = w
        return v

    weights = {a: dict(key.weights(a)) for a in range(t, n + 1)}
    weights[t][g0, 2] *= 1 - spoil  # the weight of the largest shared draws, where two signers read them
    total = vector({((i,), (i,)): 1 / key.m for i in range(n)})
    rests = {(i, s): vector(key.rest(i, s, weights[a])) for a in weights for s in combinations(range(n), a) for i in s}
    looks = np.array([total - sum(rests[i, s] for i in s) for a in weights for s in combinations(range(n), a)])
    least = 1e9
    for j in combinations(range(n), t - 1):
        hidden = [k for k, (_, x) in enumerate(copies) if not set(x) & set(j)]
        free = null_space(looks[:, hidden], 1e-11)  # the moves of hidden draws that no look shows, found on the weights alone
        along = free.T @ total[hidden]
        least = min(least, along @ np.linalg.solve(free.T @ (free / variance[hidden, None]), along) if free.size else 0.0)
    return least, max(r @ (r * variance) for (_, s), r in rests.items() if len(s) == t), key


print("2. T of N, h, g0 | hidden variance; one over the budget | largest rest; model | control, one shared weight lower by 10^-4 of itself: hidden variance")
for t, n, h, g0 in ((5, 8, 4, 4), (5, 9, 4, 4), (5, 9, 5, 5), (4, 9, 5, 5), (5, 10, 6, 6)):
    (least, top, k), spoilt = whole(t, n, h, g0), whole(t, n, h, g0, Fr(1, 10 ** 4))[0]
    ok = ok and abs(least * k.budget() - 1) < 1e-9 and abs(top - k.variance(t)) < 1e-9 and spoilt < 1e-6
    print("  %d of %d, %d, %d | %.5f; %.5f | %.4f; %.4f | %.2f" % (t, n, h, g0, least, 1 / k.budget(), top, k.variance(t), spoilt))
print("all checks and controls hold" if ok else "FAILED")
