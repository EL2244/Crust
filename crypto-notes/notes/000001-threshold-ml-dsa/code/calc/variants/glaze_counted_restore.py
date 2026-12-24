#!/usr/bin/env python3
"""What restored marks do to the key of proofs/glaze-counted.md (section 8): the budget (2') after a restore of one party, and the deviation that the key keeps after further lives of all marks.
Run: python3 glaze_counted_restore.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

T - 1 parties are corrupt, and m = N - T + 1 are honest. A set signs again only if each of its honest members has lost its mark. So j restored parties renew the sets whose honest members
all lie among them, C(j, t) C(T - 1, T - t) sets with t honest members, and each adds its term of Pi_0 once more. One party renews one set, the one where it is the only honest signer.
The bound reads (2'): a coefficient of the key keeps a deviation of at least (copies + releases)^(-1/2), in units of rho. Whole matrices give the deviation in the linear model on normal values:
the coalition gets all copies of sets that hold one of its members, as in Game 2, and each set shows the key less its honest rests, at the precision of a full ledger at one root.
They are printed for the ledger alone, which is all that releases show (Lemma B1 (b)), and with the two slots of (2'), which serve the proof.
Where copies serve larger sets than the groups (rows 174, 175, 183 and 184), a real coalition lacks some of these copies, so it learns less there.
"""
from itertools import combinations

import _set_counts_rows as counts
from _glaze_counted import *

LIVES = (2, 4, 16, 256)
stored = lambda name: open(os.path.join(HERE, name)).read().split("\n")


def renewed(r, j):
    """What j restored honest parties add to (2') in each part, times rho^2."""
    key = r.keys[0]
    total, tp = key.leak()
    part = sum(comb(j, t) * comb(r.t - 1, r.t - t) * (1 - x) ** 2 / t for t, x in enumerate(tp, start=1))
    return [x * part / total for x in releases(r)]


@functools.cache
def looks(t, n, h, a, many):
    """The hidden copies, the key as a form on them and on the noise of the parts, and for each set of honest signers the key less their rests, with its number of sets over t."""
    key = sc.Counted(t, n, h, " ".join("1" * len(a)), a, many)
    m, w = key.m, key.weights(t)
    place = {p: i for i, p in enumerate((z, x) for g in key.alpha for z in combinations(range(m), g) for x in sc.windows(z, h))}
    s = np.array([len(z) == 1 for z, _ in place] + [m]) / m
    honest = [y for g in range(1, min(m, t) + 1) for y in combinations(range(m), g)]
    rows = np.tile(s, (len(honest), 1))
    for row, y in zip(rows, honest):
        for i in y:
            for p, x in key.rest(i, y + tuple(range(m, m + t - len(y))), w).items():
                if p in place:
                    row[place[p]] -= float(x)
    return [len(z) for z, _ in place], s, rows, np.array([comb(t - 1, t - len(y)) / len(y) for y in honest])


def kept(key, rho, unit, lives, lone=0):
    """The deviation of a coefficient over rho, if each set shows lives times its count, and the set of honest party 0 alone lone times more. One count has the precision unit."""
    sizes, s, rows, weight = looks(key.t, key.n, key.h, key.a, key.many)
    times = np.full(len(rows), float(lives))
    times[0] += lone
    prior = np.diag(1 / np.array([float(key.alpha[z]) for z in sizes] + [sc.W * key.m / rho ** 2]))
    return sqrt(s @ np.linalg.solve(prior + (rows.T * (unit * times * weight)) @ rows, s))


def whole(r, lives, lone=0, slots=True):
    part = 1 if slots else r.ledger / (r.ledger + LANES * peak(r.fmt) / ETA)
    return min(kept(k, w / 1000, float(part * x / k.leak()[0]), lives, lone) for k, w, x in zip(r.keys, r.rho, releases(r)))


bound = lambda r, lives: min(float(a + b) ** -0.5 for a, b in zip(copies(r), releases(r, lives)))

if __name__ == "__main__":
    ok, over, rooms = True, {}, []
    print("1. row | room in (2'), by part | one restored party adds | restores of one party that the room bears | two and three restored parties add, in the worse part"
          " | on whole matrices, the variance over rho^2 with all marks kept and after one restore: ledgers alone | with slots")
    for r in ROWS:
        room, one = [1 - a - b for a, b in zip(copies(r), releases(r))], renewed(r, 1)
        bears, j = min(x // y for x, y in zip(room, one)), max(range(2), key=lambda i: one[i] / room[i])
        over.update({r.no: (one[j], room[j])} if bears == 0 else {})
        rooms += room
        ok = ok and min(room) >= 0 and whole(r, 1) >= bound(r, 1) >= 1
        print("%d %s | %.5f; %.5f | %.5f; %.5f | %d | %.4f; %.4f | %.4f; %.4f | %.4f; %.4f" % (r.no, r.name, *room, *one, bears, max(renewed(r, 2)), max(renewed(r, 3)), *(whole(r, 1, x, y) ** 2 for y in (False, True) for x in (0, 1))))
    print("   One restore passes the room on rows %s. In the part that it passes by most, it adds %s, over a room of %s. On all rows and parts the room is %.5f to %.5f." % (
        ", ".join(map(str, over)), *(", ".join("%.5f" % x[i] for x in over.values()) for i in (0, 1)), min(rooms), max(rooms)))
    print("2. row | the deviation over rho after %s lives of all marks, in the worse part: the bound from (2') | on whole matrices: ledgers alone | with slots" % ", ".join(map(str, LIVES)))
    for r in ROWS:
        ok = ok and all(whole(r, x, 0, False) >= whole(r, x) >= bound(r, x) for x in LIVES)
        print("%d | %s | %s | %s" % (r.no, ", ".join("%.2f" % bound(r, x) for x in LIVES), *(", ".join("%.2f" % whole(r, x, 0, y) for x in LIVES) for y in (False, True))))
    print("3. Controls")
    two = {int(x.split()[1]): float(x.split(" | ")[4]) for x in stored("glaze_counted_rows.out")[1:15]}
    again = {r.no: float(max(a + b + c for a, b, c in zip(copies(r), releases(r), renewed(r, r.m)))) for r in ROWS}
    good = all(abs(again[n] - two[n]) < 6e-4 for n in again) and all(whole(r, 2, 0, False) < 1 and whole(r, 1e9) < 0.01 for r in ROWS)
    print("   all honest parties restored give the second life of glaze_counted_rows.out, %.3f to %.3f, and two lives leave under rho on whole matrices, and no count under 0.01 rho: %s" % (min(again.values()), max(again.values()), "holds" if good else "MISSED"))
    e = counts.ROWS[3]
    j = max(range(2), key=lambda i: counts.budget(e)[i][1])
    mine = ", ".join("%.2f" % kept(e.key, e.line.row.widths[j] / 1000, float(counts.budget(e)[j][1] / e.key.leak()[0]), x) for x in LIVES)
    theirs = next(x for x in stored("set_counts_key.out") if x.startswith("3. Row 4")).split(": ")[1]
    print("   whole matrices with slots on row 4 of glaze-set-counts.md give %s, and set_counts_key.out has %s: %s" % (mine, theirs, "holds" if mine == theirs else "MISSED"))
    print("all checks and controls hold" if ok and good and mine == theirs else "A CHECK OR A CONTROL FAILS")
