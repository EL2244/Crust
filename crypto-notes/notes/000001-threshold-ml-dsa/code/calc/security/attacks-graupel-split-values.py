"""Graupel: if the input of the lock's pad does not fix v', split replies to R2 give the lock secret of the top digit, and a false top digit then opens rejected attempts.

Run: python3 attacks-graupel-split-values.py   (about a minute)
Parties: those of _graupel.py at full size, at 2 of 5. Signers 1, 2 and 3 are honest, and 5 is corrupt.
Rule: the input of a pad determines the value under it. For the lock, view3 names the list of v', and LockHash names the
second halves of the products, which depend on v'. The play drops both, and each alone is a control. The flags also reach
the pad of z and the draws of R3, which take no part in the gain.
Move: beside the corrupt share, the honest shares are 3, -3 and 1 times a phase, plus known values. With 3 x = 10 - k P,
3 y1 = k and 2 y = k modulo P, the three get v less (x + y1 P) P^2, (x + y P) P^2 and y P^3. Here x is 516 or -253,
whichever leaves the top digit alone, so that 2 and 3 share a matrix B'. If both top digits pass, the sum of the locks is
10 (B - B') g0 / P^2, which seldom wraps. Least squares on the coordinates of the corrupt signer gives g0.
The harm lasts: under all rules one false top digit for all signers then moves the window.
"""
from _graupel import *

deal, S, HONEST, WEIGHT, COUNT = Deal(2, 5, "split values"), [1, 2, 3, 5], [1, 2, 3], {1: 3, 2: -3, 3: 1}, 256
R, loaded = deal.ring, deal.loaded
rns_of = lambda x: np.array([x % p for p in QS[:6]]).reshape(6, 1, 1)


def opened(parties, co, J):
    return co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(J, b"", b"m"), b"", b"m"))))


def equations(drop, attempts):
    """For each attempt whose sum is small on the corrupt signer's coordinates: the rows and the values."""
    parties, co, rows, values = {i: deal.party(i, drop=drop) for i in S}, Coordinator(deal.group), [], []
    mine = parties[5]
    for n in range(attempts):
        if n % 14 == 0:
            prepare(co, parties, 2)
        j = n % 14
        v = opened(parties, co, [j])
        if not v:
            each(parties, "R3", b"")
            continue
        x = 10 * pow(3, -1, P) % P
        x -= P * (x > v[j] // P**2 % P)
        k = (10 - 3 * x) // P
        y1, y = k * pow(3, -1, P) % P, k * pow(2, -1, P) % P
        given = {1: (v[j] - (x + y1 * P) * P**2) % P4, 2: (v[j] - (x + y * P) * P**2) % P4, 3: (v[j] - y * P**3) % P4}
        A, total, top = mine.b["att"][j], np.zeros(COUNT), {}
        for i in HONEST:
            listed = co.values({j: given[i]})
            total += co.parts(j, parties[i].R3(listed))[0]
            cts, halves = EXACT.products(loaded, mine.b["block"][j // 7], j % 7, A["cv"], A["hv"], given[i])
            B = EXACT.matrices(co.bid, j, A["tilde"], given[i], 4)
            top[i] = lock_rows(B[0], 60, COUNT)
            of_mine = lagrange(i, S) * i * pow(5, -1, Q) % Q  # the share of i is (1 - i/5) ok + (i/5) times the corrupt share
            known = [R.co((R.mul(R.mul(c1, mine.ok), rns_of(of_mine)) + R.mul(c0, rns_of((i == 1) - WEIGHT[i]))) % MODS) for c0, c1 in cts]
            total -= (crt(lock_map(R, known, B, COUNT)) * LOCK_MOD / Q).astype(np.float64)
            view3 = Hash("view-values", co.view2, bytes([j]), *([] if "view values" in drop else [listed]))
            src = A["hv"] if "lock halves" in drop else Hash("lock-ciphertexts", A["hv"], *halves)
            total += mine.pad("pad-lock", view3, j, src, LOCK_MOD, COUNT, [i])
        mine.R3(co.values(v))
        own = (total[192:] + 1024) % LOCK_MOD - 1024
        if np.std(own) < 400:
            rows.append((top[1] - top[2])[192:] * 10 * LOCK_MOD / P**2)
            values.append(own)
        if len(rows) == 16:
            return n + 1, np.vstack(rows), np.concatenate(values)
    return attempts, rows, values


for drop in ([], ["view values"], ["lock halves"]):
    n, rows, _ = equations(drop, 14)
    report("control", f"dropped {drop or 'nothing'}: {len(rows)} of {n} attempts give equations", len(rows))
DROP = ["view values", "lock halves"]
n, rows, values = equations(DROP, 84)
g0 = np.rint(np.linalg.lstsq(rows, values)[0]).astype(np.int64)
report("play", f"dropped {DROP}: 16 of {n} attempts give {len(values)} equations, and all 960 values of g0", (g0 == deal.secret["g"][0]).all())

for kind, text, guess, turn in (("play", "g0 as found", g0, 384), ("control", "another secret", np.roll(g0, 1), 384), ("control", "g0 as found", g0, 0)):
    parties, co = {i: deal.party(i, source=Source(f"later {i}")) for i in S}, Coordinator(deal.group)
    prepare(co, parties, 2)
    v = opened(parties, co, range(14))
    turned = {j: (x - turn * P**3) % P4 for j, x in v.items()}
    true, sent, read = truth(deal, co, parties, v), each(parties, "R3", co.values(turned)), [0, 0]
    for j in v:
        lock, z = co.sums(j, sent)
        term = lock_rows(EXACT.matrices(co.bid, j, co.picked[j][2], turned[j], 4)[0], 60, COUNT) @ guess * turn % P
        read[true[j][1]] += bool((co.unmask(j, z, decode(lock - np.rint(term * LOCK_MOD / P).astype(np.int64), 4)) == true[j][0]).all())
    passed = sum(t[1] for t in true.values())
    report(kind, f"all rules, the top digit turned by {turn}, less its term under {text}: {read[1]} of {passed} accepted and "
           f"{read[0]} of {len(v) - passed} rejected responses are read", read[0])
