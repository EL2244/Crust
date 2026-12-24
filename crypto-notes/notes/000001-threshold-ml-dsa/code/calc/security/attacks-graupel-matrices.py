"""Graupel, two honest builds that read the lock's matrices B_j in another order give the opening key.

Run: python3 attacks-graupel-matrices.py   (about six minutes on four cores)
Parties: those of _graupel.py under all rules, on rings of 6 and 10 components. Signers 1 and 4 are honest and all others
corrupt, so that the part of signer 4 in the opening key is -1/3. The corrupt signers act as one, and return the true v.
Duty dropped: all signers derive equal public values (specs/graupel.md, section 13). Signer 4 fills B_j column by column.
Move: no pad hashes B_j, so the pads cancel. On an accepted attempt the two messages sum to a third of
sum P^j (B'_j - B_j) u_j modulo Q, for the short phases u_j of the five outputs of Switch at X^0 to X^15.
  1. With 80 coordinates or more for each component, elimination gives all u_j modulo 3.
  2. Q' u_j = Q' g_j eps + sum d e_j - r0_j - r1_j ok, for public digits d and remainders r. So the coefficient of X^15 in
     g_1 u_0 - g_0 u_1 drops the unknown eps. It is linear in g_0, g_1, g_0 ok, g_1 ok and four sums g_1 e_0 - g_0 e_1:
     1,568 unknowns and one equation for each component.
  3. The solutions are the multiples of the true one by elements free of X, and any unit multiple gives ok by division.
With this one pair the count of accepted attempts is 1,567 on each ring. All six pairs of g_0 to g_3 need about 1,200. The
count of signers grows with the ring, and 60 components take 38. These two figures are counted and not run.
Control: a form of the remedy of that section, a hash of the matrices as applied in the input of the lock's pad and draws.
"""
from multiprocessing import Pool

from _graupel_builds import *

MESSAGE, HONEST = b"approved", [1, 4]


class Columns(Build):
    def matrices(self, *inputs):
        return [x.reshape(4, -1, 256).transpose(1, 0, 2) for x in Build.matrices(self, *inputs)]


class Hashing(Party):
    def lock_value(self, j, v):
        value, src = super().lock_value(j, v)
        B = self.build.matrices(self.b["bid"], j, self.b["att"][j]["tilde"], v, len(self.b["S"]))
        return value, Hash("lock-ciphertexts", src, np.array(B).tobytes())


def batch(c, n, other, kind):
    """One batch of two blocks. For each attempt: the rows of step 2, or None."""
    deal, S, builds = DEALS[c], list(range(1, DEALS[c].N + 1)), {1: EXACT, 4: other}
    R, members = deal.ring, [i for i in S if i not in HONEST]
    honest = {i: deal.party(i, source=Source(f"{i}, {n}"), build=b, kind=kind) for i, b in builds.items()}
    corrupt, co, out = crowd(deal, members, f"corrupt, {n}"), Coordinator(deal.group), []
    prepare(co, {**corrupt, **honest}, 2)
    lead = corrupt[members[0]]
    v, view3, sent = run_to_R3(co, honest, corrupt, range(14), MESSAGE)
    count = lock_shape(len(S))[1] * len(S)
    for j in v:
        A, B = lead.b["att"][j], lead.b["block"][j // 7]
        cts, halves = EXACT.products(deal.loaded, B, j % 7, A["cv"], A["hv"], v[j])
        src, y, read = Hash("lock-ciphertexts", A["hv"], *halves), sum(co.parts(j, sent[i])[0] for i in honest), {}
        for i, b in builds.items():
            read[i] = b.matrices(co.bid, j, A["tilde"], v[j], len(S))
            mine = src if kind is Party else Hash("lock-ciphertexts", src, np.array(read[i]).tobytes())
            y = y + sum(p.pad("pad-lock", view3, j, mine, LOCK_MOD, count, [i]) for p in members_of(lead, S))
            alpha, of = weights(i, S, members)
            part = sum(R.mul(lead.crowd[m].ok, residues(w)) for m, w in of.items()) % MODS
            known = [R.co((R.mul(ct[1], part) + R.mul(ct[0], residues((i == 1) - alpha))) % MODS) for ct in cts]
            y = y - fractions(lock_map(R, known, read[i], count), LOCK_MOD)
        y = y % 256 * 3 / 256
        out.append(None)
        if np.cos(2 * np.pi * y).mean() < 0.3:
            continue
        value = -(np.rint(y).astype(np.int64) * 256 * pow(LOCK_MOD, -1, 3)) * (Q % 3) * pow(alpha.numerator, -1, 3)
        step = np.hstack([lock_rows(b - a, c, count) for a, b in zip(read[1], read[4])] + [value[:, None]])
        rank, agree, u = solve3(planes(step), 80 * c)
        if kind is Hashing:
            out[-1] = True
        if rank < 80 * c or not agree:
            continue
        out[-1] = pair_rows(deal.loaded, STRUCTURE[c], A["cv"], v[j], u)
    return out


def members_of(lead, S):
    for p in lead.crowd.values():
        p.b = dict(S=S)
    return lead.crowd.values()


DEALS = {6: Deal(8, 9, "matrices", 6), 10: Deal(9, 10, "matrices", 10)}
STRUCTURE = {c: structure(d.ring) for c, d in DEALS.items()}
for text, kind in (("read column by column", Party), ("read column by column and hash the matrices", Hashing)):
    deal, co = DEALS[6], Coordinator(DEALS[6].group)
    parties = {i: deal.party(i, build=Columns(), kind=kind) for i in range(1, 10)}
    prepare(co, parties, 2)
    v, sent = session(co, parties, range(14), MESSAGE)
    print(f"nine signers that all {text}: {sum(stock_accepts(deal.pk, MESSAGE, s) for s in (co.finish(j, sent) for j in v) if s)} of {len(v)} attempts sign")
with Pool(4) as pool:
    runs, got = gather(pool, batch, [(6, n, Columns(), Hashing) for n in range(4)], len, 4)
    report("control", f"6 components, unequal builds that hash the matrices: thirds show in {len(got)} of {runs} attempts", got)
    for c, deal in DEALS.items():
        runs, got = gather(pool, batch, [(c, n, Columns(), Party) for n in range(400)], lambda got: len(got) == 1568, 16)
        for used in ([1560] if c == 6 else []) + [len(got)]:
            free, ok = key_from_pairs(STRUCTURE[c], got[:used])
            report("play" if used > 1567 else "count",
                   f"{c} components, {deal.N} signers: {used} accepted attempts" + f" of {runs}" * (used > 1567) + f" leave a kernel of dimension {free}, "
                   f"{(ok != deal.secret['ok']).sum()} wrong values of ok; s1 signs a new message", forges(deal.pk, s1_from_ok(deal.loaded, ok)))
