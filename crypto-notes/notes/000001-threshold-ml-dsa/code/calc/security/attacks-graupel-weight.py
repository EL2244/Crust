"""Graupel, one honest signer with a wrong Lagrange weight: samples on its share, and beside T - 1 shares a road to the opening key.

Run: python3 attacks-graupel-weight.py   (about three minutes on four cores)
Parties: those of _graupel.py under all rules. Duty dropped: all signers derive equal Lagrange weights (specs/graupel.md,
section 13). No pad hashes them, so the pads cancel.
1. At 2 of 3 on the ring of the specification, with nobody corrupt, signer 2 takes its weight plus one. Nothing signs, and
   the low bits of the sum of R2 lie near the second half of ct_v times its share, which a judge tests.
2. Nine signers on the ring of six components, all but 1 and 4 corrupt. Signer 4 takes its weight with the other sign. Its
   part in the opening key turns from -1/3 to 1/3, so each sum, less public terms, is 5/3 of the phase modulo Q. Three
   times the sum of R2 gives v. On an accepted attempt the lock shows sum P^j B_j u_j modulo 3, and the three steps of
   attacks-graupel-matrices.py give ok, at the same count, and with 38 signers on 60 components (counted and not run).
   The factor is (a + b) / (b - a) for honest signers a < b, and an integer shows nothing. Control: the true weight.
"""
from multiprocessing import Pool

from _graupel_builds import *

MESSAGE = b"approved"


class Heavy(Build):
    weight = staticmethod(lambda i, S: lagrange(i, S) + 1)


class Negated(Build):
    weight = staticmethod(lambda i, S: -lagrange(i, S))


def heavy(deal):
    S, parties, co = [1, 2], {1: deal.party(1), 2: deal.party(2, build=Heavy())}, Coordinator(deal.group)
    prepare(co, parties, 2)
    two = each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(14), b"", MESSAGE), b"", MESSAGE)))
    R, near, att = deal.ring, [0, 0], dict(parties[1].b["att"])
    for at, j in enumerate(co.picked):
        low = sum(int(unpack(two[i][6 * at:6 * at + 6], V_MOD, 1)[0]) for i in S)
        for who in S:
            sample = fractions(R.co(R.mul(att[j]["cv"][1], parties[who].ok))[:, 0, :1], V_MOD)[0]
            near[who - 1] += abs(centred(low - sample, 256)) < 16
    sent = each(parties, "R3", co.values(co.after_R2(two)))
    return sum(bool(co.finish(j, sent)) for j in co.picked), near, len(co.picked)


def batch(n, sign, b=4):
    """One batch of two blocks. For each attempt: the count of thirds other than zero and the rows, or None."""
    R, S, co, out = deal.ring, list(range(1, 10)), Coordinator(deal.group), []
    members = [i for i in S if i not in (1, b)]
    honest = {1: deal.party(1, source=Source(f"1, {n}")), b: deal.party(b, source=Source(f"{b}, {n}"), build=Negated() if sign < 0 else EXACT)}
    corrupt = crowd(deal, members, f"corrupt, {n}")
    everyone, lead = {**corrupt, **honest}, corrupt[members[0]]
    prepare(co, everyone, 2)
    two = each(everyone, "R2", co.after_R1(each(everyone, "R1", co.request(range(14), b"", MESSAGE), b"", MESSAGE)))
    (a1, of1), (a4, of4) = (weights(i, S, members) for i in honest)
    whole = a1 + sign * a4
    part = sum(R.mul(lead.crowd[m].ok, residues(of1[m] + sign * of4[m])) for m in members) % MODS
    public = lambda ct: R.co((R.mul(ct[1], part) + R.mul(ct[0], residues(1 - whole))) % MODS)
    v = {}
    for at, j in enumerate(co.picked):
        A = lead.b["att"][j]
        y = sum(int(unpack(two[i][6 * at:6 * at + 6], V_MOD, 1)[0]) for i in honest) + int(lead.pad("pad-v", co.view2, j, A["hv"], V_MOD, 1)[0])
        y = (y - int(crt(public(A["cv"])[:, 0, :1])[0]) * V_MOD // Q) * whole.denominator
        v[j] = (y + 128) // 256 * pow(whole.numerator, -1, P4) % P4
    sent, count = each(honest, "R3", co.values(v)), lock_shape(9)[1] * 9
    for j in v:
        A = lead.b["att"][j]
        view3, src = co.inputs(deal.loaded, lead.b["block"], j, v)
        cts, B = EXACT.products(deal.loaded, lead.b["block"][j // 7], j % 7, A["cv"], A["hv"], v[j])[0], EXACT.matrices(co.bid, j, A["tilde"], v[j], 9)
        y = sum(co.parts(j, sent[i])[0] for i in honest) + lead.pad("pad-lock", view3, j, src, LOCK_MOD, count)
        y = (y - fractions(lock_map(R, [public(ct) for ct in cts], B, count), LOCK_MOD)) % 256 * 3 / 256
        out.append(None)
        if np.cos(2 * np.pi * y).mean() > 0.3:
            third = np.rint(y).astype(np.int64) * 256 * pow(LOCK_MOD, -1, 3) % 3
            value = -third * (Q % 3) * pow(whole.numerator, -1, 3)
            rank, agree, u = solve3(planes(np.hstack([lock_rows(x, 6, count) for x in B] + [value[:, None]])), 480)
            out[-1] = (int((third > 0).sum()), pair_rows(deal.loaded, SHAPE, A["cv"], v[j], u)) if rank == 480 and agree else None
    return out


signed, near, runs = heavy(Deal(2, 3, "weight"))
print(f"1. nobody corrupt: {signed} of {runs} attempts sign; the low bits of the sum of R2 lie near ct1 times the share of "
      f"signer 2 in {near[1]}, and of signer 1 in {near[0]}")
assert signed == 0 and near[1] == runs > 2 * near[0]
deal = Deal(8, 9, "weight", 6)
SHAPE = structure(deal.ring)
with Pool(4) as pool:
    for kind, text, inputs in (("control", "the true weight", (1, 4)), ("limit", "the other sign, with 1 and 3 honest", (-1, 3))):
        runs, got = gather(pool, batch, [(n, *inputs) for n in range(4)], lambda got: False, 4)
        assert got
        report(kind, f"2. {text}: {sum(x[0] for x in got)} thirds other than zero in {len(got)} accepted attempts of {runs}", sum(x[0] for x in got))
    runs, got = gather(pool, batch, [(n, -1) for n in range(400)], lambda got: len(got) == 1568, 16)
free, ok = key_from_pairs(SHAPE, [x[1] for x in got])
report("play", f"2. the other sign: {len(got)} accepted attempts of {runs} leave a kernel of dimension {free}, "
       f"{(ok != deal.secret['ok']).sum()} wrong values of ok; s1 signs a new message", forges(deal.pk, s1_from_ok(deal.loaded, ok)))
