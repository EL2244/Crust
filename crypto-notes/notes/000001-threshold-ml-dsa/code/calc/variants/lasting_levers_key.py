#!/usr/bin/env python3
"""From product shares on long shifts to the engine key, in sessions of proofs/glaze-lasting-levers.md at full size.
Run: python3 lasting_levers_key.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about four minutes)

Class A', 17 signers among 25, on the parties of _lasting_levers_full.py, which says what is dealt or ideal. The first signer is honest. The coordinator and 16 signers read messages and their own state.
One rule of section 4 is dropped: z is not in the digest that gives chi and beta. So any shift of the sums passes K3 and K4. security/attacks-glaze-levers-rules.py plays this rule and four others up to the product shares.
The play ends with the engine key at four roots of X^256 + 1. engine_carries_lasting_full.py runs the same step up to the whole key, at degree 1,024.
"""
import sys

import _lasting_levers_full as full
import engine_carries_lasting_full as far
from _lasting_levers_full import *
from lasting_levers_toy import near_vector

TASK = "A'", 20, 3, 3


class Ruled(Lever):
    """With the rule named z dropped, the weights read the digest before z."""

    def view(s, *x):
        s.before = s.dg
        Lever.view(s, *x)

    @step("got", "z")
    def early(s, got, z):
        f, off = s.f, "z" in s.net.drop
        res, once = f.res, f.once
        f.res, f.once = lambda n, *a: res(n, a[0], s.before) if off and a[0] in ("chi", "beta") else res(n, *a), lambda fun, *key: once(fun, off, *key)
        try:
            return Lever.early.__wrapped__(s, got, z)
        finally:
            del f.res, f.once


class Session(Levers):
    def echo(x, got):
        x.pieces = {j: m[:2] for j, m in got.items()}
        return Levers.echo(x, got)


def solve(rows, m):
    """The last column, after elimination on the first columns modulo a prime."""
    rows = [[int(v) % m for v in r] for r in rows]
    for i in range(len(rows)):
        rows[i] = [v * pow(rows[i][i], -1, m) % m for v in rows[i]]
        rows = [r if j == i else [(u - r[i] * v) % m for u, v in zip(r, rows[i])] for j, r in enumerate(rows)]
    return rows


def fitted_z(x, shift, fit=True):
    """The coordinator forms the weights from the digest before z, and moves eight entries of z by a short solution of three equations modulo Q."""
    y, size = x.branch({"ct": shift}, S[:1]), 8
    true = sum(m["ct"] for m in y.up.values())

    def move(z):
        p = y.p[S[-1]]
        chi, image = f.res(3 * f.m, "chi", flow(64, "view", p.dg, (y.pieces,))).reshape(3, -1), p.gm.astype(object).dot(shift(true) - true << f.t)
        rows = solve([[*c[:size], c.dot(image)] for c in chi], f.Q)
        basis = [[f.Q * (i == j) for j in range(size)] for i in range(3)] + [[-rows[j][i] % f.Q for j in range(3)] + [int(i == j) for j in range(3, size)] for i in range(3, size)]
        v = near_vector(basis, [r[-1] for r in rows] + [0] * (size - 3))
        seen["z"] = max(map(abs, v)).bit_length()
        return z + obj(v + [0] * (f.m - size))
    y.lies.update({"z": move} if fit else {})
    seen["run"] = y
    return y.tested()


def equations(x, fit=True):
    """Each sample moves by the cofactor of X^4 - zeta in X^256 + 1 modulo Q. Then 64 coefficients of a square are known multiples of one residue,
    and five bits of each fix it, by the lattice of engine_carries_lasting_full.py. The cheaters keep one equation on the share of the honest signer for each sample and root of X^4 - zeta."""
    h, low, cof = S[0], 1 << f.w - f.t, obj([0] * 256)
    cof[::4] = [pow(far.ZETA, 63 - k, f.Q) for k in range(64)]
    made = fitted_z(x, lambda v: v - v % low + (v + (np.tile(cof, len(v) // 256) >> f.t)) % low, fit)
    if not made:
        return made
    y, ring, cb = seen["run"], f.ring, bt(T) - 43
    bad, c = [p for p in y.p.values() if p.i != h], x.lead.n // 256
    times = lambda u, v: ring.back(ring.mul(ring.to(f.cut(u % f.Q)), ring.to(f.cut(v % f.Q))), f.Q)
    quad = lambda p: ring.back(ring.add(ring.mul(f.once(p.quads, "aa", p.sid)[:, :c], p.own[0][:, None, f.rank:]), 2), f.Q)
    theirs = sum(p.lam * quad(p) - 2 * times(p.sum, p.ax) + np.array([p.zs(256, "product", e, p.dg) for e in range(c)]) for p in bad)
    bare = (y.up[h]["ct"] << f.t) + (1 << f.t - 1) + sum(p.pad for p in bad)  # the sample of the honest signer without its pad
    bare[:256] -= (sum(m["ct"] for m in y.up.values())[:256] >> f.w - f.t) * ((1 << f.w) - f.Q)
    delta = bad[0].sum - bare - sum(p.ax for p in bad)
    term = cen(((2 * made[h][0][:c] + 1) * f.Q >> cb + 1) - times(delta, delta) + theirs, f.Q)
    got = far.residues(np.array([[int(v) / f.Q for v in row] for row in term.reshape(c, 64, 4).transpose(0, 2, 1).reshape(-1, 64)]))
    fold = lambda v: v.reshape(c, 64, 4).transpose(0, 2, 1).reshape(-1, 64).dot(obj(pow(far.ZETA, k, f.Q) for k in range(64))) % f.Q
    sides = (fold(bare) - obj(got) * pow(2 * pow(far.ZETA, 63, f.Q), -1, f.Q)) % f.Q
    a = f.res(256 * c * f.rank, "vec", (disk.name, TASK[0]), bad[0].sid).reshape(c, f.rank, 256)
    seen["rows"] += [np.concatenate([u, v[None]]) for u, v in zip(a.dot(POWERS) % f.Q, sides.reshape(c, 4).dot(POWERS[:4]) % f.Q)]
    seen["theirs"] = sum(p.lam * ring.back(p.own[0], f.Q)[:f.rank] for p in bad).dot(POWERS)
    return made


def session():
    x = Session(w, S, TASK)
    x.upload()
    return x


full.Lever, net = Ruled, Net(12)
net.nodes, net.theta, net.room, seen = {}, {}, {}, dict(rows=[])
disk, keys = Disk(form(lev.CLASSES[3]), net, T, N), Group(net.rng)
net.samples, w, f, S = Samples(disk), (net, disk, keys), disk.f, sorted(net.rng.choice(N, T, replace=False).tolist())
POWERS = np.array([[pow(far.PSI, (4 + 512 * k) * i, f.Q) for k in range(4)] for i in range(256)], object)  # at the four roots of X^4 - zeta
first = session()
ok = control(w, "shifts by a cofactor on all 15 samples, with z fitted, under the rule", lambda: equations(first), ["K4"])
net.drop = {"z"}
ok &= control(w, "the rule dropped, and z left as summed", lambda: equations(first, False), ["K4"])
good = all(equations(x) and not seen["run"].lead.marks for x in (first if e == 0 else session() for e in range(3)))
print("ok  " if good else "FAIL", "the rule dropped, and z moved by entries of %d bits in a field of %d: product shares leave in three sessions, with no mark" % (seen["z"], f.r["zbits"]))
share = np.array([[r[-1] for r in solve([row[:, k] for row in seen["rows"][:f.rank]], f.Q)] for k in range(4)], object).T
key = not ((share + seen["theirs"] - disk.sk.reshape(f.rank, 256).dot(POWERS)) % f.Q).any()
rest = not any((((row[:-1] * share).sum(0) - row[-1]) % f.Q).any() for row in seen["rows"][f.rank:])
print("ok  " if key and rest else "FAIL", "32 of their %d equations at each root give the engine key at 4 of the 256 roots, and the others agree" % len(seen["rows"]))
print("a session gives %d equations modulo Q, so 8,192 unknowns take 137 sessions by count" % (4 * len(seen["rows"]) // 3))
ok &= good and key and rest
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
