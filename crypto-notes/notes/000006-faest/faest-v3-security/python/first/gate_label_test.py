"""The experiment behind step I1: games G8 and G9 of the specification can be told apart.

The hidden label of a gate is a public value plus the secret key, so someone who already knows
the key can check it against the gate corrections. The check passes on real signatures and in
game G8 of the proof of Theorem 10.42, and fails in game G9 if d is independent of u.
This is not an attack: it tests one whole key at a time, at more cost than the public key does.
"""

import itertools
import random
import sys

from crt_tables import solve_lin
from faest import B, Faest, I


def deps(F):
    """Sets of two or three gates whose rows of the table F sum to zero, the pairs first."""
    rows = F.T["F"]
    seen = {}
    out = []
    for e, r in enumerate(rows):
        if r in seen:
            out.append((seen[r], e))
        else:
            seen[r] = e
    for a, b in itertools.combinations(range(len(rows)), 2):
        c = seen.get(rows[a] ^ rows[b])
        if c is not None and c > b:
            out.append((a, b, c))
    return out


def view(F, sig, mu):
    """What the tests need from a signature. It takes no secret."""
    c, cm, ut, d, a, dI, ch3, ivp, ctr = F.parse(sig)
    iv = F.H(4, ivp + mu, 16)
    com, Q, qb, De, Lp = F.volerecon(ch3, dI, c, cm, iv)
    h = [F.H5(iv, e, Lp[e]) for e in range(F.nmult)]
    col = [sum((cm[t] >> e & 1) << t for t in range(10)) for e in range(F.nmult)]
    return iv, Lp, [x ^ y for x, y in zip(h, col)], d & ((1 << F.lam) - 1)


def test_small(F, V, kp, E):
    """Whether the candidate key kp passes the 10-bit test on the gates E."""
    iv, Lp, base, d = V
    z = 0
    for e in E:
        z ^= base[e] ^ F.H5(iv, e, Lp[e] ^ d ^ kp)
    return z == 0


def test_full(F, V, kp):
    """For how many of the ten masks the candidate key kp gives a vector in the code of F."""
    iv, Lp, base, d = V
    z = [base[e] ^ F.H5(iv, e, Lp[e] ^ d ^ kp) for e in range(F.nmult)]
    Fc = [sum((F.T["F"][e] >> i & 1) << e for e in range(F.nmult)) for i in range(F.lam)]
    return sum(
        solve_lin(Fc, sum((z[e] >> t & 1) << e for e in range(F.nmult))) is not None
        for t in range(10)
    )


def simulate(F, msg, k, pk, game):
    """A signature from game 8 (d = w + u, as in G6 to G8) or game 9 (d independent of u)."""
    n = F.lb
    R = lambda b: random.getrandbits(b)
    mu = F.H(8, pk[0] + pk[1] + msg, 2 * n)
    r, ivp = random.randbytes(n), random.randbytes(16)
    iv = F.H(4, ivp + mu, 16)
    com, dec, sd = F.commit(r, iv)
    seq = []
    while True:
        ch3 = random.randbytes(n)
        seq.append(ch3)
        Iv = F.decode(ch3)
        if Iv is not None:
            dI = F.open(dec, Iv)
            if dI is not None:
                break
    ch1, ch2 = random.randbytes(8 * n + 8), random.randbytes(3 * n + 8)
    c = [R(F.ell) for _ in range(F.tau - 1)]
    cm = [R(F.nmult) for _ in range(10)]
    u = R(F.ell)
    ub = [R(F.lam) for _ in range(10)]
    com2, Q, qb, De, Lp = F.volerecon(ch3, dI, c, cm, iv)
    assert com2 == com
    off = u & ((1 << F.lam) - 1)
    fv = [F.fvec(x) for x in ub]
    for e in range(F.nmult):
        val = F.H5(iv, e, Lp[e]) ^ sum(((cm[t] ^ fv[t]) >> e & 1) << t for t in range(10))
        F.H.prog[(5, iv + B(e, 4) + B(Lp[e] ^ off, n))] = B(val, 2)
    if game == 8:
        V = [Q[j] ^ (De if u >> j & 1 else 0) for j in range(F.ell)]
        vb = [qb[m] ^ F.mul(ub[m], De) for m in range(10)]
        ut = F.volehash(ch1, [u >> i & 1 for i in range(F.ell)] + ub)
        w = F.extend(k, pk)
        d = w ^ u
        a = F.prove(w, V, ub, vb, pk, ch2)
    else:
        ut = [R(F.lam) for _ in range(4)]
        d = R(F.ell)
        a = [R(F.lam) for _ in range(6)]
        a = [F.owfverify(d, Q, qb, pk, ch2, De, a)] + a
    Dt = [x ^ F.mul(De, y) for x, y in zip(F.volehash(ch1, Q + qb), ut)]
    cb = F.cbytes(c, cm)
    db = B(d, F.ell // 8)
    F.H.prog[(9, mu + com + cb + ivp)] = ch1
    F.H.prog[(10, ch1 + F.fe(ut) + F.fe(Dt) + db)] = ch2
    for t, x in enumerate(seq):
        F.H.prog[(11, ch2 + F.fe(a) + B(t, 4))] = x
    return cb + F.fe(ut) + db + F.fe(a[1:]) + dI + ch3 + ivp + B(len(seq) - 1, 4)


def wrong_keys(F, V, k, gates):
    """How often keys other than k pass the two tests."""
    n = 200000
    passes = sum(test_small(F, V, random.getrandbits(F.lam), gates) for _ in range(n))
    near = sum(test_small(F, V, I(k) ^ (1 << b), gates) for b in range(F.lam))
    full = sum(test_full(F, V, random.getrandbits(F.lam)) for _ in range(20))
    print(f"  two-gate test: {passes} of {n} random keys pass ({n / 1024:.0f} expected),", end=" ")
    print(f"and {near} of the {F.lam} neighbours of k")
    print(f"  full test: {full} masks pass, over 20 random keys")


random.seed(1)
for name in sys.argv[1:] or ("128f", "EM-128f", "192f", "EM-256f"):
    F = Faest(name)
    sets = deps(F)
    pairs = sum(len(gates) == 2 for gates in sets)
    print(f"{name}: {pairs} sets of two gates and {len(sets) - pairs} of three")
    results = {"real": [], 8: [], 9: []}
    for trial in range(5):
        k, pk = F.keygen(random.randbytes)
        msg = b"m%d" % trial
        mu = F.H(8, pk[0] + pk[1] + msg, 2 * F.lb)
        for game in results:
            F.H.prog = {}
            if game == "real":
                sig = F.sign(msg, k, pk, random.randbytes(F.lb))
            else:
                sig = simulate(F, msg, k, pk, game)
            assert F.verify(msg, pk, sig)
            V = view(F, sig, mu)
            results[game].append((test_small(F, V, I(k), sets[0]), test_full(F, V, I(k))))
            if game == "real" and trial == 0:
                wrong_keys(F, V, k, sets[0])
    for game, rows in results.items():
        passes, masks = sum(small for small, _ in rows), [full for _, full in rows]
        assert masks == [0 if game == 9 else 10] * 5
        print(f"  PASS game {game}: k passes the two-gate test {passes}/5 times; masks {masks}")
