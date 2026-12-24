"""Key generation and resharing for the stateless signers: the steps that no crate builds (proofs/stateless-keygen.md, Tables 2 to 4).

Run:  python3 stateless_keygen_toy.py   (six to thirteen minutes)

Part 1 runs at full size, and the key that the shares give signs for a stock verifier. Part 2 plays cheaters beside an honest coordinator. Part 3 plays the moves of Table 4, which must fail under all rules
and work with the rule of their row dropped, and lists the rules for which no play was found. Parts 2 and 3 have keys of four values.
Real: parties that take steps on messages, the field of ML-DSA, products, cubes, trits and openings, and tags and cookies as hashes under keys.
Ideal: the KEM, identity signatures, the check on products (at a party, and where the coordinator names a false point), and all of part B where values are linear forms. There the rank of the view decides whether the key shows.
Void indices come from planted zeros. At full size an index is void with chance 2^-46.7. A round is one pass of the honest coordinator over all steps.
"""
import sys

from _stateless_keygen_moves import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def stock(rho, t, s1, msg, said=None):
    """Signs in the clear with this key, and asks a stock verifier."""
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric import mldsa
    A, t, s1 = FI.expand_a(rho), t.reshape(6, 256), s1.reshape(5, 256)
    times = lambda c, v: FI.intt(FI.ntt(c % Q) * FI.ntt(v % Q) % Q)
    s2, (t1, t0) = (t - FI.intt(FI.mat(A, FI.ntt(s1)))) % Q, FI.power2round(t)
    if max(np.abs(FI.centre(v)).max() for v in (s1, s2)) > 4:
        return False
    pk, rng, G2 = FI.pk_encode(rho, t1), np.random.default_rng(1), 261888
    mu = FI.message_rep(pk, msg)
    while True:
        y = rng.integers(-2 ** 19 + 1, 2 ** 19 + 1, (5, 256))
        w = FI.intt(FI.mat(A, FI.ntt(y % Q)))
        ct = FI.challenge(mu, FI.high_bits(w))
        c = FI.sample_in_ball(ct)
        z, r, u = FI.centre(y + times(c, s1)), (w - times(c, s2)) % Q, FI.centre(times(c, t0))
        h = FI.high_bits(r + u) != FI.high_bits(r)
        if np.abs(z).max() < 2 ** 19 - 196 and np.abs(FI.centre(r - FI.high_bits(w) * 2 * G2)).max() < G2 - 196 and np.abs(u).max() < G2 and h.sum() <= 55:
            break
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(FI.sig_encode(ct, z, h), said or msg)
        return True
    except InvalidSignature:
        return False


def signs(K, msg, said=None):
    fin = next(iter(K.stored().values()))
    return len(K.stored()) == len(K.good) and K.true() and stock(fin["rho"], fin["t"], held_key(K), msg, said)


def step_on(A, M, g, absent=()):
    """A move under an honest coordinator, with erasure at all old parties."""
    B = Com(A.net, M, g, old=A)
    for k in absent:
        B.P[k].lie = dict(mute=lambda w, x: w in ("offset", "settle"))
    L = Lead(B)
    return B if B.approve() and L.run() and len(B.retire(L.out["kd"], [(i, None, v) for i, v in L.out["finals"]])) == A.N else None


print("1. Full size")
n = World(1, z=FULL)
n.voids = {(None, 0)}
A = Com(n, 4, 1)
L = Lead(A)
check("four parties end at index 1, after planted zeros at index 0", L.run() and L.out["x"] == 1)
n.key = held_key(A)
check("the key of their shares is short, and its signature passes the stock verifier", signs(A, b"a"))
check("the verifier refuses this signature on another message", not signs(A, b"a", b"b"))
A.P[1].lose(True), A.P[1].restart()
A.items = {k: [] for k in A.all}
A.P[4].lie = dict(mute=lambda w, x: True)
check("one party draws anew, one is silent, and a new coordinator that lacks the replies runs part B again and repairs the first", Lead(A, 1, True).run() and signs(A, b"c"))
A.P[4].lie = {}
B = step_on(A, 7, 2, (1, 2))
check("the key moves from four to seven, with two newcomers repaired, and signs", B and signs(B, b"d"))
[p.restart() for p in B.P.values()]
D = step_on(B, 4, 1)
check("after a restart of all it moves from seven to four, and signs", D and signs(D, b"e"))
check("no pad of R1 hid two texts", all(len(v) == 1 for v in n.pads.values()))

print("\n2. Cheaters beside an honest coordinator")
up = lambda v: (v + 1) % Q
LIES = [dict(mute=lambda w, x, at=at: w == at, restarts=r) for at in ("hello", "deal", "accept", "commit", "one", "two", "ends", "cubes", "key", "final", "send", "offset", "settle") for r in (False, True)]
LIES += [{w: up, "restarts": True} for w in ("one", "two", "cubes", "t", "delta")] + [dict(send=lambda j, v: up(v)), dict(deal=lambda j, v: [bytes(32)] + v[1:]), dict(mute=lambda w, x: True)]
LIES += [dict(mute=lambda w, x: w == "prove", restarts=True), dict(prove=lambda v: {}, mute=lambda w, x: w == "vouch"), dict(prove=lambda v: {}, vouch=lambda v: bytes(32)), dict(complains=True)]
runs = fine = 0
for i, lie in enumerate(LIES):
    for (N, f), (M, g) in (((4, 1), (4, 1)), ((4, 1), (7, 2)), ((7, 2), (4, 1)))[:3 if i % 4 == 0 else 1]:
        n = World(i)
        n.voids = {(None, 0)}
        A = Com(n, N, f, low(N, f))
        for c in A.C:
            A.P[c].lie = lie
        A.P[N].lie = {"crash at": [("one", "ends", "cubes", "final")[i % 4]]}
        L = Lead(A)
        ok = L.run() and len(A.stored()) == N - f
        if ok:
            n.key = held_key(A)
            [p.disk.setdefault("final", dict(A.stored()[N], share=n.read([(A.x(k), v["share"]) for k, v in A.stored().items()], A.x(c)))) for c, p in A.P.items() if "commits" in p.disk]
            B = Com(n, M, g, low(M, g), old=A)
            for c in B.C:
                B.P[c].lie = lie
            B.P[M].lie, A.P[N].lie = {"crash at": [("accept", "offset", "settle")[i % 3]]}, {"crash at": ["send"]}
            B.approve([k for k in A.all if "final" in A.P[k].disk])
            K = Lead(B)
            ok = K.run() and B.true() and len(B.stored()) == M - g and np.abs(FI.centre(n.key)).max() <= 4 and not set(L.named) & set(A.good) and not set(K.named) & set(B.good)
        runs, fine = runs + 1, fine + bool(ok)
check("%d kinds of lie, a void index, one restart in key generation and one on each side of the move: %d of %d runs end on one true key, and name no honest party" % (len(LIES), fine, runs), fine == runs)

print("\n3. Moves under all rules, and with the rule of a row dropped")
kept = []


def world(seed, drop):
    n = World(seed, drop)
    kept.extend([] if drop else [(n.sums, n.leads)])
    return n


controls(check, table2(both) + TABLE3, idle2(both) + IDLE3, [lambda n, p=p: not p(n) for p in any_(led, "none") + any_(masks, "twice", **F)], world)
sums, leads = (sum(x, []) for x in zip(*kept))
check("under all rules no view fixes a sum on the key: %d of %d views" % (sum(map(bool, sums)), len(sums)), not any(sums))
ended = [took[0] for took, named, good in leads if took and not set(named) & set(good)]
check("under all rules the honest coordinator holds 2f + 1 final signatures within %d rounds and names no honest party: %d of %d runs" % (max(ended), len(ended), len(leads)), len(ended) == len(leads) and max(ended) < 12)
print("\nall checks hold" if not bad else "\nFAILED: %d" % len(bad))
sys.exit(bool(bad))
