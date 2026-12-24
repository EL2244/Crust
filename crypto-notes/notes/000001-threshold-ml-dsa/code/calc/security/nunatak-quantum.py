"""Constants, terms and toys of proofs/nunatak-quantum.md.

Run: python3 nunatak-quantum.py
"""
import random
from math import asin, ceil, lgamma, log, log2, sin, sqrt

Q_ML = 8380417
NEG = -1e9


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def sizes(ns):
    """Algorithm C1 of the specification."""
    m, out = max(ns, 1), []
    for i in (2, 3, 4, 5):
        l = 1
        while l ** (6 - i) < m:
            l += 1
        out.append(l)
        m = -(-m // l)
    return out


def degrees(ns):
    l = sizes(ns)
    return [30] + [2 * x - 2 for x in l[:3]] + [2 * l[3]]


def lane(nonce, commit, k=64):
    return k * 1280 // 16 * nonce + k * 1536 // 16 * commit


def load(beta):
    """The least L with 2^beta / L! <= 2^-256."""
    lo, hi = 1, 2 ** 40
    while lo < hi:
        mid = (lo + hi) // 2
        if lgamma(mid + 1) / log(2) >= beta + 256:
            hi = mid
        else:
            lo = mid + 1
    return lo


dealer = lane(2 * (18 + 4 + 13), 2 * (17 + 4 + 11))
signer = lane(7 + 2 * 12 + 3 * 3, 7 + 2 * 10 + 3 * 4)
relations = lane(1 + 12 + 3, 1 + 10 + 4)
print("Slots of a lane and degrees, largest batch and key generation")
for name, ns in (("dealer", dealer), ("signer", signer), ("key, proof 0", 2112), ("key, proofs 1 and 2", 704)):
    print(f"  {name}: {ns} slots, degrees {degrees(ns)}")
worst = max(max(degrees(lane(70, 0, a) + lane(0, 64, b))) for a in range(65) for b in range(1, 65))
print(f"  largest degree of the dealer's proof over all batches: {worst}")
assert (dealer, signer, sizes(dealer), sizes(signer)) == (751616, 444416, [30, 30, 29, 29], [26] * 4)
print(f"  control, one product less for each carry must change the sizes: {sizes(lane(70 - 18, 64 - 17))}")
FQ = 11 * log2(Q_ML)
EPS = {"batch": (-256.0, log2(worst) - 256), "key": (-FQ, log2(30) - FQ)}
EPS["both"] = tuple(max(a + 1, b) for a, b in zip(EPS["batch"], EPS["key"]))  # a request may stand for two keys
for k, (w, p) in EPS.items():
    print(f"  {k}: weights 2^{w:.2f}, points 2^{p:.2f}, sum 2^{add(w, p):.2f}")

exchange = 2 * (16 * 160 * 64 + 15 * 192 * 64 + 6944 + 5 * 64 + 96 + 32 + 5 * 24) + 384
LOADS = {"weights": relations, "fresh strings": 64 + 256 + 256, "dealer's parts": 8 * 2 ** 32 + 1 + 256, "exchange": 2 ** 25}
print(f"Loads ({relations} relations in a lane; an honest exchange has under {exchange} bytes, below 2^20)")
assert exchange < 2 ** 20
LD = {k: load(b) for k, b in LOADS.items()}
for k, b in LOADS.items():
    print(f"  {k}: 2^{b} tests, L = {LD[k]} = 2^{log2(LD[k]):.2f}" if b < 2 ** 20 else f"  {k}: log2 of the tests 2^{log2(b):.2f}, L = 2^{log2(LD[k]):.2f}")


assert LD["weights"] <= 2 ** 14 and LD["fresh strings"] <= 2 ** 7.2 and 2 * (2 ** 30.2 + 1) < 2 ** 32 and LD["dealer's parts"] <= 2 ** 30.2 and LD["exchange"] <= 2 ** 21


def theta(q, d, n):
    return 2 * add(1 + (q + d) / 2, n / 2)


def chain(q, d, n, eps, nu):
    rho = (add(q, n) - 512) / 2
    a = add(1 + (q + d) / 2 + add(eps / 2, log2(nu * (nu + 1) + 2) / 2 + rho), n + log2(nu + 1) / 2 + rho)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)


def luck(q, d, n, kind, w, eta):
    ew, ep = EPS[kind]
    sw = add(q, n) + w
    return 2 * add(add(chain(q, d, n, ew, 2), chain(q, d, n, ep, 7), eta, sw) / 2, sw / 2)


def late(nr, nb, wide):
    """W and eta of Lemma 2; wide is 0 for uniform strings and 1 for 2^16 candidates a string."""
    zeta, size = (nb - 240, nb + 16) if wide else (nb - 256, nb)
    return nr + 2 * zeta, add(2 * nr - 256, 3 * nr + 2 * (size + 2 * zeta) - log2(6), nb - 644 if wide else NEG)


def row(q, d, n, nb, nr):
    em = log2(26) + nr - 256
    mac = 2 * add(1 + (q + d + em) / 2, add(n + em, nb - 224) / 2)
    (w, eta), (w4, eta4) = late(nr, nb, 0), late(nr, nb, 1)
    return dict(hidden=3 + nr + theta(q, d, n) - 256, chains=luck(q, d, n, "both", NEG, NEG), batch=luck(q, d, n, "batch", NEG, NEG),
                late=2 + add(q, n) + w, luck=luck(q, d, n, "both", w, eta), mac=mac, late4=2 + add(q, n) + w4,
                luck4=luck(q, d, n, "both", w4, eta4), eta4=eta4)


up = lambda x: ceil(x * 10 - 1e-9) / 10
print("Terms, log2, rounded up, at n = 2^80 and N_b = 2^64")
for q, d, nr in ((96, 64, 0), (128, 40, 0), (128, 64, 0), (128, 64, 10), (128, 96, 0)):
    r = row(q, d, 80, 64, nr)
    print(f"  Q 2^{q}, D 2^{d}, N_r 2^{nr}: " + ", ".join(f"{k} {up(v)}" for k, v in r.items()) + f"; search in SelfTargetMSIS {d + q - 225}")
nb = 64
rest = add(nb + log2(LD["weights"]) - 256, nb + log2(LD["exchange"]) - 256, 2 * nb + log2(LD["fresh strings"]) - 256, log2(3) - 256)
print(f"  all 2^16 candidates of a string fail: 2^{2 ** 16 * log2(1 - 1 / 147):.1f}; control, 2^8 candidates: 2^{2 ** 8 * log2(1 - 1 / 147):.1f}")
print(f"  terms of Theorem 4 with no query, N_b = 2^64: {up(rest)}; the hybrid over 9 N_b keys at Q 2^128, D 2^64: {up(log2(9) + nb + theta(128, 64, 80) - 256)}")
r = row(NEG, NEG, 80, 64, 0)
print("  with no query of the attacker: " + ", ".join(f"{k} {up(v)}" for k, v in r.items()))

print("Grover's search for one hidden string among N, t steps and one classical check")
for big, t in ((16, 1), (2 ** 16, 50), (2 ** 20, 400)):
    p = sin((2 * t + 1) * asin(1 / sqrt(big))) ** 2
    ours, classical, weak = (2 * t + 1) ** 2 / big, (t + 1) / big, (1.5 * t + 1) ** 2 / big
    assert p <= ours
    print(f"  N = {big}, t = {t}: success {p:.4f}, bound {ours:.4f}; controls: the classical term {classical:.4f} and the constant 3/2 {weak:.4f} must fail: {p > classical and p > weak}")

# A toy of the check over F_101: two lanes, two relations of one product, a level over the lanes and a last level.
P, NODES = 101, range(6)
POINTS = [z for z in range(P) if z not in NODES]


def at(nodes, vals, z):
    s = 0
    for i, x in enumerate(nodes):
        c = vals[i]
        for y in nodes:
            if y != x:
                c = c * (z - y) * pow(x - y, -1, P) % P
        s += c
    return s % P


def toy(rng, late):
    """The largest share of weights and of points that lift a doomed state. Earlier coins are arbitrary values."""
    worst = [0, 0, 0]
    for _ in range(60):
        u = [[rng.randrange(P) for _ in range(2)] for _ in range(2)]
        v = [[rng.randrange(P) for _ in range(2)] for _ in range(2)]
        err = [[rng.randrange(2) for _ in range(2)] for _ in range(2)]
        err[rng.randrange(2)][rng.randrange(2)] = 1
        lifts = sum(all((w0 * e[0] + w1 * e[1]) % P == 0 for e in err) for w0 in range(P) for w1 in range(P))
        worst[0] = max(worst[0], lifts / P ** 2)
        w = [rng.randrange(P), rng.randrange(P)]
        claim = [sum(w[j] * (u[x][j] * v[x][j] + err[x][j]) for j in range(2)) % P for x in range(2)]
        fold = lambda z: ([w[j] * at([1, 2], [u[0][j], u[1][j]], z) % P for j in range(2)], [at([1, 2], [v[0][j], v[1][j]], z) for j in range(2)])
        true1 = lambda z: sum(a * b for a, b in zip(*fold(z))) % P
        if any(claim[x] != true1(x + 1) for x in range(2)):
            best = 0
            for g3 in range(P):
                if late:  # the value at node 3 is chosen after the point
                    best = sum(any(at([1, 2, 3], claim + [g], z) == true1(z) for g in range(P)) for z in POINTS[:5]) * len(POINTS) // 5
                    break
                best = max(best, sum(at([1, 2, 3], claim + [g3], z) == true1(z) for z in POINTS))
            worst[1] = max(worst[1], best / len(POINTS))
        z1 = rng.choice(POINTS)
        uu, vv = fold(z1)
        cl = (true1(z1) + 1 + rng.randrange(P - 1)) % P
        pu, pv = rng.randrange(P), rng.randrange(P)
        true2 = lambda z: at([0, 1, 2], [pu] + uu, z) * at([0, 1, 2], [pv] + vv, z) % P
        roots = rng.sample(POINTS, 4)  # the best prover agrees with the true polynomial at four points
        diff = lambda z: (z - roots[0]) * (z - roots[1]) * (z - roots[2]) * (z - roots[3]) % P
        t = (diff(1) + diff(2)) % P
        if t:
            c = (cl - true2(1) - true2(2)) * pow(t, -1, P) % P
            g = [(true2(x) + c * diff(x)) % P for x in range(5)]
            assert (g[1] + g[2]) % P == cl
            worst[2] = max(worst[2], sum(at(list(range(5)), g, z) == true2(z) for z in POINTS) / len(POINTS))
    return worst


good, bad = toy(random.Random(1), False), toy(random.Random(1), True)
bounds = [1 / P, 2 / len(POINTS), 4 / len(POINTS)]
print("Toy of the check over F_101, shares that lift a doomed state")
print("  found " + ", ".join(f"{x:.4f}" for x in good) + "; bounds " + ", ".join(f"{x:.4f}" for x in bounds))
assert all(a <= b + 1e-12 for a, b in zip(good, bounds))
print(f"  control, a level that is not fixed before its point must pass the bound: {bad[1]:.4f}")
assert bad[1] > bounds[1]
