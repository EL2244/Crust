# Toy checks for the security reduction of Theorem 1, and two deliberately malformed keys
# that show why the page's encryption scheme is defined as it is.
import numpy as np, itertools, math

rng = np.random.default_rng(2)
# Theorem 1 on random predictors: the distinguisher's mean is the weighted Fourier mass on
# uniform input (EU), and at least eps^2 on LWE input (EL).
q, l, m, dm = 5, 2, 3, 3


def dg(r):
    x = np.arange(-30, 31)
    w = np.exp(-np.pi * x * x / r**2)
    w /= w.sum()
    p = np.zeros(q)
    for a, b in zip(x, w):
        p[a % q] += b
    return p


U = list(itertools.product(range(q), repeat=m))
S = list(itertools.product(range(q), repeat=l))
worst = 0
mn = 1
for tr in range(6):
    M = rng.integers(0, q, (l, m))
    y = rng.integers(1, q, l)
    c1 = dg(1.4)
    c0 = dg(1.1)
    O = {}
    for u in U:
        Q, _ = np.linalg.qr(rng.normal(size=(dm, dm)) + 1j * rng.normal(size=(dm, dm)))
        O[u] = Q @ np.diag([1, -1, 1]) @ Q.conj().T
    psi = np.array([1, 0, 0], complex)
    P = lambda c, e: np.prod([c[i] for i in e])
    ad = lambda a, b: tuple((np.array(a) + np.array(b)) % q)
    F = {u: sum(P(c1, e) * O[ad(u, e)] for e in U) for u in U}
    cs = lambda s: math.cos(2 * math.pi * np.dot(s, y) / q)
    mt = lambda s: tuple((M.T @ np.array(s)) % q)
    A = {u: np.mean([(psi.conj() @ F[u] @ F[ad(u, mt(s))] @ psi).real * cs(s) for s in S]) for u in U}
    EU = np.mean(list(A.values()))
    EL = sum(P(c0, e) * np.mean([A[ad(mt(s), e)] for s in S]) for e in U)
    eps = sum(P(c0, e) * np.mean([(psi.conj() @ F[ad(mt(s), e)] @ psi).real * cs(s) for s in S]) for e in U)
    mass = 0
    tot = 0
    for w in U:
        Ow = sum(O[u] * np.exp(-2j * np.pi * np.dot(w, u) / q) for u in U) / len(U)
        pr = np.linalg.norm(Ow @ psi) ** 2
        tot += pr
        ch = abs(np.prod([sum(c1[x] * np.exp(2j * np.pi * x * wi / q) for x in range(q)) for wi in w])) ** 2
        v = M @ np.array(w)
        mass += pr * ch * (int(((v - y) % q == 0).all()) + int(((v + y) % q == 0).all())) / 2
    worst = max(worst, abs(EU - mass), abs(tot - 1))
    mn = min(mn, EL - eps**2)
print(
    "Theorem 1: identity error below 1e-15:",
    bool(worst < 1e-15),
    "; least value of (mean on LWE input - eps^2):",
    round(mn, 6),
)
# After Corollary 1: a malformed stub derives the block-diagonal M = I (x) (1,b), with b near
# sqrt(q), for which LWE is easy by design. Every coordinate of the target is ys, chosen so
# that its shortest preimage under (1,b), of squared norm d2, is long.
q = 16411
b = 128
beta = 4 * math.sqrt(q)
r = q / (2 * beta)
k = np.arange(-q // 2, q // 2 + 1)


def dist(y):
    w1 = (y - b * k + q // 2) % q - q // 2
    return (w1 * w1 + k * k).min()


ys = max(range(0, q, 7), key=dist)
d2 = dist(ys)
print("Deliberately malformed matrix of 5000 blocks: shortest preimage / beta:", round(math.sqrt(5000 * d2) / beta, 2))
s = rng.integers(0, q, 5000)
sd = r / math.sqrt(math.pi)
c1 = (s + np.rint(rng.normal(0, sd, 5000)).astype(int)) % q
c2 = (b * s + np.rint(rng.normal(0, sd, 5000)).astype(int)) % q
de = np.arange(-64, 65)
cand = (c1[:, None] - de[None, :]) % q
res = (c2[:, None] - b * cand + q // 2) % q - q // 2
sh = cand[np.arange(5000), (res**2 + de[None, :] ** 2).argmin(1)]
print("  coordinates of s decoded:", int((sh == s).sum()), "of 5000")
# End of Section B: the owner of a short z deliberately publishes the malformed key y = M z/3,
# and still decrypts plain dual-Regev ciphertexts with z. The holder's test of Lemma 2 with
# that z has no correlation with the rounded key bit, up to sampling error.
q = 12289
l, m = 16, 64
rng = np.random.default_rng(1)
M = rng.integers(0, q, (l, m))
z = rng.integers(-1, 2, m)
y = (M @ z * pow(3, -1, q)) % q
ok = 0
cc = 0
N = 20000
for _ in range(N):
    s = rng.integers(0, q, l)
    e = np.rint(rng.normal(0, 20, m)).astype(int)
    mu = rng.integers(0, 2)
    c = (M.T @ s + e) % q
    c0 = (s @ y + int(rng.normal(0, 20)) + mu * (q // 2)) % q
    v = (3 * c0 - c @ z) % q
    ok += int(q / 4 < v < 3 * q / 4) == mu
    cc += math.cos(2 * math.pi * ((c @ z) % q) / q) * math.cos(2 * math.pi * ((s @ y) % q) / q)
print("Deliberately malformed key y = Mz/3: its owner's decryption rate for plain dual-Regev:", ok / N)
print("  correlation with the rounded key bit, over", N, "samples:", round(cc / N, 4))
