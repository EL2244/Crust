"""Evaluate Theorems 1 and 2 for the parameters of Section I. costs.py prices the sets chosen here."""

from math import ceil, e, factorial, log2, sqrt

# The compiled payment: the third run in leaf.out of shared/escrow-ledger-seal has k = 7335 at t' = 177,
# and P = 264. Sixteen more glued symbols hold the nonce u_0.
M, K0, P = 400, 7335 - 177 + 16, 264 + 16
R = 2 * M + 143
V_ROWS = 12  # rows that carry the ciphertext, as compiled
DECODE = 2.0**93 + 2.0**83  # t_E + t_d at the caps


def e_reg(unopened, grind):
    return factorial(unopened) * 2.0 ** (-12 * unopened - grind)


def code(points, t, dim, mu):
    """Length, agreement, list bound and position error, for t strata (Lemma 2)."""
    n = t * (points // t)
    agree = ceil((1 + 1 / (2 * mu)) * sqrt(n * (dim - 1)))
    lists = n * (agree - dim + 1) // (agree**2 - n * (dim - 1))
    return n, agree, lists, ((agree - 1) / n) ** t


def work(sigma, K):
    """Work factor of K + 1 inputs with one hash value (Lemma 1)."""
    if K == 1:
        return 0.5 / sqrt(2.0**-sigma + 2.0**-512)
    w = (K + 1) / (2 * e) * 2.0 ** ((sigma * K - 2) / (K + 1))
    assert w < 2.0**254
    return w


def quadratic(sigma, t):
    return t * t * (2.0 ** (-sigma - 1) + 2.0**-513)


def work_factor(sigma, t):
    return t / work(sigma, 1)


def terms(s, Q, T, p0=1.0):
    """The terms of Theorem 1. Trees are counted as binary, which has the most nodes."""
    a, K, Qp = s["a"], s["K"], Q * 2.0 ** -s["b"]

    def digest(sigma, K):
        return sqrt(Qp * a(sigma, 2 * T) if K == 1 else 8 * p0 * K * Qp * T / work(sigma, K))

    def tree(K, n, t):
        cells, opened = 2 * n * K, t * (ceil(log2(n / t)) + 1) + 1
        return sqrt(
            min(
                Qp * cells * a(s["sigma"], 2 * T),
                8 * p0 * (4 * sqrt(cells) + 4 * opened + 7) * Qp * T / work(s["sigma"], 1),
            )
        )

    out = {
        "first challenge": Qp * K * (s["e1"] + 8 * s["L"] * 2.0**-127),
        "digest": digest(s["sigma1"], K),
        "tree": tree(K, s["n"], s["t"]),
        "key": sqrt(Qp * K * s["L"] * a(512, 2 * T)) + 2.0**-256,
        "block proof": Q * s["eS"] + Q * Q * (2.0 ** (-s["sigmaG"] - 1) + 2.0**-485) + a(256, T),
        "registration": Q * e_reg(*s["reg"]) + Q * Q * 2.0**-257,
    }
    if s["mode"] == "1":
        out["positions"] = Q * 2.0 ** -s["b0"] * s["e2"]
    elif s["mode"] == "Q":
        out["positions"] = Qp * s["e2"]
    else:
        out["positions"] = Qp * s["K2"] * s["L2"] * s["e2"] + Q * 2.0 ** -s["b0"] * s["link"]
        out["digest"] += digest(s["sigma2"], s["K2"])
        out["tree"] += tree(s["K2"], s["n2"], s["t2"])
    return out


def bits(s, decode=DECODE):
    """log2 of the attacker's time at which the error reaches 1/2."""
    lo, hi = 60.0, 140.0
    for _ in range(50):
        mid = (lo + hi) / 2
        total = 2.0**mid + decode
        lo, hi = (mid, hi) if sum(terms(s, total, total).values()) < 0.5 else (lo, mid)
    return lo


def first_error(n, D, L, mu):
    """e_1 of Theorem B1, with the count of Fact M and at most 2^19 glue constraints."""
    bad = 8 / 3 * (R + 1) * n**2 * (mu + 0.5) ** 3 / (D - 1)
    return L * (2 * M + 14) * 2.0**-127 + (bad + L * 2**19) * 2.0**-256


def message(t, spare):
    """Bytes of msg, when t positions are opened in each of spare sessions."""
    k = K0 + spare * t
    return 16 * (16 * k + spare * t) + (32 + 2 * V_ROWS) * (k + P)


def classical(mode, a, target, b, sigma1, K, sigma, b0, mu, second=None):
    """The set with the fewest positions that reaches the target."""
    for t in range(40, 100):
        spare = 1 if mode == "N" else 3
        D = K0 + spare * t + P
        n, A, L, e2 = code(2**16 - 1, t, D, mu)
        s = dict(
            mode=mode,
            a=a,
            target=target,
            b=b,
            sigma1=sigma1,
            K=K,
            sigma=sigma,
            t=t,
            b0=b0,
            n=n,
            D=D,
            A=A,
            L=L,
            e1=first_error(n, D, L, mu),
            e2=e2,
            eS=2.0 ** (-target - 5),
            sigmaG=216 if target == 100 else 256,
            reg=(9, 16) if target == 100 else (11, 22),
        )
        if second:
            sigma2, K2, t2, mu2 = second
            n2, A2, L2, link = code(10**6, t2, ceil(message(t, 1) / 128), mu2)
            s.update(sigma2=sigma2, K2=K2, t2=t2, n2=n2, A2=A2, L2=L2, link=link)
        if bits(s) >= target:
            assert t * log2(n / t) >= 500  # the hypothesis of Lemma 7
            return s


CLASSICAL = [
    classical("1", quadratic, 100, 22, 192, 128, 320, 15, 256),
    classical("1", quadratic, 100, 16, 296, 1, 320, 15, 128),
    classical("1", work_factor, 100, 22, 192, 128, 512, 15, 256),
    classical("1", quadratic, 120, 22, 232, 128, 400, 14, 64),
    classical("1", quadratic, 124, 22, 384, 1, 400, 14, 128),
    classical("N", quadratic, 100, 22, 192, 256, 320, 11, 256, (192, 128, 35, 4)),
    classical("N", quadratic, 120, 22, 240, 64, 400, 13, 64, (256, 16, 41, 5)),
]


def best_bound(s, logq):
    """The bound of Theorem 1 at 2^logq queries, with p0 at the fixed point of Theorem E1."""
    p0 = 1.0
    for _ in range(100):
        out = terms(s, 2.0**logq, 2.0**logq + DECODE, p0)
        p0 = sum(v for name, v in out.items() if name not in ("block proof", "registration"))
    return sum(out.values())


# Theorem 2
B, E_S, SIGMA_G, REG = 22, 2.0**-130, 288, (11, 22)
PARTS = 2.0**35
# The honest load, in hash calls. A part grinds twice, at two calls a try for q_1 and one for q_2. We allow 2^23
# each for its wallet and its aggregator (half a second), and 2^22 for the search among 2^27 keys that decrypts it.
HONEST_T = PARTS * (3 * 2.0**B + 2.0**23 + 2.0**23 + 2.0**22)
HONEST_Q = PARTS * 2 * 2.0**B  # queries q_1 and q_2
# all other queries: the block proofs' trees and grinds, and registrations
HONEST_G = PARTS * 2.0**20
HONEST_LAYERS = 2.0**22 * 2.0**B  # ten years of blocks, each waiting for a grind done in sequence


def collision(sigma, t):  # Lemma 13
    return 4 * ((t + 3) ** 3 + 1) * 2.0**-sigma


def lemma_13(sigma, t):
    return 4 * (t + 2) ** 3 * 2.0**-sigma + 12 * (t + 1) * 2.0 ** (-sigma / 2)


def square_root(sigma, t):
    return sqrt(2 * t**3 * 2.0**-sigma)


class Quantum:
    """The quantities of Theorem 2 for an attacker's budget of time and queries, and a target p*."""

    def __init__(self, budget, target):
        self.target = target
        self.layers = budget + HONEST_LAYERS
        # a test adds about 4,000 gates to a query q_1 or q_2
        self.T = budget + HONEST_T + (budget + HONEST_Q) / 16
        self.q, self.qG = budget + HONEST_Q, budget + HONEST_G
        self.ell = sqrt(32 * 4 * (self.layers + 1) * (self.q + 2) * 2.0**-B / target)
        self.allowed = 1 / (64 * 0.322 * self.ell**2)  # condition 1
        q = self.qG
        self.kappa = (
            8 * q**2 * (sqrt(E_S) + sqrt(q * 2.0**-SIGMA_G)) ** 2
            + 8 * q**2 * (sqrt(e_reg(*REG)) + sqrt(q * 2.0**-256)) ** 2
            + 2 * q * 2.0**-256
            + collision(256, self.T)
            + PARTS * 2.0**-160
        )

    def second(self):
        return 5.7 * self.ell * self.qG * 2.0 ** (-SIGMA_G / 2) <= 2.0**-14

    def third(self, c, sigma1):
        return c(sigma1, (self.ell + 64 / self.target) * self.T) <= 0.02

    def t_star(self, n):
        return 625 * n**2.5 * (1 + 22.4 / sqrt(n)) * self.ell * self.T + 2**16 * self.T / self.target

    def fourth(self, c, n, sigma=512):
        return 3 * n * c(sigma, self.t_star(n)) + collision(sigma, self.t_star(n)) < 0.93


def errors(points, t):
    D = K0 + 3 * t + P
    out = []
    for mu in range(3, 65):
        n, A, L, e2 = code(min(points, 2**16 - 1), t, D, mu)
        out.append(first_error(n, D, L, mu) + e2 if A >= D + P else 1)
    return min(out)


def quantum_set(c, z):
    sigma1 = next(x for x in range(256, 513) if z.third(c, x))
    n = next(x for x in range(2**16, ceil(2**13.7), -1) if z.fourth(c, x))
    t = next(t for t in range(50, 300) if errors(n, t) <= z.allowed)
    # The classical bits use only that e1 and e2 are within the allowance, and L <= 2^127 e1 / (2m + 14).
    return dict(
        mode="Q",
        c=c,
        b=B,
        b0=0,
        sigma1=sigma1,
        K=1,
        sigma=512,
        t=t,
        n=min(n, 2**16 - 1) // t * t,
        points=n,
        e1=z.allowed,
        e2=z.allowed,
        L=z.allowed * 2**127 / (2 * M + 14),
        error=errors(n, t),
        eS=E_S,
        sigmaG=SIGMA_G,
        reg=REG,
    )


MAIN = Quantum(2.0**60, 0.45)
QUANTUM = [quantum_set(c, MAIN) for c in (lemma_13, square_root)]


def budget_for(s, error):
    """log2 of the largest budget, in tenths, at which the set keeps p* + kappa below this error."""
    for tenths in range(600, 0, -1):
        z = Quantum(2.0 ** (tenths / 10), 0.9 * error)
        if (
            z.kappa <= 0.1 * error
            and s["error"] <= z.allowed
            and z.second()
            and z.third(s["c"], s["sigma1"])
            and z.fourth(s["c"], s["points"])
        ):
            return tenths / 10


if __name__ == "__main__":
    print(f"shape: m={M} k0={K0} P={P} R={R}")
    print(f"work factors for 192 bits: 2^{log2(work(192, 1)):.1f} for 2 inputs, 2^{log2(work(192, 128)):.1f} for 129")
    for reg in (9, 16), (11, 22):
        print(f"registration {reg}: e_reg = 2^{log2(e_reg(*reg)):.1f}")

    print("\nTheorem 1")
    for s in CLASSICAL:
        print(
            f"mode {s['mode']}, {s['a'].__name__}: "
            + " ".join(f"{x}={s[x]}" for x in "b sigma1 K sigma t b0 n D A L sigma2 K2 t2 n2 A2 L2".split() if x in s)
        )
        print(f"  {bits(s):.1f} bits")
    mu = 16  # level 1 at rate 1/4: multiplicity mu suffices, since (1 + 1/2mu)^2 > 1 + 1/mu
    degree = 2 * mu + 1
    print(
        f"interpolation: multiplicity {mu}, degree {degree}, 2^{log2(mu * (mu + 1) / 2 * (degree + 1)**2):.1f} steps per symbol"
    )
    print(
        "bits lost to a decoder 16 times as slow: "
        + " ".join(f"{bits(s) - bits(s, 2.0**97 + 2.0**83):.2f}" for s in CLASSICAL)
    )
    first = CLASSICAL[0]
    print("\nThe first set at T = 2^100")
    for name, value in terms(first, 2.0**100 + DECODE, 2.0**100 + DECODE).items():
        print(f"  {name}: {value:.3f}")
    print("The first set with fewer queries, at the best p0")
    for logq in 59, 80, 90:
        print(f"  Q = 2^{logq}: 2^{log2(best_bound(first, logq)):.1f}")
    for s in CLASSICAL[0], CLASSICAL[3]:
        logq = next(x for x in range(1300, 500, -1) if best_bound(s, x / 10) <= 2.0**-20) / 10
        print(f"  the {s['target']}-bit set of mode 1 reaches 2^-20 at Q = 2^{logq:.1f}")
    print(f"eps_wi for 2^37 wallet proofs: 2^{log2(2 * 2.0**37 * 2**16 * 2.0**-256) / 2:.1f}")

    z = MAIN
    assert z.second()
    print("\nTheorem 2, for an ideal function and an attacker with 2^60 time and queries, at p* = 0.45")
    print(
        f"  honest load: time 2^{log2(HONEST_T):.1f}, queries 2^{log2(HONEST_Q):.1f} and 2^{log2(HONEST_G):.1f}, "
        f"layers 2^{log2(HONEST_LAYERS):.0f}"
    )
    print(
        f"  T = 2^{log2(z.T):.2f}, q = 2^{log2(z.q):.2f}, q_G = 2^{log2(z.qG):.2f}, l = 2^{log2(z.ell):.2f}, "
        f"e1 + e2 <= 2^{log2(z.allowed):.2f}, kappa = {z.kappa:.4f}, l T = 2^{log2(z.ell * z.T):.1f}"
    )
    for s in QUANTUM:
        n = s["points"]
        print(
            f"{s['c'].__name__}: least sigma1 = {s['sigma1']}, largest n = {n} = 2^{log2(n):.2f}, "
            f"t* = 2^{log2(z.t_star(n)):.1f}, 0.93/3n = 2^{log2(0.31 / n):.1f}, positions {s['t']}"
        )
        print(
            "  classical bits: "
            + ", ".join(f"{bits(dict(s, a=a)):.1f} ({a.__name__})" for a in (quadratic, work_factor))
        )
        for logp in 5, 10, 20:
            found = budget_for(s, 2.0**-logp)
            print(f"  error 2^-{logp}: " + (f"budget 2^{found:.1f}" if found else "not met at any budget"))
    print(f"kappa for the honest load alone: 2^{log2(Quantum(0, 0.45).kappa):.1f}")
    n = ceil(2**13.7)
    print(f"linear bound t/2^(511/3), at the least n: 3n c(t*) = {3 * n * z.t_star(n) / 2**(511 / 3):.1f}")
    big = Quantum(2.0**128, 0.45)
    for c in lemma_13, square_root:
        sigma = next(x for x in range(512, 2000) if big.fourth(c, 2**16, x))
        print(f"budget 2^128, {c.__name__}: condition 4 at n = 2^16 needs nodes of {sigma} bits")
