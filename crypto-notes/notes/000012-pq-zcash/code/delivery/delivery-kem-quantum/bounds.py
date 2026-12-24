"""Evaluate the quantum bounds of notes/delivery/delivery-kem-quantum.md."""

from collections import namedtuple
from math import log2, sqrt

P, P_SEED, E_CHI = 2.0**-256, 2.0**-247, 2.0**-193
OURS = {"L34": 2**-278.6, "L35": 2**-204.3}
MLKEM = {"ML-KEM-1024": 2**-174.8, "ML-KEM-768": 2**-164.8, "ML-KEM-512": 2**-138.8}
# Core-SVP block sizes of the sender's instance. For ML-KEM-512 this is the key's, which is at least as large.
BLOCK = {"L34": 624, "L35": 860, "ML-KEM-1024": 877, "ML-KEM-768": 625, "ML-KEM-512": 405}

# n counts addresses, challenges, slots and notes; B counts closes.
# factor is 2 where Theorem 5 doubles the term. depth None means D = T.
Counts = namedtuple("Counts", "nW n m qD l B factor depth")
DESIGN = Counts(2**30, 2**40, 1, 2**74, 2**76, 2**46, 2, None)
SHALLOW = DESIGN._replace(depth=2**40)
LARGE = Counts(2**64, 2**64, 2**10, 2**128, 2**64, 2**70, 1, None)
WALLET = Counts(1, 2**20, 1, 2**20, 2**20, 2**26, 1, None)


def guess_dk(c, D, T):
    return 2 * sqrt(D * T * c.nW * P) + 4 * sqrt(D * (T + c.n) * c.m * P_SEED)


def guess_mk(c, D, T):
    return 2 * sqrt(D * T * P) * (sqrt(8 * c.nW) + 6.32 * sqrt(c.n))


def rows(mu, D, T):
    """The leading term of K(mu)."""
    return 2 * sqrt(D * T * mu * P)


def k3(mu, c, D, T):
    """All of K(mu), with its closes and halts."""
    return rows(mu, D, T) + c.B * sqrt(4 * T * P) + (2 * c.B * (c.B + c.l) + c.l * mu) * P


def guess_design(c, D, T):
    """K(3n) + K(2n) + K(5n + U) + K(n), and the prover's seeds."""
    return sum(rows(mu, D, T) for mu in (3 * c.n, 2 * c.n, 5 * c.n + c.nW, c.n, c.n))


def failure(keys, delta, eta=lambda c: 0):
    def term(c, D, T):
        e = keys(c) * delta
        return (2 * sqrt(D * T * e) + sqrt((2 * c.n + c.l) * e + eta(c))) ** 2

    return term


def failure_dk(delta):
    return failure(lambda c: c.nW * c.n, delta)


def failure_fixed(delta):
    return failure(lambda c: c.n, delta)


def failure_mk(delta):
    return failure(lambda c: 8 * c.nW, delta, lambda c: c.qD * P)


def chosen_d(delta):
    return lambda c, D, T: (
        2 * (2 * sqrt(D * T) + sqrt(2 * c.n)) ** 2 * (sqrt(c.nW * delta) + E_CHI) + c.nW * E_CHI + c.nW**2 * 2.0**-128
    )


def xi(c):
    return (8 * c.nW) ** 2 * 2.0**-183


def kappa(c, D, T):
    t = T + 3 * c.n + 25
    return xi(c) + (sqrt(8 * t**3 * P / 3) + 15 * sqrt(c.qD * t * P)) ** 2


def root_form(c, D, T):
    return 2 * sqrt(D) * rows(5 * c.n, D, T)


def closes_circ(c, D, T):
    return 2 * sqrt(D) * c.B * sqrt(4 * T * P)


def closes_dk(c, D, T):
    return 2 * sqrt(T + c.l + c.n) * (sqrt(c.n * P) + sqrt(c.n * P_SEED))


def closes_mk(c, D, T):
    return 2 * sqrt(17 * c.n * 5 * (T + c.l + 16 * c.qD) * P)


def closes_ke(c, D, T):
    return 5 * c.n * sqrt(2 * (T + c.l) * P)


def rooted_dk(b, hybrids):
    """2 sqrt(D A_S'), with an advantage modelled as time T (T + qD) over the quantum core-SVP cost."""
    return lambda c, D, T: 2 * sqrt(1.09 * D * hybrids(c) * T * (T + c.qD) / 2 ** (0.265 * b))


def rooted_mk(b, hybrids, quadratic=True):
    """2 sqrt(3 D c'), at time T (T + l') or T + l'."""

    def term(c, D, T):
        time = (T if quadratic else 1) * (T + c.l + 16 * c.qD)
        return 2 * sqrt(3 * D * hybrids(c) * time / 2 ** (0.265 * b))

    return term


def value(term, c, T):
    return c.factor * term(c, min(T, c.depth or T), T)


def bits(term, c):
    """log2 of the T at which the term reaches 1, with T1 = T and D1 = D."""
    if value(term, c, 1) >= 1:
        return "vacuous"
    lo, hi = 0.0, 256.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if value(term, c, 2**mid) < 1 else (lo, mid)
    return f"{lo:.2f}"


def line(name, *cells):
    print(f"{name:48}" + "".join(f"{x:>12}" for x in cells))


def row(name, term, doubled=True):
    columns = (DESIGN, SHALLOW, LARGE, WALLET)
    line(name, *(bits(term, c if doubled else c._replace(factor=1)) for c in columns))


def at_fixed_queries(name, term, doubled=True):
    design = DESIGN if doubled else DESIGN._replace(factor=1)
    cases = ((design, 2**64), (design, 0), (LARGE, 2**64), (LARGE, 0))
    values = [value(term, c, T) for c, T in cases]
    line(name, *(f"{log2(v):.2f}" if v < 1 else "vacuous" for v in values))


line("log2 T at which a term reaches 1", "design", "D = 2^40", "counts 2^64", "one wallet")
row("guessing secrets, L34 or L35", guess_dk)
row("guessing secrets, MK", guess_mk)
row("  whole design, L34 or L35", lambda *a: guess_design(*a) + guess_dk(*a))
row("  whole design, MK", lambda *a: guess_design(*a) + guess_mk(*a))
for name, delta in OURS.items():
    row(f"failure, {name}", failure_dk(delta))
    row("  owners fixed in advance", failure_fixed(delta))
for name, delta in MLKEM.items():
    row(f"failure, MK on {name}", failure_mk(delta))
for name, delta in OURS.items():
    row(f"chosen diversifier, {name} (not doubled)", chosen_d(delta), False)
line("kappa", bits(kappa, DESIGN), "", bits(kappa, LARGE))
line(
    "binding of MK, 12 D T^2 p (not doubled)", "", bits(lambda c, D, T: 12 * D * T * T * P, SHALLOW._replace(factor=1))
)
row("Lemma S", lambda c, D, T: rows(c.n, D, T))
row("Theorem KE and circ, root form", root_form)
line("  one note", "", "", "", bits(root_form, WALLET._replace(n=1)))
row("  closes of circ", closes_circ)
line("circ with e_P = K(5n)", bits(lambda c, D, T: 2 * sqrt(D * k3(5 * c.n, c, D, T)), DESIGN))
for name, delta in OURS.items():
    line(f"classical failure, {name}", bits(lambda c, D, T: (T + c.n) * c.nW * c.n * delta, DESIGN))
for name, delta in OURS.items():
    line(f"classical, chosen diversifier, {name}", "", "", "", bits(lambda c, D, T: T * T * delta / 2, WALLET))
for versions in (1, 2**40):
    line(
        f"salt, 2^{log2(versions):.0f} versions at an anchor",
        bits(lambda c, D, T: 2 * sqrt(D * T * versions * 2.0**-128) + 2 * sqrt(T * c.n * 2.0**-128), DESIGN),
    )
for name, delta in OURS.items():
    line(f"chosen key seed, {name} (sketch)", "", "", "", bits(lambda c, D, T: 12 * D * T * delta ** (1 / 3), WALLET))
for name, delta in MLKEM.items():
    line(f"chosen detection key, MK on {name}", "", "", "", bits(lambda c, D, T: 8 * D * T * sqrt(128 * delta), WALLET))
for name in OURS:
    row(f"rooted Module-LWE, {name}", rooted_dk(BLOCK[name], lambda c: c.n * c.n))
    row("  payments spread over the keys", rooted_dk(BLOCK[name], lambda c: c.n))
for name in MLKEM:
    row(f"rooted Module-LWE, MK on {name}", rooted_mk(BLOCK[name], lambda c: 8 * c.nW * c.n))
    row("  payments spread over the keys", rooted_mk(BLOCK[name], lambda c: max(c.n, 8 * c.nW)))
    row("  time T + l'", rooted_mk(BLOCK[name], lambda c: 8 * c.nW * c.n, False))

print()
line("log2 of a term", "design", "design", "counts 2^64", "counts 2^64")
line("", "T1 = 2^64", "T1 = 0", "T1 = 2^64", "T1 = 0")
at_fixed_queries("closes, L34 or L35", closes_dk)
at_fixed_queries("closes, MK", closes_mk)
at_fixed_queries("closes, Theorem KE", closes_ke)
line("closes of circ, root form, D = 2^40", f"{log2(value(closes_circ, SHALLOW, 2**64)):.2f}")
at_fixed_queries("2 xi", lambda c, D, T: 2 * xi(c))
at_fixed_queries("kappa (not doubled)", kappa, False)
at_fixed_queries("  all trials under chosen keys (not doubled)", lambda c, D, T: kappa(c, D, T + 24 * c.qD), False)
for name, delta in OURS.items():
    at_fixed_queries(f"failure, {name}", failure_dk(delta))
    at_fixed_queries("  owners fixed in advance", failure_fixed(delta))
for name, delta in MLKEM.items():
    at_fixed_queries(f"failure, MK on {name}", failure_mk(delta))
