"""Evaluate the bounds of the tower theorem, with ideal hashes and no loss in any IH_l."""
from math import log2

EPS = 2.0**-132  # round error of the proof system


def reaches(bound, target=0.5):
    """log2 of the number of queries at which an increasing bound reaches the target."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < target else (lo, mid)
    return lo


def birthday(q):
    return q * q / 2.0**257


def supply(q, top, eps=EPS, plain=False, core=0.0):
    """Theorem 0 for events V1 and V2: one birthday term for each use of CR1-CR3 or FOLD, beside the core's calls."""
    cr1, fold = (top + 2, top) if plain else (1, min(top, 1))
    return (top + 1) * (q * eps + birthday(q)) + (cr1 + 2 + fold) * birthday(q + core)


def quantum_rounds(q, top):
    return (top + 1) * 10 * q * q * EPS


def cube(q):
    return 10 * q**3 / 2.0**256


def quantum_collisions(q, top, core=0.0):
    """One term for each level, each of CR1-CR3, and FOLD; the last two kinds count the core's calls."""
    return (top + 1) * cube(q) + (3 + min(top, 1)) * cube(q + core)


# SIG for random functions, from Section F of ladder-hypertree-signatures.
def sig(q):
    return 2.22 * q / 2.0**128 + 2.0**-79.2


def sig_quantum(q):
    return (q / 2.0**62.4) ** 2


print("Supply integrity: log2 Q at which the bound reaches 1/2")
print(" L    plus   plain  eps=2^-128  quantum: rounds  collisions")
for top in (0, 10, 14):
    print(
        f"{top:2d}  {reaches(lambda q: supply(q, top)):6.2f}"
        f"  {reaches(lambda q: supply(q, top, plain=True)):6.2f}"
        f"  {reaches(lambda q: supply(q, top, eps=2.0**-128)):10.2f}"
        f"  {reaches(lambda q: quantum_rounds(q, top)):15.2f}"
        f"  {reaches(lambda q: quantum_collisions(q, top)):10.2f}"
    )

print("\nTheft at L = 14: log2 Q at which the bound reaches 1/2")
print(f"classical {reaches(lambda q: supply(q, 14) + sig(q)):.2f}")
theft = lambda q: quantum_rounds(q, 14) + quantum_collisions(q, 14) + sig_quantum(q)
print(f"quantum   {reaches(theft):.2f}")

print("\nQuantum supply integrity at L = 14: log2 T at which the bound reaches 1/2")
for log_n in (21, 25, 27):
    # Theorem 0-Q with beta = 1, and t_X = 2^31 and k_V = 2^12 from costs.out: Q = T + n (15 t_X + 2 k_V)
    extra = 2.0**log_n * (15 * 2.0**31 + 2 * 2.0**12)
    bound = lambda t: quantum_rounds(t + extra, 14) + quantum_collisions(t + extra, 14)
    figure = f"{reaches(bound):.2f}" if bound(0) < 0.5 else f"already {bound(0):.2f} at T = 0"
    print(f"2^{log_n} parts: {figure}")

print("\nBeside c calls of the core in CR1-CR3, FOLD and SIG: log2 Q at which the bound reaches 1/2")
print(" L  plus, c=2^116  plain, c=2^116  quantum collisions, c=2^78")
for top in (0, 10, 14):
    print(
        f"{top:2d}  {reaches(lambda q: supply(q, top, core=2.0**116)):13.2f}"
        f"  {reaches(lambda q: supply(q, top, plain=True, core=2.0**116)):14.2f}"
        f"  {reaches(lambda q: quantum_collisions(q, top, core=2.0**78)):26.2f}"
    )
print(f"classical theft at L = 14, c=2^116: {reaches(lambda q: supply(q, 14, core=2.0**116) + sig(q + 2.0**116)):.2f}")
# 2^48 calls for the keys and 2^18.4 for each signature, from Section F of ladder-hypertree-signatures
signing = 2.0**48 + 2.0**62 * 2.0**18.4
print(f"2^62 signatures take 2^{log2(signing):.1f} calls")
print(f"quantum CR1-CR3 and FOLD at Q = 2^62 beside them: log2 {log2(4 * cube(2.0**62 + signing)):.2f}")
for log_v in (46, 48, 52):
    checked = lambda q: theft(q) - sig_quantum(q) + sig_quantum(q + 640 * 2.0**log_v)
    print(f"quantum theft with 2^{log_v} checks of 640 calls: {reaches(checked):.2f}")

print("\nHonest work inside the quantum budgets at L = 14")
value = lambda q: quantum_rounds(q, 14) + quantum_collisions(q, 14)
print(f"2^51 mining calls a second spend 2^{reaches(value):.2f} in {2 ** (reaches(value) - 51) / 60:.0f} minutes")
# 2^30.4 units of 2^13 gates, from work.out of tower-quantum-theorem, where a product of words takes 5,253 gates
for name, factor in (("as counted there", 1), ("every gate repriced as a product of words here", 8463 / 5253)):
    part = 30.4 + 13 + log2(factor / 59168)
    print(f"proving, {name}: 2^{part:.1f} compressions a part, 2^{reaches(theft) - part:.1f} parts for theft")
print(f"scanning by 2^30 accounts, one call an output: 2^{reaches(theft) - 30:.1f} outputs for theft")
mined = lambda bound, c=0.0: reaches(lambda t: bound(t + c) - cube(t + c) + cube(t + c + 2.0**83))
print(f"2^83 mining calls in CR3: term at T = 0 {cube(2.0**83):.3f}, theft {mined(theft):.2f}")
for log_n in (21, 25):
    print(f"  supply integrity, 2^{log_n} parts: {mined(value, 2.0**log_n * (15 * 2.0**31 + 2 * 2.0**12)):.2f}")

pp = lambda q: 182 * birthday(q) + 364 * q / 2.0**256
print(f"\nPP: the bound reaches 1 at log2 Q = {reaches(pp, 1):.3f}")
print(f"Round error of a fold of 48 claims: log2 e_f = {log2(47) - 192:.2f}")

print("\nLemma L: room in the trees")
blocks = 126 * 4096 + 512
for scale, slots, depth in (("S", 2**14, 21), ("L", 2**23, 26)):
    print(f"scale {scale}: a tile has fewer than {blocks * slots} keys, against {2 * 3**depth}")
epochs = 3**14 // 15
print(f"covers fit for {epochs} epochs, or {epochs * 4096 * 75 / (365.25 * 86400):.0f} years; the forest for {3**13}")
