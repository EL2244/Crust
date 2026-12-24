"""Lower bounds on the sizes in Section L, at n + 1 = 1024.

The noise condition of Section C asks for (m+1)^d0 < q/4, and the circuit for one gate reads
all n*a bits of the secret, so d0 >= log2(n*a). That fixes the least a = log2 q. Every other
line counts bits or wires that the construction cannot avoid.

The same condition bounds sigma from above, and the last part runs the formula for the primal
attack in conventions.md at that bound, with sigma as the standard deviation.
"""

from math import e, log2, pi, sqrt

n = 1023


def meets_noise_condition(a):
    m = 3 * (n + 1) * a
    return a - 2 > log2(n * a) * log2(m + 1)


a = next(a for a in range(2, 5000) if meets_noise_condition(a))

cell = log2((n + 1) * a)  # bits of a cell
string = 3 * cell  # the third of S that meets the nonzero columns of G
nodes = string  # N: one node for each of those bits, which are wires of Phi
rows = [
    ("a cell, bits", cell),
    ("the string, bits", string),
    ("graph size N, nodes", nodes),
    # The record has one wire, so one cell of the array, for each bit of the outer proof.
    ("array length T, cells (N^2 cells in the proof)", 2 * nodes + cell),
    ("an object, bits", 2 * nodes + 2 * cell),
    ("T if the outer proof had N cells", nodes + cell),
    ("an object in that case, bits", nodes + 2 * cell),
]

print(f"n + 1 = {n + 1}, least a = {a}")
for name, value in rows:
    print(f"log2 of {name}: {value:.2f}")
print(f"log2 eta: {-(n + 1) * a // 2}")


def log_delta(b):
    return log2(b * (pi * b) ** (1 / b) / (2 * pi * e)) / (2 * b - 2)


def reach(b, cell_bits, d):
    """The attack in dimension d succeeds when log2(q / sigma) is at least this, for (n+1)a = cell_bits."""
    return cell_bits / d - (2 * b - d - 1) * log_delta(b) + log2(b) / 2


def dimension(b, cell_bits):
    return max(b, round(sqrt(cell_bits / log_delta(b))))


def ratio(a):
    """A lower bound on log2(q / sigma) at n = 1023, from B*m >= sigma."""
    return 2 + log2(n * a) * log2(3 * (n + 1) * a + 1)


def block_50_succeeds(a):
    c = (n + 1) * a
    d = dimension(50, c)
    assert n + 1 < d <= n + 1 + 3 * c
    return ratio(a) >= reach(50, c, d)


last = next(x for x in range(a, 10**5) if not block_50_succeeds(x)) - 1
print(f"log2(q/sigma) at n = {n}: more than {ratio(a):.2f}")
print(f"block size 50 succeeds for a = {a} to {last}")


def ratio_any_n(c):
    """A lower bound on log2(q / sigma) for every n >= 1 with (n+1)a = c, from B >= sigma and na >= c/2."""
    return 2 + log2(3 * c) + log2(c / 2) * log2(3 * c + 1)


# Cover the cell sizes c = (n+1)a by short intervals [lo, hi], each with one block size and one
# dimension. The noise condition needs a - 2 > log2(na) log2(m+1). Since c/2 is at least a and at
# most na, this rules out cells below 2^6 bits, and it keeps n + 1 = c/a below the dimension.
assert all(c / 2 - 2 <= log2(c / 2) * log2(3 * c + 1) for c in range(2, 2**6))
steps = 1000
k = 6 * steps
while True:
    lo, hi = 2 ** (k / steps), 2 ** ((k + 1) / steps)
    b = 50 if hi < 2**10 else 623
    d = dimension(b, hi)
    assert hi / (log2(lo / 2) * log2(3 * lo + 1)) < d <= 3 * lo
    if ratio_any_n(lo) < reach(b, hi, d):
        break
    k += 1
assert k / steps > 24.5
print(f"a block size below 624 succeeds for every n, up to a cell of 2^{k / steps:.3f} bits")
print(f"log2 of T and of an object at a cell of 2^24.5 bits: {7 * 24.5:.1f}, {8 * 24.5:.1f}")
