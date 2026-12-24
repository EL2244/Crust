"""The attack of proofs/stateless-four-signing.md on slots that hash the ciphertext alone, on one polynomial at full size.

Run:  python3 four_unnamed_slots.py   (about a minute)

The dealer is corrupt and holds two pair keys with the second evaluator, one in each of two states, which share their key with the first
evaluator. For each list that holds the nonce it sends one ciphertext to both states, and reads the XOR of their first messages to the first
evaluator. Plan 1 on the nonce side, rounds 0 and 1 only. One control puts the name of the key in the slot, and another the MAC of the link.
The challenge of an attempt is drawn at weight 49, and psi is given as step 7 shows it.
"""
import cmath
import hashlib
import random
import sys

q, N, LISTS, KEYS = 8380417, 256, 24, 4
WIDTHS = [2, 3, 3, 3, 3, 3]
OPENS = [(0, "G"), (1, "P"), (2, "G"), (2, "P"), (3, "P"), (4, "G"), (4, "P"), (5, "P")]  # exchange 1 of plan 1
LOW = [sum(WIDTHS[:d]) for d in range(6)]
PARITY = [bin(x).count("1") & 1 for x in range(256)]
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def F(n, *x):
    return hashlib.shake_256(repr(x).encode()).digest(n)


def form(u, kind, rho):
    """The coefficients of the monomials 1 to 2^u - 1 in G or P of a digit, as the bits of an integer."""
    t = [int(a + rho >= 2**u) if kind == "G" else int(a + rho == 2**u - 1) for a in range(2**u)]
    for i in range(u):
        for s in range(2**u):
            if s >> i & 1:
                t[s] ^= t[s ^ 1 << i]
    return sum(t[s] << s for s in range(1, 2**u))


CO = {(u, k): [form(u, k, rho) for rho in range(2**u)] for u in (2, 3) for k in "GP"}


def halves(dealt, b):
    """Halves (2) of the monomials of each digit, from 41 dealt bits: carries 1 to 19, then monomials. b holds the bits of I_B."""
    out, at = [], 19
    for d, u in enumerate(WIDTHS):
        m = 0
        for s in range(1, 2**u):
            if s & (s - 1) == 0:
                i = LOW[d] + s.bit_length() - 1
                bit = (b >> i & 1) ^ (dealt >> (i - 1) & 1 if i else 0)
            else:
                bit, at = dealt >> at & 1, at + 1
            m |= bit << s
        out.append(m)
    return out


def words(raw, n):
    return [int.from_bytes(raw[n * c:n * c + n], "little") for c in range(N)]


def second_evaluator(key, v0, ct, ib, r, hidden, slot):
    """Opens the deal under its key, and gives its ciphertext of exchange 1, one byte for a coordinate."""
    more = {"bare": b"", "name": F(64, "name", key), "MAC": F(32, key, "link", v0, ct)}[slot]
    v1 = F(64, "V", v0, F(64, "slot", more, ct))
    pad0, mask, pad1 = words(F(6 * N, key, "pad", v0), 6), F(N, "seed B", "adder", v1), F(N, hidden, "pad", v1)
    out = []
    for c in range(N):
        h = halves(ct[c] ^ pad0[c], ib[c])
        share = sum(PARITY[CO[WIDTHS[d], k][r[c] >> LOW[d] & 2**WIDTHS[d] - 1] & h[d]] << j for j, (d, k) in enumerate(OPENS))
        out.append(share ^ mask[c] ^ pad1[c])
    return out


def read_index(nu, ib, r, slot):
    """The dealer's view: the low 17 bits of r for each coordinate, or None where no single value fits."""
    left = [[set(range(2**u)) for u in WIDTHS] for _ in range(N)]
    for n in range(LISTS):
        v0 = F(64, "V0", nu, n)
        ct = words(F(6 * N, "any bytes", v0), 6)
        one, two = (second_evaluator(k, v0, ct, ib, r, b"hidden", slot) for k in (b"first key", b"second key"))
        pads = [words(F(6 * N, k, "pad", v0), 6) for k in (b"first key", b"second key")]
        for c in range(N):
            delta, seen = halves(pads[0][c] ^ pads[1][c], 0), one[c] ^ two[c]
            for j, (d, k) in enumerate(OPENS):
                left[c][d] = {x for x in left[c][d] if PARITY[CO[WIDTHS[d], k][x] & delta[d]] == seen >> j & 1}
    return [sum(min(s) << LOW[d] for d, s in enumerate(x)) if all(len(s) == 1 for s in x) else None for x in left]


ROOT = [cmath.exp(1j * cmath.pi * k / N) for k in range(2 * N)]


def transform(a):
    return [sum(x * ROOT[(2 * k + 1) * i % (2 * N)] for i, x in enumerate(a) if x) for k in range(N)]


def solve(rows):
    """Least squares for s from pairs (c, an estimate of c s), root by root, and rounding."""
    hat = [(transform(c), transform(y)) for c, y in rows]
    s = [sum(c[k].conjugate() * y[k] for c, y in hat) / sum(abs(c[k])**2 for c, _ in hat) for k in range(N)]
    return [round((sum(s[k] * ROOT[-(2 * k + 1) * i % (2 * N)] for k in range(N)) / N).real) for i in range(N)]


def times(c, s):
    out = [0] * N
    for i, x in enumerate(c):
        if x:
            for j, y in enumerate(s):
                out[(i + j) % N] += x * y if i + j < N else -x * y
    return out


def play(seed, slot, nonces):
    rng = random.Random(seed)
    s, rows, read = [rng.randint(-4, 4) for _ in range(N)], [], 0
    for nu in range(nonces):
        x = [[rng.randrange(8 * q) for _ in range(N)] for _ in range(4)]  # pieces of D (hidden), E1, E2 and O
        index = [[2**17 * v // q for v in p] for p in x]
        r = [(index[0][i] + index[3][i] + 1) % 2**20 for i in range(N)]
        low = read_index((seed, nu), index[1], r, slot)
        read += sum(low[i] == r[i] % 2**17 for i in range(N))
        c = [0] * N
        for i in rng.sample(range(N), 49):
            c[i] = rng.choice((-1, 1))
        psi = [(sum(p[i] for p in x) + 8 * v) % q for i, v in enumerate(times(c, s))]
        y = []
        for i in range(N):
            t = ((low[i] or 0) - 1 - index[3][i]) % 2**17
            y.append(((psi[i] - sum(p[i] for p in x[1:]) - (t + 0.5) * q / 2**17 + q / 2) % q - q / 2) / 8)
        rows.append((c, y))
    return read, [sum(a != b for a, b in zip(solve(rows[:n]), s)) for n in (6, 12) if n <= nonces]


check("the shown coefficients tell the values of each digit apart",
      all(len({tuple(CO[u, k][x] & (~2 if d == 0 else ~0) for e, k in OPENS if e == d) for x in range(2**u)}) == 2**u for d, u in enumerate(WIDTHS)))
runs = [play(k, "bare", 12) for k in range(KEYS)]
check("the ciphertext alone: 24 lists give the low 17 bits of r at %d of %d coordinates" % (sum(a for a, _ in runs), KEYS * 12 * N), all(a == 12 * N for a, _ in runs))
print("     wrong coefficients of 256, for each key, from 6 and from 12 nonces:", [b for _, b in runs])
check("the ciphertext alone: 6 nonces give the polynomial of s1 for each of %d keys" % KEYS, all(b == [0, 0] for _, b in runs))
for slot in ("name", "MAC"):
    read, wrong = play(0, slot, 6)
    check("with the %s: the low 17 bits at %d of %d coordinates, and %d wrong coefficients of 256" % (slot, read, 6 * N, wrong[0]), read == 0 and wrong[0] > 200)
sys.exit(1 if bad else 0)
