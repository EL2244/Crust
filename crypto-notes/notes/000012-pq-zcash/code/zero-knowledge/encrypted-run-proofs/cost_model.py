"""The costs in Section G. Times come from the saved outputs of the kernels, per coefficient of a ring element,
and absolute figures are in cycles at a nominal 3 GHz."""
import re, sys
from functools import cache
from math import ceil, log, log2, sqrt
from pathlib import Path
here = Path(__file__).parent
other = here / "../private-server-proving"
sys.path.insert(0, str(here / "../../shared"))
from lattice_size import lwe_block, core_svp

read = lambda path, pattern: [float(x) for x in re.findall(pattern, path.read_text())]
TICK = 3 / read(other / "client.out", r"counter ([\d.]+)")[0]
sk = lambda pattern: TICK * read(here / "server_kernels.out", pattern)[0]
wide = lambda pattern: TICK * read(other / "wide.out", pattern + r" ([\d.]+)")[0]
FOLD = {16: min(sk(r"G4 ([\d.]+)"), sk(r"G8 ([\d.]+)"), sk(r"G16 ([\d.]+)")), 128: sk(r"ternary128 ([\d.]+)")}
ENC, SUM, HEAD, TRACE, NTT, INTT, EMUL = (sk(p + r" ([\d.]+)") for p in ("iNTT\\+coset", "fold degree 6", "per point", "tr4", r"\| ntt", "intt", "extension"))
MAC = TICK * read(other / "keyswitch.out", r"n=32768 .*mac8 ([\d.]+) c")[0]
HASH = TICK * read(other / "client.out", r"W16 blake3 ([\d.]+)")[0] / 64  # a byte
RAND = TICK * read(other / "client.out", r"14r (\d+)")[0] / 30720         # a byte
n, p, D, e, G, QUERIES, LAST, WRAP = 2 ** 15, 65537, 3, 6, 32, 309, 52.7, 30000
JOIN = 2 * (NTT * 5 / 15 + 1)       # five layers of butterflies and a twist, on both halves of a codeword
COMMIT = ENC + JOIN + 8 * HASH      # a word, at rate 1/2
OPEN = 4 * SUM + e / 16 * COMMIT    # two claims on the message, the fold of the codeword, and the next, shorter codeword
print("Cycles per word:", ", ".join(f"{k} {v:.1f}" for k, v in [("128 ternary folds", FOLD[128]), ("16 monomial folds", FOLD[16]), ("encoding", ENC), ("joining", JOIN),
      ("hashing", 8 * HASH), ("weighted sum", SUM), ("weighted product", HEAD), ("product in the extension", EMUL), ("transform and trace", TRACE), ("opening", OPEN)]))

def count(L, A, out):  # a product with key switch and rescaling, from its transforms and products; L, A and out in words
    T = L + A
    return L * INTT + (D * T - L) * (NTT + L / D * MAC) + 2 * T * D * MAC + 2 * (A * INTT + L * (NTT + A * MAC + 1)) + 4 * L * MAC + 2 * ((L - out) * INTT + out * (NTT + 1))
timed = [(L, TICK * t / count(L, ceil(L / 3), L - 1)) for L, t in zip(read(here / "server_kernels.out", r"L=(\d+) product"), read(here / "server_kernels.out", r"switch (\d+) c/coef")) if L >= 8]
def op(L, A, out):      # the count, scaled to the timed products
    lo = max([x for x in timed if x[0] <= L] or timed[:1]); hi = min([x for x in timed if x[0] >= L] or timed[-1:])
    return count(L, A, out) * (lo[1] + (hi[1] - lo[1]) * (L - lo[0]) / (hi[0] - lo[0]) if hi[0] > lo[0] else lo[1])

median = lambda var: sqrt(n * var * (log(n / 2) - log(log(2))))
BASE = log2(4 * p * median(1 / 12) * (1 + median(2 / 3)))  # q = 4 nu keeps the bound B = 2 nu fixed under B -> B^2/q + nu
par = (here / "parameters.out").read_text()
KEY = float(re.search(r"k = 2: ([\d.]+)", par)[1])          # the certificate bounds |s| by a trace test
rows = [(name, kap, m0, *map(float, re.search(name + r": x [\d.]+, log2 S ([\d.]+), top bits ([\d.]+), log2 Q0 ([\d.]+), added bits ([\d.]+)", par).groups()))
        for name, kap, m0 in (("ternary, keyed", 128, 5000), ("monomial, keyed", 16, 500), ("monomial, key-free", 16, 256))]
print(f"Bits per level without a proof: {BASE:.1f}")

def sumcheck(streams, tables, degree, per_pair):
    """Ordinary rounds; the first j are computed from products of words, at (degree + 1)^j points for 2^j entries."""
    return min(((degree + 1) / 2) ** j * streams + tables * SUM + per_pair * EMUL / 2 ** j for j in range(1, 7))
PRODUCT = sumcheck(3 * HEAD, 4, 2, 14)         # the three products of a triple, per prime
KEYED = sumcheck(2 * D * HEAD, 3 * D, 2, 9 * D)  # the products <K_j, Z>, per prime
FOURTH = sumcheck(HEAD + 1, 2, 4, 14)          # the trace of fourth powers, per row

def generic(bits, primes, l0, entries):
    """The generic argument on one preimage of this many bits per coefficient, in 15-bit limbs over a 100-bit prime."""
    limb = 20 * wide("butterfly") + 26 * HASH + 4 * wide("quadratic product") + wide("derivatives") + primes * e * wide("sum of 15-bit by 30-bit products")
    return bits / 15 * limb + entries * l0 * (TRACE + COMMIT + OPEN + FOURTH)

def level(row, i, top, whole=None):
    """One level of a chain. Moduli count in fractions of words, unless whole gives the bits of every level."""
    name, kap, m0, logS, tb, logQ0, added = row
    b = BASE + added + KEY; Q, Qb = LAST + i * b, LAST + i * BASE; P = (LAST + top * b) / D + logS + 7
    L, out, A, l0, qP = Q / 30, (Q - b) / 30, P / 30, ceil(logQ0 / 30), (P + b) / 30
    plain = op(Qb / 30, (LAST + top * BASE) / D / 30, (Qb - BASE) / 30)
    if whole:
        ours, theirs = whole  # lowest level first, with and without a proof
        primes = lambda qs, j: 2 + sum(ceil(x / 30) for x in qs[:j])
        b, Q, P = ours[i - 1], LAST + sum(ours[:i]), (LAST + sum(ours)) / D + logS + 7
        L, out, A = primes(ours, i), primes(ours, i - 1), ceil(P / 30)
        qP = A + L - out
        plain = op(primes(theirs, i), ceil((LAST + sum(theirs)) / D / 30), primes(theirs, i - 1))
    part = {"evaluation": op(L, A, out) + MAC * (L * L / D / 2 + qP * qP + 2 * qP) + 8 * RAND * (D + 4) + 2 * l0 * TRACE}
    free = D * (L + A) - L if "free" in name else 0; words = 2 * out + 2 * l0 + free
    part["commitment"] = words * (COMMIT + OPEN) - 2 * l0 * INTT
    part["folds"] = (L + 2 * qP + 2) * FOLD[kap]
    part["sumchecks"] = 2 * SUM * (3 * L + 2 * l0 + free) + L * PRODUCT + 2 * out * SUM + 2 * l0 * FOURTH + ((L + A) * KEYED if free else 0)
    keys = 2 * D * (L + A) * OPEN; part["keys"] = keys if free else keys / m0
    one = generic(Q + 2 * (P + b), L + A + l0, l0, D + 4); grown = generic(Q + 2 * (P + b) + (D + 4) * log2(m0) / 2, L + A + l0, l0, D + 4)
    part["generic"] = kap / m0 * (grown + (D + 2) * (L + A) * (NTT + SUM) + (0 if free else (L + A) * KEYED))
    return plain, part, one, words, Q + P, L + 2 * qP + 2

def chain(row, top, whole=None): return [level(row, i, top, whole) for i in range(1, top + 1)]


@cache
def whole_primes(b, most=18, step=4):
    """For each depth, the shortest chain whose levels are products of one or two primes of 28 to 30 bits.
    The bound starts at 2 nu, follows B -> B^2/q + nu with nu = 2^(b - 2), and ends within the last switch's 2^49."""
    nu, sizes = 2 ** (b - 2), [x for j in (1, 2) for x in range(28 * j * step, 30 * j * step + 1)]
    front, best = {0: (2 * nu, [])}, {}
    for depth in range(1, most + 1):
        new = {}
        for used, (B, qs) in front.items():
            for x in sizes:
                after = B * B / 2 ** (x / step) + nu
                if after < 2**64 and after < new.get(used + x, (2**64,))[0]:
                    new[used + x] = (after, [x / step] + qs)
        front, least = {}, 2**64
        for used in sorted(new):  # keep a longer chain only if its bound is lower
            if new[used][0] < least:
                front[used], least = new[used], new[used][0]
        best[depth] = front[min(u for u in front if front[u][0] <= 2**49)][1]
    return best


def fewest_primes(b, top):
    """The fewest primes that a chain of this depth needs, even if all of them have 30 bits."""
    nu = 2 ** (b - 2)
    front = {0: 2 * nu}
    for _ in range(top):
        front = {
            k: min(min(front[k - j], 2**80) ** 2 / 2 ** (30 * j) + nu for j in (1, 2) if k - j in front)
            for k in range(min(front) + 1, max(front) + 3)
        }
    return min(k for k in front if front[k] <= 2**49)


# the bits of the primes that are 1 modulo 2^21, between 2^28 and 2^30, without the last switch's q_0
usable = [c * 2**21 + 1 for c in range(2**7, 2**9) if c != 483]
USABLE = [log2(t) for t in usable if all(t % a for a in range(3, 2**15, 2))]


@cache
def later_rounds(m, d, symbol=4 * e):
    """Bytes to open one codeword over the extension, of 2^m symbols on 2^d points, with the best folding schedule.
    Each round folds by 2^k and halves the domain, at unique decoding and an error of 2^-128."""
    t = ceil(128 / -log2((1 + 2 ** (m - d)) / 2))
    rounds = [t * (symbol * 2**k + 32 * (d - k - log2(t))) + later_rounds(m - k, d - 1) for k in range(1, min(m, 7))]
    return min([symbol * 2**m] + (rounds if m > 6 else []))


LATER, PLAIN = later_rounds(20, 21), whole_primes(BASE)
print(f"The later rounds of an opening: {LATER / 1e6:.2f} MB per prime")
for row in rows:
    b = BASE + row[6] + KEY
    most = lambda cap, d: int(((cap - row[3] - 7) * d / (d + 1) - LAST) / b)
    print(f"{row[0]}: {b:.1f} bits per level; levels within 868 bits: {most(868, 3)} with 3 digits, {most(868, 10)} with 10")
    print(f"  levels within 548 bits: {most(548, 3)} with 3 digits, {most(548, 10)} with 10")
    best = whole_primes(b)
    special = lambda bits: max(bits, 28 * ceil(bits / 30))  # P is a product of such primes too
    need = lambda top, d: LAST + sum(best[top]) + special((LAST + sum(best[top])) / d + row[3] + 7)
    fit = lambda cap, d: max(top for top in best if need(top, d) <= cap)
    ratio = lambda c: sum(sum(x[1].values()) for x in c) / sum(x[0] for x in c)
    print(
        f"  whole primes of 28 to 30 bits: {sum(best[14]) / 14:.1f} bits per level; 14 levels need {need(14, 3):.0f} bits "
        f"and 13 need {need(13, 3):.0f}; levels within 868 bits: {fit(868, 3)} with 3 digits, {fit(868, 10)} with 10 "
        f"({need(fit(868, 10), 10):.0f} bits); within 548 bits: {fit(548, 3)} and {fit(548, 10)}; ratio "
        + ", ".join(f"{ratio(chain(row, t, (best[t], PLAIN[t]))):.1f} on {t} levels" for t in (13, 7))
    )
    for d in (3, 10):
        top = fit(868, d)
        k = fewest_primes(b, top) + ceil(((LAST + sum(best[top])) / d + row[3] + 7) / 30)
        print(f"  {top} levels with {d} digits need {k} primes above the last switch; the smallest usable ones give {LAST + sum(USABLE[:k]):.1f} bits")
    for top in (14, 7):
        c = chain(row, top); plain = sum(x[0] for x in c); tot = sum(sum(x[1].values()) for x in c); Qt = c[-1][4]
        parts = ", ".join(f"{k} {sum(x[1][k] for x in c) / plain:.2f}" for k in c[0][1])
        words = sum(x[3] for x in c) * row[2] + 2 * D * Qt / 30; size = QUERIES * (4 * words / G + (Qt / 30 + ceil(row[5] / 30)) * 32 * (21 - log2(QUERIES)))
        print(f"  {top} levels: modulus {Qt:.0f} bits, {ceil(Qt / 29) + ceil(row[5] / 29)} primes of 29 bits; ratio {tot / plain:.1f} ({parts})")
        print(f"    gamma {sum(x[2] for x in c) / plain:.0f} over the chain, {c[-1][2] / c[-1][0]:.0f} at the top; top operation {c[-1][0]:.0f} a coefficient, {c[-1][0] * n:.1e} in all; "
              f"full batches {tot * n * row[2]:.1e} cycles; 3e10 cycles buy {3e10 / (sum(c[-1][1].values()) * n):.0f} top operations; openings {size / 1e6:.1f} MB, {size / 64 * WRAP:.1e} cycles to hash in a wrap")
        more = LATER * (Qt / 30 + ceil(row[5] / 30))
        print(
            f"    later rounds {more / 1e6:.1f} MB, {(size + more) / 64 * WRAP:.1e} cycles to hash with them; "
            f"memory: preimages {4 * n * row[2] * sum(x[5] for x in c) / 1e9:.0f} GB, rows {4 * n * words / 1e9:.0f} GB"
        )
RANGES = float(re.search(r"ranges, remainder: ([\d.]+)", par)[1])
for top in (13, 7):  # the usual proof: every digit and remainder is committed and checked coefficient by coefficient
    b, plain, tot = BASE + RANGES + KEY, 0, 0; P = (LAST + top * b) / D + 7
    for i in range(1, top + 1):
        L, out, A = (LAST + i * b) / 30, (LAST + (i - 1) * b) / 30, P / 30; plain += op((LAST + i * BASE) / 30, (LAST + top * BASE) / D / 30, (LAST + (i - 1) * BASE) / 30)
        tot += op(L, A, out) + generic(30 * L + 2 * (P + b), L + A, 0, 0) + 2 * out * (COMMIT + OPEN + SUM) + L * PRODUCT + (L + A) * (KEYED + (D + 2) * (NTT + SUM))
    print(f"Range checks on every operation, {top} levels of {b:.1f} bits: modulus {LAST + top * b + P:.0f} bits, ratio {tot / plain:.0f}")
print(f"A limb costs {generic(15, 20, 0, 0):.0f} cycles with 20 primes and {generic(15, 37, 0, 0):.0f} with 37, of which the range check is {wide('derivatives'):.0f}")
row = rows[1]; c = chain(row, 7); low = c[0]
print(f"Fifteen automorphisms in small batches at the lowest level cost {15 * (low[2] + sum(low[1].values())) / (sum(x[0] for x in c) / 7):.0f} average operations, beside {7 * row[2]}")
direct = generic(6 * 9 + 2 * 23, 2, 0, 0); lift = generic(17, c[-1][4] / 30, ceil(row[5] / 30), 1)
print(f"The direct item costs {direct * n:.1e} cycles and a lift item {lift * n:.1e}, or {direct / c[-1][0]:.1f} and {lift / c[-1][0]:.1f} top operations of the 7-level chain")
redraw = lambda r: 8 * RAND * (D + 4) + 2 * ceil(r[5] / 30) * TRACE  # fresh randomness and traces for both remainders
print("A second draw for every remainder would add", ", ".join(f"{top * redraw(r) / sum(x[0] for x in chain(r, top)):.2f}" for r in rows[:2] for top in (14, 7)), "to the keyed ratios")
for top in (14, 7):
    bits = chain(row, top)[-1][4]; words = 16 * 2 * D * bits / 30 * n
    print(f"16 keys for {top} levels: {words * 30 / 16e9:.2f} GB with seeds, exact roots {words * COMMIT:.1e} cycles, codewords {8 * words / 1e9:.1f} GB, {8 * words / 64 * WRAP:.1e} cycles to hash in a wrap")
print(f"Output ciphertext {2 * n * 30 / 8e3:.0f} kB, its subring component and 17 coefficients {(2048 + 17) * 30 / 8e3:.1f} kB")
for shape, lay, pr, size in re.findall(r"verdict (\S+) .*layout ([\d.]+) prove ([\d.]+) .*bytes (\d+)", (other / "client-proofs.out").read_text()):
    print(f"Decryption proof, shape {shape}: layout {float(lay) * TICK:.0f} and proof {float(pr) * TICK:.0f} million cycles, {int(size) / 1e3:.0f} kB")
for calls in (74,):
    m = calls * 336 * 31
    print(f"A spend of {calls} compressions with every product uploaded: {m} words, {m * 17 / 8e6:.1f} MB, at least {ceil(log2(15 * m / 16))} levels, {ceil(log2(m)) + 16 + 1} by powers")
print("Primal block sizes and core-SVP bits, with one deviation for the ternary secret and the noise (geometric mean of 0.82 and 3.2)")
for dim, bits in ((2048, LAST), (n, chain(row, 14)[-1][4]), (n, 868), (n, 548), (4096, LAST)):
    b = lwe_block(dim, dim, 2.0 ** bits, sqrt(3.2 * sqrt(2 / 3))); print(f"  degree {dim}, {bits:.0f} bits: block {b}, {core_svp(b):.0f} bits")
