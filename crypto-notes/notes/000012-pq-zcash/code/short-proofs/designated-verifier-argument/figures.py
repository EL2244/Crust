# The gate counts, error terms, bytes and server times of Section 11, from the saved outputs of the other programs.
import re
from math import ceil, log, log2, sqrt
from statistics import median

read = lambda name: open(name).read()
KEYS, POINT, CT = map(int, re.search(r"keys (\d+), point (\d+), ciphertext (\d+)", read("eval.out")).groups())
MODULI = re.search(r"under each secret: (.*)", read("eval.out"))[1].split()
PRODUCT = int(read("product_gates.out").split()[-1])
time = {}
for name, value in re.findall(r"^(\w+) ([\d.]+)$", read("times.out"), re.M):
    time.setdefault(name, []).append(float(value))
time = {name: median(values) for name, values in time.items()}
TACHYON = int(
    re.search(r"three new notes: body \d+, with txid (\d+)", read("../../shared/tachyon-sizes/tachyon_sizes.out"))[1]
)
K, U, COHORT = len(MODULI), 7500, 32
COPY, GATE, WORD = 13, 28, 21
NU, A = COPY + GATE, COPY + WORD

print("One copy of the circuit")
SHAPE = "10,49,1,1,8,0,224,6,13,35,18,4,12,25,18"
counts = read("../blake3-leaf-proof/counts.out").split("leaf " + SHAPE)[1]
calls, plain, dots, aux = map(
    int, re.search(r"hash: (\d+), mul: (\d+), dot: (\d+), lin: \d+, aux: (\d+)", counts).groups()
)
# of that shape; each row has 3 tables for a product, 17 for a dot gate and 1 linear table
blocks, words, rows = 896, 196, 4 * 896
succinct = plain + 8 * dots
# a table of column weights, and an inner product for each of three matrices
v1 = 4 * 2**14
# weights of the words that glue may read, of the rows, one product a row, small tables
v2 = blocks * (words - 166) + 2**12 + 21 * rows + 2**12
# one gate for each bit of an equation, with four linear equations for each call
checks = 192 * (plain + dots + 4 * calls)
gates = calls * 192 * 64 + (succinct + v1 + v2) * PRODUCT + checks
# a whole block for each call, a bit for each gate, the words outside blocks
bits = calls * 256 * 64 + (succinct + v1 + v2) * PRODUCT + aux * 64
print(
    f"  {calls} hash calls; products: succinct verifier {succinct}, v1 {v1}, v2 {v2}, in all {succinct + v1 + v2}; gates for equations {checks}"
)
print(
    f"  gates {gates:.3g} of 2^{GATE} = {2**GATE:.3g}; witness bits {bits:.3g} of 148 * 2^{WORD} = {148 * 2**WORD:.3g}"
)
print(
    f"  hash calls alone, for the block: 2^{log2(U * calls * 193 * 64):.1f} bits; the trace: 2^{log2(148 * 2**A):.1f} bits"
)
assert gates <= 2**GATE and bits <= 148 * 2**WORD and U <= 2**COPY


def kappa(bits, a, k, xi):
    n, B = 2.0**bits, xi / (xi - 1)
    return (
        sum(sqrt(xi * (a - i + 1) / n) for i in range(2, a + 1))
        + sum(B / n + B * ((a - i) / n) ** (k / 3) for i in range(1, a + 1))
        + 11.6 * sqrt(a / n)
    )


def closed(bits, a, k):
    return (a + 12) * sqrt(a / 2.0**bits) + 2 * a * (a / 2.0**bits) ** (k / 3)


def statistical(bits, a, k):
    th = 2.0 ** (5 - bits / 2)
    assert (
        kappa(bits, a, k, 2) <= closed(bits, a, k)
        and 2**a >= 100 * bits * log(2)
        and 2 ** (8 + a - bits) <= th <= 1 / a
    )
    return 4 * min(kappa(bits, a, k, xi) for xi in (2, 4, 16, 256, 65536)) + th + 1024 / th / 2.0**bits


print("Fields and constants")
for p in (149, 293):
    print(f"  order of 2 mod {p}:", next(i for i in range(1, p) if pow(2, i, p) == 1))
print("  2^74 mod 149:", pow(2, 74, 149))
assert 2.04 * sqrt(32) < 11.6 and 2 * 488 + 26 <= 1024 and 102768 * 64 + 10**4 + 84 < 2**23
for N in (128, 256, 2**20):  # the Chernoff exponents of Lemma 6 and Theorem 11
    assert (0.2 * N - 0.6) ** 2 / (3.8 * N + 0.6) >= N / 100
    assert (5 * N - 1) ** 2 / (16 * (11 * N + 1)) >= N / 30
    assert (0.5 * N - 0.5) ** 2 / (3.5 * N + 0.5) >= N / 100
print(f"  blocks in ten years 2^{log2(10 * 365.25 * 86400 / 75):.2f}")

print("Bytes, k = 2")
inner = lambda nu, a, bits: 2 * nu + 2 + ceil(log2(bits)) + 2 * a + 1
walks = lambda a, b, L, k=2: k + (k + 1) * ((a - L) // b) * (2**b - 1) + 2**L - k - 1
print(f"  nu = {NU}, a = {A}: {inner(NU, A, 148)} elements in the inner protocol; ciphertext {CT}, keys {KEYS}")
for b, L in ((1, 3), (2, 4), (3, 4)):
    if (A - L) % b == 0:
        print(
            f"  b = {b}, L = {L}: down {CT + 180 + 18.5 * (inner(NU, A, 148) + walks(A, b, L)):.0f}, round trips {(A - L) // b + 1}, up {POINT * (A - L) // 31 + 18.5 * (A - L) + 36 + 32:.0f}"
        )
down = CT + 180 + 18.5 * (inner(NU, A, 148) + walks(A, 1, 3))
half, last = 9472 * int(MODULI[0]) // 8, 16 * 6 * 148 * 14 // 8
print(
    f"  no oracle: down {CT + 9.25 * (2 * NU + 2) + 18.5 * (8 + 2 * 31 + 2 * 31 + 2 + 8 - 3):.0f}, round trips {1 + NU + 1 + 8 + 31}, "
    f"up {POINT + half + 9.25 * 2 * NU + 18.5 * (9 + 2 * A + 31):.0f}, uniform half {half}, keys {2 * KEYS + 5 * last}"
)
print(f"  revealing z': {31 * 18.5:.0f}; each doubling of the circuit: {7 * 18.5:.0f} down, {POINT / 31 + 18.5:.0f} up")
print(f"  292-bit field, a = {A - 1}, elements only: {36.5 * (inner(NU, A - 1, 292) + walks(A - 1, 1, 3)):.0f}")
print(
    f"  bodies at 350 and {TACHYON} bytes: {U * 350 / 1e6:.1f} and {U * TACHYON / 1e6:.1f} MB; wallet proofs {U * time['wallet_bytes'] / 1e6:.0f} MB; "
    f"largest saving {(370e3 - down) / (U * 350 + 370e3):.3f}"
)

print("Server, core-seconds per validator and block, for a cohort of 32")
products = (32 + 26, 64 + 49, 512 + 272, 65536 + 4096)
rest = (
    148 * 2**A * time["bit_sum_ns"]
    + (2 * 148**2 * 2**WORD + 2 * 2**A) * time["pass_ns"]
    + 5 * 148 * 2**WORD * time["product_ns"]
) * 1e-9
work = {
    "expansion": time["unpack_s"] + sum(n * time[f"level{i + 1}_ms"] for i, n in enumerate(products)) * 1e-3,
    "transforms, shared": 2 ** (A - 6) * time["transform_us"] * 1e-6 / COHORT,
    "scan": 2 ** (A - 6) * time["scan_shared_us"] * 1e-6,
    "fold and shrink": (4096 * time["fold_ms"] + time["shrink_ms"]) * 1e-3,
    "zero check, shared": 2**NU * time["zero_check_ns"] * 1e-9 / COHORT,
    "rest of the inner protocol, shared": rest / COHORT,
    "walks": 3 * 2**A * time["pass_ns"] * 1e-9,
}
for name, t in work.items():
    print(f"  {name}: {t:.1f}")
total = sum(work.values())
print(
    f"  total {total:.0f}; cohort {COHORT * total:.0f}, or {COHORT * total / 75:.0f} cores; cycles at 2.9 GHz 2^{log2(total * 2.9e9):.1f}"
)
print(f"  checking the wallet proofs directly {U * time['wallet_verify_ms'] * 1e-3:.0f}")
print(
    f"  the validator's {(3 * 2**GATE + 148 * 2**WORD) / 2**GATE:.1f} * 2^{GATE} products {(3 * 2**GATE + 148 * 2**WORD) * time['product_ns'] * 1e-9:.0f}"
)
print(
    f"  TB: trace {2**A * 18.5 / 1e12:.2f}, selectors {COHORT * products[3] * 2 * 9472 * 8 / 1e12:.2f}, transformed plaintexts {2**(A - 6) * 9472 * 8 / 1e12:.0f}, "
    f"tables of the zero check {3 * 2**NU / 8e12:.1f} as bits and {3 * 2**(NU - 5) * 24 / 1e12:.1f} after five rounds"
)

print("One slot (log2)")
for bits, a, k in ((148, A, 1), (148, A, 2), (292, A - 1, 2)):
    print(f"  {bits}-bit field, a = {a}, k = {k}: statistical term {log2(statistical(bits, a, k)):.2f}")
N, th, F, stat = 2**A, 2.0**-69, 2.0**148, statistical(148, A, 2)
print(f"  4 kappa at xi = 2: {log2(4 * kappa(148, A, 2, 2)):.2f}")
print(f"  no oracle, with the inner error: {log2(stat + 4.2 * (3 * NU / 2.0**74 + 10 / F)):.2f}")
print(f"  Fiat-Shamir term per key and query: {log2(4.2 * 2 / F):.1f}")

print("Ten years")
for f0, l1 in ((63, 16), (520, 16), (520, 10), (2**22, 16)):
    M0 = ceil(2**22 / 2**l1) + f0 + 1
    S = M0 * 2**l1
    print(
        f"  f0 = {f0}, S1 = 2^{l1}: M0 = 2^{log2(M0):.1f}, S = 2^{log2(S):.1f}, statistical term 2^{log2(S * stat):.2f}, "
        f"Fiat-Shamir bits {log2(F / (4.2 * 2 * M0)):.1f}, tree bits {(288 - log2(8.4 * M0)) / 2:.1f} "
        f"({(256 - log2(8.4 * M0)) / 2:.1f} at 256), keys {KEYS * M0 / 2**22 / 1e3:.1f} kB per block"
    )
factor, S, window = 4 * K**2 * 3 * N * log(1 / th), 2**23, ceil(log2(total * 2.9e9))
print(
    f"  K = {K}, S = 2^23: factor of the rerun times 2^{log2(factor):.1f}, 4 K^2 S 2^{log2(4 * K**2 * S):.1f}, seed term 2^{log2(S + 128) - 256:.0f} Q"
)
print(f"  the hiding term loses {log2(S * factor):.1f} bits, or {log2(factor):.1f} at a constant rate with phi = 1/2")
print(
    f"  at 2^{window} steps per window it is 2^({log2(factor * S) + window:.1f} - s), equal to the statistical term at s = {log2(factor / stat) + window:.1f}"
)

print(
    f"  without the serial rule: Fiat-Shamir bits {log2(F / (4.2 * 2 * S)):.2f}, tree bits {(288 - log2(8.4 * S)) / 2:.2f}"
)
print(
    f"  longest test of Theorem 8: 2^{log2(3 * N / th):.1f} reruns, 2^{log2(3 * N / th) + window:.1f} steps; "
    f"coefficients under s_1: {31 * 148} a session, 2^{log2(31 * 148 * 2**16):.1f} a key"
)
wide = log2(4 * K**2 * 3 * 2 ** (A - 1) * log(2.0 ** (146 - 5))) + window
print(
    f"  292-bit field, a = {A - 1}: hiding term 2^({wide:.1f} - s) per slot, "
    f"equal to the statistical term at s = {wide - log2(statistical(292, A - 1, 2)):.1f}"
)

print("The ledger (log2)")
Np = ceil(time["wallet_bytes"] * 8 / 148)
N1 = A * (Np + 3) + 1
print(
    f"  margins of the side conditions: Theorem 8(b) {-log2(26 * S * 3 * N / th / F):.1f}, "
    f"Theorem 11 {-log2(S * 13 * U * N1 / th * (1e4 * U * U / th + 1) / F**2):.1f}"
)
print(f"  supply: loss {log2(4 * (3 * N + 3)):.1f}, keyed hash at 2^-40 {log2(1 + 40 * log(2)):.1f} more")
print(
    f"  theft, N' = {Np}: N1 {log2(N1):.1f}, mean reruns {log2(3 * N1 * U):.1f}, loss {log2(4 * (3 * N1 * U + 3)):.1f}, "
    f"small term {log2(2**23 * U**3 / (th * F)**2):.1f}, factor of the rerun times {log2(4 * K**2 * (12 * U * U + 3) * N1 * log(1 / th)):.1f}"
)
print(f"  cap of 2^64 signatures, per query {log2(3 * N1 * U + 3) - 64:.1f}; spends in ten years {log2(U * 2**22):.1f}")
print(f"  longest test of Theorem 11: {log2((12 * U * U + 3) * N1 / th):.1f} runs")
t, supply, theft = window + 22, log2(4 * (3 * N + 3)), log2(4 * (3 * N1 * U + 3))
print(
    f"  at t = {t} and lambda = 128: supply {supply + t - 128:.1f}, theft {theft + t - 128:.1f}; "
    f"supply is below the statistical term from lambda = {ceil(supply + t - log2(S * stat))}"
)
longest = int(re.search(SHAPE + r": largest (\d+)", read("../blake3-leaf-proof/bounds.out"))[1])
loss = lambda n, u: (log2(3 * n * u + 3), log2((12 * u * u + 3) * n))
for name, n, u in (
    (f"U = {2**COPY}", N1, 2**COPY),
    (f"a proof of {longest} bytes", A * (ceil(longest * 8 / 148) + 3) + 1, U),
):
    more = [x - y for x, y in zip(loss(n, u), loss(N1, U))]
    print(f"  theft with {name}: the loss grows by {more[0]:.2f}, the factor by {more[1]:.2f}")
