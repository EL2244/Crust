"""Numbers for ideas/walls/generic.md and proofs/generic.md: the whole ML-DSA-65 signer under threshold FHE.

Run:  python3 feasible.py              prints the figures and checks each printed one
      python3 feasible.py --controls   changes constants of the model; each check must then fail. It then changes the
                                       number of attempts alone, and the unit costs alone, and each time exactly the
                                       checks that read them must fail

Nothing here is measured by us. Section 1 is exact arithmetic, and sections 2 and 3 are formulas of the construction.
Section 4 counts the signer as a circuit. Section 5 prices parts of it from published unit costs, each cited where it is
used. Those units come from ring-based schemes with bootstrapping at their authors' own parameters, so no row prices the
proved scheme as written, and no row is a lower bound. Section 6 sizes the proved scheme, for the hash by itself,
and sets the time of the reductions beside the levels.
"""
import random
import subprocess
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, factorial, isqrt, log2

CONTROLS = "--controls" in sys.argv
ONLY = next((a[7:] for a in sys.argv if a.startswith("--only=")), None)  # one control alone: attempts or units
UNIT = 1.2 if ONLY == "units" else 1  # the control raises each published unit by a fifth
failed, reads, count = [], [], 0


def check(name, holds, *uses):
    """uses names the single controls that change this figure."""
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)
    if ONLY in uses:
        reads.append(name)


def near(x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    return float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")


# ---- 1. Lemma 1: N! clears every Lagrange denominator ----
print("1. Lagrange coefficients with nodes and targets in 0, ..., N")


def coefficient(S, i, x):
    """The Lagrange coefficient of the node i of S at the point x."""
    v = Fraction(1)
    for j in S:
        if j != i:
            v *= Fraction(x - j, i - j)
    return v


cases = bad = bad_inverse = fractions = 0
for n in range(1, 11):
    bound = (2 * n) ** n
    clear = factorial(n - 1 if CONTROLS else n)  # the control takes (N - 1)! for N!
    for size in range(1, n + 2):
        for S in combinations(range(n + 1), size):
            for i in S:
                for x in range(n + 1):
                    lam = coefficient(S, i, x)
                    cases += 1
                    fractions += lam.denominator != 1
                    bad += (clear * lam).denominator != 1 or abs(clear * lam) > bound
                if 0 not in S:  # the pairwise mask divides by the coefficient at 0
                    inverse = clear / coefficient(S, i, 0)
                    bad_inverse += inverse.denominator != 1 or abs(inverse) > bound
print(f"   N <= 10: {cases} coefficients, of which {fractions} are fractions")
check("N! lambda is an integer of size at most (2N)^N in every case", bad == 0)
check("so is N!/lambda(0)", bad_inverse == 0)

# ---- 2. The modulus: 4 ((N!)^2 B' + N Lambda B_sm) < P with B_sm = 2^192 T L Lambda B' ----
print("\n2. Bits of P/B' that suffice for statistical flooding, at T = N and with the crude Lambda = (2N)^N")
OUT_BITS = 8 * 3309 + 1  # a signature (FIPS 204, Table 2) and one failure flag
FLOOD = 184 if CONTROLS else 192


def ratio_bits(n, t, rounding=1):
    lam = (2 * n) ** n
    return log2(4 * (factorial(n) ** 2 + n * lam * rounding * 2 ** FLOOD * t * OUT_BITS * lam))


bits = {n: ceil(ratio_bits(n, n)) for n in (25, 100)}
print(f"   L = {OUT_BITS}; N = 25: {bits[25]} bits; N = 100: {bits[100]} bits")
check("501 bits at N = 25 and 1,751 at N = 100", (bits[25], bits[100]) == (501, 1751))
# Rounding: send p_i/N! rounded to a multiple of 2 B_sm and put 2 B_sm in the condition, so P/(2 B_sm) values remain.
SLACK = 64 if CONTROLS else 4  # the factor 4 of the decoding condition
any_t = ceil(log2(SLACK * 25 * 50 ** 25 + 2))
named = ceil(log2(SLACK * 25 + 2))  # a named set needs no factorials: send lambda_i <ct, k_i> + r_i + e_i
named_ratio = ceil(log2(4 * (1 + 25 * 2 * 2 ** FLOOD * OUT_BITS)))
print(f"   rounded answers at N = 25: {any_t} bits per position, {OUT_BITS * any_t / 8e6:.2f} MB; for a named set {named} bits, {OUT_BITS * named / 8e3:.0f} kB")
check("148 bits and 0.49 MB; 7 bits and 23 kB", (any_t, named) == (148, 7) and near(OUT_BITS * any_t / 8e6, 0.49, 2) and round(OUT_BITS * named / 8e3) == 23)
rounded_ratio = ceil(ratio_bits(25, 25, 2))
named_spec = ceil(log2(4 * (1 + 25 * 2 * 2 ** FLOOD * 25 * OUT_BITS)))  # the specification's B_sm, with T = 25 and no Lambda
print(f"   P/B' with rounding: {rounded_ratio} bits; for a named set {named_spec} bits, or {named_ratio} with B_sm = 2^192 L B'")
check("502, 219 and 215 bits", (rounded_ratio, named_spec, named_ratio) == (502, 219, 215))
# A named answer on errors in multiples of (N!)^2 must hide that factor: the term is L (N!)^2 B'/B_sm per request.
void_from = next(n for n in range(2, 400) if factorial(n) ** 2 > 2 ** FLOOD * n * (2 * n) ** n)
void_named = next(n for n in range(2, 400) if factorial(n) ** 2 > 2 ** FLOOD * n)  # with the B_sm of the named format, which has no Lambda
print(f"   named answers on a set-up with the factor (N!)^2: the flooding term passes 1 from N = {void_named}, or from N = {void_from} if B_sm keeps Lambda")
check("void from N = 29, or 79", (void_named, void_from) == (29, 79))


def decode_errors(n, t, named_set):
    """Rounded answers with extreme noise, over all signer sets; the control shrinks the modulus below the condition."""
    rng, b1, bsm, f = random.Random(1), 50, 10 ** 4, factorial(n)
    need = 4 * (b1 + n * 2 * bsm) if named_set else 4 * (f * f * b1 + n * (2 * n) ** n * 2 * bsm)
    p = need // (8 if named_set else 10 ** 4) if CONTROLS else need
    p += 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    errors = 0
    for S in combinations(range(1, n + 1), t):
        lam = {i: coefficient(S, i, 0) for i in S}
        mod = {i: lam[i].numerator * pow(lam[i].denominator, -1, p) % p for i in S}
        for bit in (0, 1) * 20:
            at0 = bit * (p + 1) // 2 + rng.choice((-b1, b1)) * (1 if named_set else f * f)
            poly = [at0] + [rng.randrange(p) for _ in range(t - 1)]
            masks = [rng.randrange(p) for _ in S[1:]]
            masks.append(-sum(masks))
            total = 0
            for i, r in zip(S, masks):
                v = sum(c * i ** k for k, c in enumerate(poly))
                x = (mod[i] * v + r if named_set else v * pow(f, -1, p)) + rng.choice((-bsm, bsm))
                sent = (x % p + bsm) // (2 * bsm) * (2 * bsm)
                total += sent if named_set else mod[i] * f * sent
            errors += (p // 4 < total % p < 3 * p // 4) != bit
    return errors


check("rounded answers decode at 3 of 5, any set", decode_errors(5, 3, False) == 0)
check("rounded answers decode at 3 of 5, named set", decode_errors(5, 3, True) == 0)

# ---- 3. Bellare, Tessaro and Zhu (ePrint 2022/833, Theorem 3.1) lift TS-UF-0 to TS-UF-1 at a factor C(N, T - 1) ----
print("\n3. The most bits that the unmasked form loses to reach TS-UF-1")
loss = {(t, n): log2(comb(n, t if CONTROLS else t - 1)) for t, n in ((17, 25), (67, 100))}
print(f"   17 of 25: {loss[(17, 25)]:.0f} bits; 67 of 100: {loss[(67, 100)]:.0f} bits")
check("21 and 89 bits", (round(loss[(17, 25)]), round(loss[(67, 100)])) == (21, 89))

# ---- 4. The signer as a circuit with no branches ----
print("\n4. One signature of ML-DSA-65 as a circuit")
RATE = 168 if CONTROLS else 136  # bytes that SHAKE256 absorbs or squeezes a permutation; the control takes SHAKE128's
K, ELL = (8, 7) if CONTROLS else (6, 5)  # the control takes ML-DSA-87's shape
ATTEMPTS, BALL_BYTES = 481 if ONLY == "attempts" else 814, 221  # the least bounds that FIPS 204 allows (Appendix C, Table 3)


def perms(in_bytes, out_bytes):
    """Keccak permutations of one call: absorb the padded input, then squeeze."""
    return in_bytes // RATE + 1 + (out_bytes - 1) // RATE


one_mask = perms(64 + 2, 640)  # ExpandMask: 256 coefficients of 20 bits a polynomial
challenge = perms(64 + 128 * K, 48)  # the hash of mu and w1, 4 bits a coefficient
ball = perms(48, BALL_BYTES)
once = perms(32 + 64, 32) + perms(32 + 32 + 64, 64)  # the hedging value from (K', mu), then the seed from (K, rnd, mu)
attempt = ELL * one_mask + challenge + ball
signature = ATTEMPTS * attempt + once
depth = once + one_mask + challenge + ball  # attempts and polynomials run side by side
print(f"   permutations: {ELL * one_mask} mask, {challenge} challenge, {ball} SampleInBall, {attempt} an attempt")
print(f"   {signature} a signature, {depth} of them in sequence")
check("34 an attempt, 27,678 a signature, 16 in sequence", (attempt, signature, depth) == (34, 27678, 16), "attempts")
ands = signature * 24 * 1600  # chi has one AND for each of 1,600 bits in each of 24 rounds
print(f"   {ands / 1e9:.2f} x 10^9 AND gates for the hash of a signature")
check("1.06 x 10^9 AND gates", near(ands / 1e9, 1.06, 3), "attempts")
# Products modulo q by NTT (1,024 butterflies each). A y: ELL NTTs, K ELL pointwise products, K inverse NTTs.
# c s1, c s2 and c t0 with c secret: one NTT, ELL + 2K pointwise products of two secrets and as many inverse NTTs.
public = (ELL + K + 1 + ELL + 2 * K) * 1024 + K * ELL * 256
secret = (ELL + 2 * K) * 256
print(f"   products modulo q an attempt: {public} by public constants, {secret} of two secrets")
check("37,376 and 4,352", (public, secret) == (37376, 4352))

# ---- 5. Prices from published unit costs ----
print("\n5. One party's work for one signature, by part (estimates)")
# Seure and Suvanto, Faster Homomorphic Evaluation of SHA3, FHE.org 2026 poster: one permutation under discrete CKKS in
# 68 s, 8.5 s amortized, on one thread of an M4 Pro, one bootstrap a round, 4.8 GB of keys; 327 s under TFHE
# (Bon, Pointcheval and Rivain, TCHES 2024) on the same machine.
cpu, tfhe, wait = signature * 8.5 * UNIT, signature * 327 * UNIT, depth * 68 * UNIT
print(f"   hash, CKKS on a CPU: {cpu:,.0f} core-seconds ({cpu / 3600:.0f} core-hours); at least {wait / 60:.0f} minutes in sequence")
check("235,000 core-seconds, 65 core-hours, 18 minutes", near(cpu, 235000, 3) and round(cpu / 3600) == 65 and round(wait / 60) == 18, "attempts", "units")
print(f"   hash, TFHE on a CPU: {tfhe:.2e} core-seconds ({tfhe / 86400:.0f} core-days)")
check("9.1 x 10^6 core-seconds, 105 core-days", near(tfhe, 9.1e6, 2) and round(tfhe / 86400) == 105, "attempts", "units")
chain = depth * 24 * 4.8e9 * UNIT
print(f"   one set of keys for each bootstrap in sequence, in place of circular security: {chain / 1e12:.1f} TB or more")
check("1.8 TB", near(chain / 1e12, 1.8, 2), "units")
# Cheon, Choi, Joo and Kim, ePrint 2026/2360, abstract: 3.4 ms a SHAKE256/256 hash, amortized, with neither
# hardware nor batch named there. We take a hash as one permutation.
fast = signature * 3.4e-3 * UNIT
print(f"   hash, at 3.4 ms: {fast:.0f} s on unnamed hardware")
check("94 s", round(fast) == 94, "attempts", "units")
# Park, Passelegue and Stehle (THED), ePrint 2026/638: 1.240 s on an RTX 5090 (introduction)
# for one run of 8 attempts of ML-DSA-44. The hint is made and tested in the clear there. The challenge is hashed in the clear there, so products with c are public and SampleInBall is left out. We scale
# by attempts and by the size of A (6 x 5 against 4 x 4), which is crude and leaves out what a hidden challenge adds.
rest = 1.240 * UNIT * ATTEMPTS / 8 * K * ELL / 16
print(f"   arithmetic and tests, scaled from THED: {rest:.0f} GPU-seconds")
check("237 GPU-seconds", round(rest) == 237, "attempts", "units")
# A shorter circuit, outside the theorem and under the standard's bound: 38 attempts, and a second request when all fail (an attempt passes with chance 1/5.1, Table 1).
short = (38 * attempt + once) * 8.5 * UNIT
again = (1 - 1 / (4.25 if CONTROLS else 5.1)) ** 38
print(f"   with 38 attempts: {short:,.0f} core-seconds for the hash, and a second round with chance {again:.1e}")
check("11,000 core-seconds and 2.5 x 10^-4", near(short, 11000, 2) and near(again, 2.5e-4, 2), "units")

# ---- 6. The scheme as proved: levelled GSW over plain LWE, with no bootstrapping, for the hash by itself ----
print("\n6. The scheme as proved, counting only the hash (rough estimates)")
# A ciphertext is a matrix of n + 1 rows and m = (n + 1) log2 P columns. A product C1 G^-1(C2) multiplies the noise of C1 by
# at most m and that of C2 by the bit in C1. The bound B' must never fail, so we take m and not its square root (the control).
# One level a round: an output bit a + (not b) c reads 33 bits of the round before, 11 for each of a, b and c. A chain of 33
# products, each with one such bit on the left, gives it with noise at most (22 + 11 + 22) m times theirs.
# Gate by gate: a tree of XORs over 11 bits has depth 4, then one AND and one XOR, so 6 levels at a factor 2m and 12 products.
# Dimension: Homomorphic Encryption Standard (ePrint 2019/939), Table 1, uniform secret, error width 3.2, classical attacks:
# n = 32,768 allows log2 q = 880 at 128 bits and 612 at 192. The table is linear in n from 4,096 on, and we extend it so.
ROUNDS, TAIL, SPEED = depth * 24, 19, 1e10  # rounds in sequence; errors cut at six widths; word operations a second


def as_proved(levels, fan, products, log_q, extra=0):
    log_p = 1000.0
    for _ in range(200):
        n = 32768 * UNIT / log_q * log_p
        m = (n + 1) * log_p
        grow = m ** 0.5 if CONTROLS else m
        noise = log2(TAIL * m) + levels * ROUNDS * log2(fan * grow) + log2(log_p)  # fresh noise, levels, the decryption vector
        log_p = 501 + extra + noise
    work = signature * 24 * 1600 * products * (n + 1) * m * m / 2 * log_p / 64 / SPEED
    return noise, log_p, n, (n + 1) * m * log_p / 8, work


size = {}
for name, levels, fan, products in (("one level a round", 1, 55, 33), ("gate by gate", 6, 2, 12)):
    for level, log_q in ((128, 880), (192, 612)):
        size[name, level] = noise, log_p, n, one, work = as_proved(levels, fan, products, log_q)
        print(f"   {name}, {level} bits: B' {noise:,.0f} bits, P {log_p:,.0f} bits, n {n:.1e}, one bit {one:.0e} B, hash {work:.0e} core-seconds")
a, b, c, d = size.values()
check("B' about 15,000 bits at one level a round and 90,000 gate by gate", all(near(x[0], 15000, 2) for x in (a, b)) and all(near(x[0], 90000, 1) for x in (c, d)))
check("at 128 bits: P 15,500 and 91,000 bits, n 5.8 x 10^5 and 3.4 x 10^6, one bit 10^19 and 10^22 B",
      near(a[1], 15500, 3) and near(c[1], 91000, 2) and near(a[2], 5.8e5, 2) and near(c[2], 3.4e6, 2) and near(a[3], 1e19, 1) and near(c[3], 1e22, 1), "units")
check("at 192 bits: n 8.4 x 10^5 and 4.9 x 10^6", near(b[2], 8.4e5, 2) and near(d[2], 4.9e6, 2), "units")
check("at 128 bits: 2 x 10^28 and 3 x 10^32 core-seconds", near(a[4], 2e28, 1) and near(c[4], 3e32, 1), "attempts", "units")
# With 256 bits in a value (proofs/generic.md, section 5) P / B' has 255 more bits, and B' grows with the wider ciphertexts.
more = [[x / y - 1 for x, y in zip(as_proved(*form, 880, 255), as_proved(*form, 880))] for form in ((1, 55, 33), (6, 2, 12))]
print("   256 bits in a value, at 128 bits: " + "; ".join(f"{name}, P {x[1]:+.1%}, n {x[2]:+.1%}, hash {x[4]:+.0%}" for name, x in zip(("one level a round", "gate by gate"), more)))
check("at one level a round, about 2% more on P and n, and a tenth more work", near(more[0][1], 0.02, 1) and near(more[0][2], 0.02, 1) and near(more[0][4], 0.1, 1))
# The time of the reductions (Theorem 1, item 3): each runs one evaluation for each message that is answered. A term at a
# level of x bits is read as time over 2^x, with a word operation as a step, so it is void once the evaluations reach 2^x.
# Products are schoolbook products, and only the hash is counted.
steps = {k: log2(v[4] * SPEED) for k, v in size.items()}
print("   steps of one evaluation, and messages whose evaluations reach the level of LWE: " + "; ".join(f"{name} at {level}, 2^{e:.1f} and 2^{level - e:.1f}" for (name, level), e in steps.items()))
check("2^127.2 and 2^141.0 steps at the n for 128 bits, which is the level of LWE or more",
      [round(steps[k], 1) for k in steps if k[1] == 128] == [127.2, 141.0], "attempts", "units")
check("at the n for 192 bits it is void from 2^63.1 and 2^49.3 messages", [round(192 - steps[k], 1) for k in steps if k[1] == 192] == [63.1, 49.3], "attempts", "units")


def widened(levels, fan, products, level):
    """The sizes at which LWE has the level plus the bits of one evaluation. 1 / log2 q is extended linearly in the level."""
    read = level
    for _ in range(50):
        x = as_proved(levels, fan, products, 1 / (1 / 880 + (read - 128) / 64 * (1 / 612 - 1 / 880)))
        read = level + log2(1 + x[4] * SPEED)
    return read, x[2], read - level, x[1]


wide = [widened(*form, level) for form in ((1, 55, 33), (6, 2, 12)) for level in (128, 192)]
print("   LWE read at the level plus one evaluation, for 128 and 192 bits in each row: " + "; ".join(f"{r:.1f} bits, n {n:.2e}, 2^{e:.1f} steps" for r, n, e, _ in wide))
check("read at 258, 323, 272 and 337 bits: n 1.1 x 10^6, 1.4 x 10^6, 6.9 x 10^6 and 8.5 x 10^6",
      [round(x[0]) for x in wide] == [258, 323, 272, 337] and all(near(x[1], y, 2) for x, y in zip(wide, (1.1e6, 1.4e6, 6.9e6, 8.5e6))), "attempts", "units")
longer = [2 ** (x[2] - e) for x, e in zip(wide, steps.values())]
width = [ceil(log2(n * p)) for n, p in [(x[2], x[1]) for x in size.values()] + [(x[1], x[3]) for x in wide]]
print("   one evaluation takes " + ", ".join(f"{x:.1f}" for x in longer) + f" times as long; n log2 P has {min(width)} to {max(width)} bits over all these sizes")
check("five to nine times as long, and 34 to 40 bits", (round(min(longer)), round(max(longer)), min(width), max(width)) == (5, 9, 34, 40))
# Fixed primitives, in the model Gates of security/margins.md: ML-DSA-65 at 203.8 bits and a hash call at 2^18 gates. A word operation takes 64 gates or more.
core = [203.8 - 6 - x[2] for x in wide[1::2]]
keys = [256 + 18 - 6 - x[2] for x in wide[1::2]]
print("   at the sizes for 192 bits: the evaluations reach the level of ML-DSA-65 at " + ", ".join(f"2^{x:.1f}" for x in core) + " messages; a key of 32 bytes keeps " + ", ".join(f"{x:.1f}" for x in keys) + " bits")
check("2^66.7 and 2^52.6 messages, 136.9 and 122.8 bits", [round(x, 1) for x in core + keys] == [66.7, 52.6, 136.9, 122.8], "attempts", "units")

# ---- 7. An outside evaluator: a signer receives the L ciphertexts that it decrypts ----
print("\n7. What a signer receives from an outside evaluator")
whole = OUT_BITS * (a[2] + 1) * a[1] / 8  # as proved: n + 1 residues for each output bit
packed = [OUT_BITS * bits / 8 for bits in (named_spec, rounded_ratio)]  # packed in a ring: one residue a bit, of more bits than P/B'
print(f"   as proved {whole:.1e} B; packed, more than {packed[0] / 1e6:.2f} MB for a named set and {packed[1] / 1e6:.2f} MB otherwise")
check("30 TB as proved", near(whole, 3e13, 1), "units")
check("packed, 0.72 and 1.66 MB", near(packed[0], 0.72e6, 2) and near(packed[1], 1.66e6, 3))

print(f"\n{count - len(failed)} of {count} checks hold")
if ONLY:
    sys.exit(0 if failed == reads and failed else 1)
singles = [subprocess.run([sys.executable, __file__, "--only=" + c], capture_output=True).returncode for c in ("attempts", "units")] if CONTROLS else []
if CONTROLS:
    print("single controls (attempts, units) break exactly the checks that read them:", singles == [0, 0])
sys.exit(0 if len(failed) == (count if CONTROLS else 0) and not any(singles) else 1)
