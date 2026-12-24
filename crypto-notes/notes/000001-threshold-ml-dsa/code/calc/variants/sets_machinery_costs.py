"""Fields and costs of the profiles of sizes (proofs/other-sets-machinery.md, sections 1 to 3).

Run: python3 sets_machinery_costs.py
"""
from math import ceil, comb, log, log2
from pathlib import Path

from sympy import GF, Poly, factorint, symbols

from _sets_profile import FIVE, FIVE_RUNS, Q, TODAY, TWO

HERE, bad = Path(__file__).resolve().parent, []
E = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "engine"}
exec((HERE / "seed_engine_costs.py").read_text().split('print("1. Controls")')[0], E)
blocks, values, tree, AES = E["blocks"], E["values"], E["tree"], E["CO"].AES
PROFILES = (TWO, TODAY, FIVE, FIVE_RUNS)


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


# ---- 1. fields
def mul(a, b, f, n):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
        if a >> n & 1:
            a ^= f
    return r


def power(e, f, n):
    r, a = 1, 2
    while e:
        if e & 1:
            r = mul(r, a, f, n)
        a, e = mul(a, a, f, n), e >> 1
    return r


KNOWN = (59649589127497217, 5704689200685129054721, 2368179743873, 373200722470799764577, 18446744069414584321, 67280421310721,
         44479210368001, 4278255361, 94455684953484563055991838558081, 4562284561)


def primes(n):
    """The primes of 2^n - 1, by its cyclotomic parts."""
    done, out = {}, set()
    for d in range(1, n + 1):
        if n % d == 0:
            m = 2 ** d - 1
            for e, v in done.items():
                if d % e == 0:
                    m //= v
            done[d] = m
            for p in KNOWN:
                while m % p == 0:
                    m //= p
                    out.add(p)
            out |= set(factorint(m))
    return out


def primitive(n, mid):
    f = 1 << n | 1 | sum(1 << i for i in mid)
    return power(2 ** n - 1, f, n) == 1 and all(power((2 ** n - 1) // p, f, n) != 1 for p in PR[n])


print("1. Fields")
PR = {n: primes(n) for n in (192, 256, 272, 320)}
check("control: x generates the group modulo x^256 + x^10 + x^5 + x^2 + 1, and not modulo x^256 + x^10 + x^5 + x + 1", primitive(256, (10, 5, 2)) and not primitive(256, (10, 5, 1)))
for n in (192, 272, 320):
    mid = next((a, b, c) for a in range(3, 40) for b in range(2, a) for c in range(1, b) if primitive(n, (a, b, c)))
    print(f"     x generates the group modulo x^{n} + x^{mid[0]} + x^{mid[1]} + x^{mid[2]} + 1")
X = symbols("X")
irreducible = lambda d, a, b, p: Poly(X ** d - a * X - b, X, domain=GF(p)).is_irreducible
check("control: X^11 - 2 modulo q and X^26 - X - 9 modulo 1021 are irreducible, X^11 - 1 is not", irreducible(11, 0, 2, Q) and irreducible(26, 1, 9, 1021) and not irreducible(11, 0, 1, Q))
for p, ds in ((Q, (9, 12)), (509, (21, 29, 30)), (1021, (19, 27)), (60392640 * Q + 1, (4,)), (330 * 2 ** 17 * Q + 1, (4,))):
    for d in ds:
        a, b = next((a, b) for a in (0, 1) for b in range(2, 200) if irreducible(d, a, b, p))
        print(f"     modulo {p}: X^{d} - {'X - ' * a}{b}")
PF, PS = 60392640 * Q + 1, 330 * 2 ** 17 * Q + 1
check("a modulus serves its own prime only: X^26 - X - 9 splits modulo 509, X^4 - 31 modulo Serac's prime and X^4 - 7 modulo Frazil's",
      not irreducible(26, 1, 9, 509) and not irreducible(4, 0, 31, PS) and not irreducible(4, 0, 7, PF))


def embeds(n, mid, m, e, i):
    """Is x^(i (2^n - 1) / (2^m - 1)) a root of the modulus e of GF(2^m)?"""
    f = 1 << n | 1 | sum(1 << j for j in mid)
    step, s = i * ((2 ** n - 1) // (2 ** m - 1)), 0
    for j in range(m + 1):
        s ^= power(step * j, f, n) if e >> j & 1 else 0
    return s == 0


SMALL = ((2, 0b111), (4, 0b10011), (8, 0x11b))
check("control: the exponents 1, 1 and 5 embed the small fields at 256 bits, and 5 does not at 192",
      all(embeds(256, (10, 5, 2), m, e, i) for (m, e), i in zip(SMALL, (1, 1, 5))) and not embeds(192, (15, 11, 5), 8, 0x11b, 5))
for n, mid in ((192, (15, 11, 5)), (272, (9, 6, 2)), (320, (4, 3, 1))):
    print(f"     least exponents that embed GF(4), GF(16), GF(256) at {n} bits:", [next(i for i in range(1, 2 ** m) if embeds(n, mid, m, e, i)) for m, e in SMALL])

# ---- 2. errors
print("2. Errors, as base-2 logarithms: a call (all rings, with folds), a tree, a link for each batch, a test; the load of an opened coin")
P = 60392640 * Q + 1
for p in PROFILES:
    r = 1021 if p is TODAY else 509      # the small prime of Yedoma
    call = 14 * (2.0 ** -p.ell + 3 * 2.0 ** -p.ell_ring + Q ** -float(p.degree(Q)) + float(r) ** -p.degree(r) + float(P) ** -p.degree(P))
    parts = (Q ** -float(p.sums(Q)), (Q + 1) * 2.0 ** (23 + p.numbers - p.ell), float(r) ** -p.sums(r))
    test = 2.0 ** (-8 * p.mac) + max(2.0 ** -p.ell, Q ** -float(p.degree(Q)), float(r) ** -p.degree(r))
    assert p.sums(Q) <= p.degree(Q) and p.sums(r) <= p.degree(r)
    least = p.ell + log2(min(parts))
    spare = 2.0 ** (least - 12) / 3 - (2 ** 33 + 8 * p.digest + 9 + p.ell) * log(2)
    repeats = 2 * p.ell - 8 * p.digest - 1
    print(f"     {p.name}, degrees {p.degree(Q)}, {p.degree(r)}, {p.degree(P)}, sums {p.sums(Q)}, {p.sums(r)} at p = {r}: {log2(call):.1f}, {1 - p.ell}, {log2(sum(parts)):.1f}, {log2(test):.1f}; least mean 2^{least:.1f}, 2^{log2(spare):.1f} nats to spare, repeats 2^{repeats}")
    assert spare > 0 and repeats <= 7
    if p is TODAY:
        check("control: a link lies just under the printed 2^-189.9, and the least mean is the printed 2^49", -190 < log2(sum(parts)) < -189.9 and round(least) == 49)
top = 2 ** 17 * (Q - 1) * (2 ** 23 - 1)
check("at 2^17 numbers a quotient fits 40 bits and a gap lies under (q + 1) 2^40", top // Q + 1 < 2 ** 40 and max(top + Q, 2 * (Q - 1) + Q * (2 ** 40 - 2)) < (Q + 1) * 2 ** 40)


# ---- 3. one batch
def batch(p, M, f, products, leaves=0, ring=0, residues=0, flat=False, ring_bits=4):
    """The count of seed_engine_costs.py, with the sizes of a profile."""
    ek, er, ef, n, quot = p.ell / 8, p.ell_ring * ring_bits / 8, p.element(Q), p.sums(Q), 23 + p.numbers
    keys, known = comb(M - 1, f), comb(M - 2, f)
    d = ceil(log2(leaves / M + (23 + quot) * n)) if leaves else 0
    link, coins = (tree(d)[0] * ek + (46 + quot) * n / 8, 2 * ek) if leaves else (0, 0)
    main = blocks(products + M * d)
    rings = [(ek, main)] + [(er, blocks(ring, len(main)))] * bool(ring) + [(ef, blocks(residues, len(main)))] * bool(residues)
    fold, each = sum(e * values(b) for e, b in rings) * (not flat), sum(e for e, _ in rings)
    last, verdict, tested = each * (not flat), each + ef * bool(leaves and not residues), (2 - flat) * each + ef * bool(leaves)
    sent = p.digest + p.mac * (M - 1) + link + coins * (f + 1) / M + fold * (2 * f + 1) / M + last * (f + 1) / M + verdict * (M - 1)
    down = p.digest * (M - 1) + p.mac + (M - 1) * link + coins + fold + last + verdict
    stream = 8 * (link * ((M - 1) * known + keys) + (coins + fold + last + M * tested) * keys)
    tk = E["T256"] * (ceil(p.ell / 64) / 4) ** 1.58
    return sent, down, stream / AES, tk * (leaves * (E["LEAF"] + E["TREE"] / M) + products * (E["FLAT"] if flat else E["FOLD"])), d


print("3. One batch beside its places: kB sent, received; core-seconds for streams (AES) and for products in K")
same = True
for M, f, flat in ((3, 1, False), (5, 2, False), (17, 8, False), (25, 12, False), (4, 1, True), (10, 3, True), (13, 4, True), (25, 8, True)):
    for link in (True, False):
        args = dict(products=2 ** 22, leaves=int(M * 2 ** 18.5) if link else 0, residues=2 ** 14, flat=flat)
        x = E["batch"](M, f, **args)
        y = batch(TODAY, M, f, **args)
        same &= abs(x["sent"] - y[0]) < 1e-6 and abs(x["down"] - y[1]) < 1e-6 and abs(x["stream"] / AES - y[2]) < 1e-9
        print(f"     {M}, {f}, {'no fold' if flat else 'folds'}, {'link' if link else 'no link'} | " +
              " | ".join("%.1f, %.1f; %.2g, %.2g" % (s / 1e3, r / 1e3, a, b) for s, r, a, b, _ in (batch(p, M, f, **args) for p in PROFILES)))
check("control: at current sizes the count is that of the engine's script", same)
check("control: a link of depth 19 takes the printed 12.3 kB", round((tree(19)[0] * 32 + 89 * 9 / 8) / 1e3, 1) == 12.3)
TABLE4 = [(link, *(batch(p, M, f, products=2 ** 22, leaves=int(M * 2 ** 18.5) if link else 0, residues=2 ** 14, flat=flat) for p in (TWO, TODAY, FIVE)))
          for M, f, flat, link in ((5, 2, False, 1), (17, 8, False, 1), (17, 8, False, 0), (13, 4, True, 1), (25, 8, True, 1), (25, 8, True, 0))]
span = lambda v: "%.1f to %.1f%%" % (100 * min(v), 100 * max(v))
print("     on the rows of Table 4 the large profile adds %s with a link and %s with none, sent or received; the lean one saves %s of the bytes sent" % (
    span([big[i] / now[i] - 1 for link, _, now, big in TABLE4 if link for i in (0, 1)]), span([big[i] / now[i] - 1 for link, _, now, big in TABLE4 if not link for i in (0, 1)]),
    span([1 - lean[0] / now[0] for _, lean, now, _ in TABLE4])))
print("     a product in K on three and on five words counts as %.2f and %.2f times one on four, at the assumed exponent 1.58" % tuple(x[3] / TABLE4[0][2][3] for x in (TABLE4[0][1], TABLE4[0][3])))

# ---- 4. set-up
print("4. Set-up: kB sent for seeds, kept; for ciphertexts; for relays, sent and received at most; for signatures, sent and received")
seeds = lambda p, N, f: comb(N, f) * (N - f - 2) * p.key / N + p.digest + p.mac * (N - 1)
check("control: the printed 0.3, 320.9 and 73,221 kB", [round(seeds(TODAY, N, f) / 1e3, 1) for N, f in ((5, 2), (17, 8), (25, 12))] == [0.3, 320.9, 73221.1])
derives = lambda j, a, b: a if (a + b + j) % 2 == 0 else b
for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12)):
    got = max(sum(1 for j in range(N) for o in range(N) if len({j, o, v}) == 3 and derives(j, min(o, v), max(o, v)) != v) for v in range(N))
    row = []
    for p in PROFILES:
        row.append("%.1f, %.1f; %.1f; %.2f, %.2f; %.1f, %.0f" % (
            seeds(p, N, f) / 1e3, comb(N - 1, f) * p.key / 1e3, (N - 1) * p.kem_ct / 1e3, (comb(N - 1, 2) * p.key + (N - 1) * p.mac) / 1e3,
            (got * p.key + (N - 1) * p.mac) / 1e3, (p.claim_sig + (N - 1) * p.digest) / 1e3, (N - 1) * (p.claim_sig + (N - 2) * p.digest) / 1e3))
    print(f"     {N}, {f} | " + " | ".join(row))
print("     among 13 and 25 the large profile adds %.1f and %.1f%% to the seeds sent, and the lean one saves %.1f and %.1f%%" % (
    *(100 * (seeds(FIVE, N, f) / seeds(TODAY, N, f) - 1) for N, f in ((13, 4), (25, 8))), *(100 * (1 - seeds(TWO, N, f) / seeds(TODAY, N, f)) for N, f in ((13, 4), (25, 8)))))
print("5. Ciphertexts that the proof pays for, and their logarithms: as specified; outside one set; relays, all honest approvals and T - f; signed")
for N, f in ((4, 1), (10, 3), (13, 4), (25, 8), (25, 12)):
    c = (N * (N - 1), (N - f) * (N - f - 1), 2 * (N - 1), 2 * (N - f - 1), N - 1, N - f - 1)
    print(f"     {N}, {f}: " + "; ".join(f"{x} ({log2(x):.1f})" for x in c))
print("   by found secrets (classical): relays, all honest approvals and T - f; authentic; under falls, relays and authentic")
for N, f in ((4, 1), (10, 3), (13, 4), (25, 8), (25, 12)):
    c = (N, N - f, N / 2, (N - f) / 2, N * (N - 1) / (N - f - 1), N * (N - 1) / (N - f - 1) / 2)
    print(f"     {N}, {f}: " + "; ".join(f"{x:.1f} ({log2(x):.1f})" for x in c))
print("6. A second scheme: kB of keys that a holder takes and of ciphertexts that it sends, among 4, 13 and 25")
for name, pk, ct in (("FrodoKEM-1344", 21520, 21696), ("mceliece8192128", 1357824, 208)):
    print(f"     {name}: " + "; ".join(f"{(N - 1) * pk / 1e3:.0f}, {(N - 1) * ct / 1e3:.1f}" for N in (4, 13, 25)))
print("7. Among 25 with 8 corrupt: lasting ciphertexts, kB in the record and at a holder: %d, %d; keys for signed set-ups: %d kB; pairs with one of 9 holders: %d of %d" % (
    25 * 24 * 1568 / 1e3 + 0.5, 2 * 24 * 1568 / 1e3 + 0.5, 24 * 2592 / 1e3 + 0.5, comb(25, 2) - comb(16, 2), comb(25, 2)))
raise SystemExit(1 if bad else 0)
