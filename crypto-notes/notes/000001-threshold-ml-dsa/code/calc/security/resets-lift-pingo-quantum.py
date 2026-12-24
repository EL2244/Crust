# Terms of the quantum bounds for Pingo with bound pools and for Glaze in the sealed form (proofs/resets-lift-glaze.md).
# Command, from code/: python3 calc/security/resets-lift-pingo-quantum.py
# Part 1 returns the figures of the quantum file as a control. Part 2 prices the bound form under copies.
# Part 3 checks the constants of the proof. Part 4 prices the seals of Glaze, beside the bound for the plain form that variants/glaze_quantum_terms.py computes.
# Part 5 plays a later read of disks on Glaze.
import hashlib
import random
from importlib.util import module_from_spec, spec_from_file_location
from math import ceil, comb, floor, log2
from pathlib import Path

from mpmath import mp, mpf

spec = spec_from_file_location("glaze", Path(__file__).resolve().parent.parent / "variants" / "glaze_quantum_terms.py")
glaze = module_from_spec(spec)
spec.loader.exec_module(glaze)
mp.prec = 400
two = lambda e: mpf(2)**e
lg = lambda x: float(mp.log(x, 2))
rt = mp.sqrt
pi = mp.pi
DELTA = two(-512)
PRIME = two(255) - 19
up = lambda x: ceil(10 * x - 1e-6) / 10
down = lambda x: floor(10 * x + 1e-6) / 10


def chain(q, d, n, eps, w):
    s = q + n
    a = 2 * rt(d * q) * (rt(eps) + rt((w + 2) * s * DELTA)) + n * rt(2 * s * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def pingo(q, d, n=two(104), parties=25, f=8, active=17, r0=1, r=1, m=1, qn=two(64), qa=two(72), qs=two(64), kem=0, bound=True, wide=False):
    """All terms in queries, with the advantages of the core and the terms that read no call at zero.
    bound=False gives the plain theorem. wide=True gives the variant with values same of 64 bytes."""
    s, u, t = q + n, d * q * two(-256), {}
    ell, places = 4 * f * qa + 2 * f, r0 * parties * (parties - 1)
    m32 = 1 if wide else m
    t["x1"] = 2 * rt(2 * r0 * u) + 2 * rt(d * q * n * DELTA) + 2 * rt(r * u)
    t["x2"] = 2 * rt((m32 if bound else 1) * d * q / PRIME)
    t["pad"] = 2 * pi * rt(3 * s * DELTA) * (rt(d * q) + n)
    t["ext"] = 8 * s * rt(ell * DELTA)
    t["set"] = rt(s * two(-256)) + rt(2 * s * DELTA) + rt(s * (qa if bound else qn) * DELTA)
    t["col"] = 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA
    t["bind"] = (pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    t["luck"] = chain(q, d, n, 14 * two(-256), 47) + chain(q, d, n, two(-254), 5)
    t["seed"] = 2 * (2 * rt(d * q * parties * r0 * DELTA) + rt((n + parties * r0) * parties * r0 * DELTA))**2
    search = (rt(n) + 2 * rt(d * q))**2 * DELTA
    if bound:
        t["e1"] = (2 * r0 + 2 * r + 3 * m32 + 2) * n * two(-256) + max(r0, m, two(80)) * search + n * n * two(-509) + n * two(-247) + r * two(160 - 385)
        tests = n * two(-256)
    else:
        t["e1"] = (2 * r0 + 2 * r + 3) * n * two(-256) + r0 * search + n * n * two(-509)
        tests = 0
    v = t["luck"] + tests + 2 * rt(9 * s * qs * active * two(-508)) + t["ext"]**2
    y = (rt(v + t["bind"] + t["set"]**2) + t["ext"] + t["set"])**2
    t["all"] = t["seed"] + t["col"] + places * kem + (rt(t["e1"] + r * y) + t["x1"] + t["x2"] + t["pad"])**2
    return t


def void(d, **k):
    lo, hi = 60.0, 256.0 - d - 3.01
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if pingo(two(mid), two(d), **k)["all"] < 1 else (lo, mid)
    return lo


print("1. Control: the plain theorem at Q = 2^128, n = 2^104, 17 of 25, one run; the quantum file prints -87.9, -55.9, -23.9 and 261 u")
plain = [up(lg(pingo(two(128), two(d), bound=False)["all"])) for d in (32, 64, 96)]
units = round(float(pingo(two(128), two(64), bound=False)["all"] / two(-64)))
print("   found:", plain, units)
assert plain == [-87.9, -55.9, -23.9] and units == 261
wrong = up(lg(pingo(two(128), two(64), bound=False, r=2)["all"]))
print("   with two keys in place of one the figure at D = 2^64 must move:", wrong)
assert wrong != -55.9

print("2. The bound form under copies at Q = 2^128, 17 of 25, one run string of each party. R; m | D | x1^2; x2^2 | e1 | all | void from | values same of 64 bytes: all | R times the search among challenges")
for r, lm in ((1, 0), (25, 0), (25, 16), (25, 32), (25, 48)):
    for d in (32, 64):
        t = pingo(two(128), two(d), r=r, m=two(lm))
        w = pingo(two(128), two(d), r=r, m=two(lm), wide=True)
        print(f"   {r}; 2^{lm} | 2^{d} | {lg(t['x1']**2):.1f}; {lg(t['x2']**2):.1f} | {lg(t['e1']):.1f} | {up(lg(t['all']))} | 2^{down(void(d, r=r, m=two(lm)))} | {up(lg(w['all']))} | {d + 128 - 225 + log2(r):.1f}")
same = round(float(pingo(two(128), two(64))["all"] / two(-64)))
print("   with no copy, in units of DQ 2^-256:", same)
assert same == 261
sums = lambda n: [up(lg(pingo(two(128), two(d), n=n, r=r, m=two(lm))["all"])) for d in (32, 64, 96) for r, lm in ((1, 0), (25, 0), (25, 32))]
print("   nine sums are the same at n = 2^120 and 2^128:", [sums(two(e)) == sums(two(104)) for e in (120, 128)], "; at n = 2^150 they must move:", sums(two(150)) != sums(two(104)))
assert sums(two(150)) != sums(two(104))
cross = lambda r: next(e / 10 for e in range(0, 800) if 4 * two(e / 10) / PRIME > r * two(-225))
print("   x2^2 passes R times the search among challenges from log2 m =", cross(1), "at R = 1 and", cross(25), "at R = 25")
kem = 4 * two(-64)
print("   ML-KEM priced by a search, D = 2^64: no copy", up(lg(pingo(two(128), two(64), kem=kem)["all"])), "; R = 25", up(lg(pingo(two(128), two(64), r=25, kem=kem)["all"])))

print("3. Constants")
rows = ((5, 5, 2), (5, 7, 2), (5, 9, 2), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8))
share = max(max((t - 1) / ceil((64 + 32 * (t - 1)) / 64), (n - 1) / ceil((64 + 32 * (n - 1)) / 64)) for t, n, f in rows)
print("   fields of 32 bytes for each 64 bytes of an input under seal or veil, at most:", round(share, 3), "; under 2^256/P:", bool(share <= two(256) / PRIME))
assert share <= 2 <= two(256) / PRIME
print("   a slot that counts once for the whole input must pass this share:", max(n - 1 for t, n, f in rows) > 2)
ok = all(1 + 2 * a + mpf(3) / 2 * b + c * two(256) / PRIME + c / 2 + 1 <= 2 * a + 2 * b + 3 * c + 2 for a in (1, 2, 2**20) for b in (1, 25, 2**30) for c in (1, 2, 2**40))
print("   the classical parts of the four levels, equal strings and tests sum to at most (2 R0 + 2 R + 3 m + 2) n 2^-256:", ok)
assert ok and not (1 + 2 + mpf(3) / 2 + 2**40 * two(256) / PRIME + 2**39 + 1 <= 2 + 2 + 2 * 2**40 + 2)
print("   terms in n^2 2^-512: level 2, equal roots, equal strings of 64 bytes, equal digests, early lists, builds, states:", 1 + 0.5 + 0.5 + 0.5 + 1 + 0.5 + 0.5, "<= 8")
print("   longer strings of level 4: 2^80 of 48 bytes and 2^128 of 64 bytes stay under 1/P:", bool(two(80 - 384) < 1 / PRIME and two(128 - 512) < 1 / PRIME), "; 2^130 of 48 bytes must not:", bool(two(130 - 384) < 1 / PRIME))
assert two(80 - 384) < 1 / PRIME < two(130 - 384)
print("   field values: 9 * 19 * 2^-255 = 2^%.2f <= 2^-247; equal seeds: 2^%.1f <= 2^-233" % (lg(9 * 19 * two(-255)), log2(comb(25, 16)) - 257))
assert 9 * 19 * two(-255) <= two(-247) and log2(comb(25, 16)) - 257 <= -233


PLAIN = glaze.terms(two(128), two(64))["all"]  # Theorem 1 of proofs/glaze-quantum.md at 228 bits, Q = 2^128 and D = 2^64, with the advantages at zero


def seals(q, d, calls, signers, draws, digest, plain=0, cross=False):
    """The bound of Theorem 11 beside the plain bound, or its cross term alone."""
    c = signers * calls
    e = c / (two(256) - c) + calls**2 * two(-257) + 4 * (2 * rt(2 * d * q) + rt(2 * calls))**2 * (q + 2 * calls) * two(-digest)
    eps = max(draws * two(-256), 1 / (two(256) - c))
    x = 2 * rt(d * q * two(-256)) + 2 * rt(d * q * eps)
    return 2 * x * rt(plain + e) if cross else (rt(plain + e) + x)**2


print("4. Glaze: the terms of the compiler at Q = 2^128, 2^72 honest calls, 20 signers. D | draws of one party | digests of 48 bytes; of 64 bytes")
for d in (32, 64):
    for lv in (0, 24, 32, 64):
        print(f"   2^{d} | 2^{lv} |", "; ".join(str(min(0.0, up(lg(seals(two(128), two(d), two(72), 20, two(lv), b))))) for b in (384, 512)))
one = seals(two(128), two(64), 0, 20, 1, 4096)
print("   control: with no call and no collision the two searches give 16 DQ 2^-256:", round(float(one / two(-64)), 3))
assert round(float(one / two(-64))) == 16 and round(float(seals(two(128), two(64), 0, 20, 4, 4096) / two(-64))) != 16
reach = lambda aim: next(e / 10 for e in range(0, 900) if seals(two(128), two(64), two(72), 20, two(e / 10), 512) > aim)
print(f"   at D = 2^64 and digests of 64 bytes the terms alone pass the plain bound 2^{lg(PLAIN):.1f} from log2 of the draws =", reach(PLAIN), "and 1 from", reach(1))
beside = lambda lv, digest, cross=False: seals(two(128), two(64), two(72), 20, two(lv), digest, PLAIN, cross)
print("   beside the plain bound, the cross term at one draw, digests of 48 bytes; of 64 bytes:", "; ".join(f"{lg(beside(0, b, True)):.1f}" for b in (384, 512)))
print("   bits that the compiler adds to the plain bound at 1, 2^16, 2^20, 2^24, 2^27 and 2^32 draws, digests of 64 bytes:", ", ".join(f"{lg(beside(lv, 512) / PLAIN):.2f}" for lv in (0, 16, 20, 24, 27, 32)),
      "; one bit from log2 of the draws =", next(e / 10 for e in range(0, 900) if beside(e / 10, 512) > 2 * PLAIN))
assert beside(24, 512) < 2 * PLAIN < beside(25, 512) and beside(26, 512) < 4 * PLAIN < beside(27, 512)
print("   bits for a guess, log2 C(N, f) / C(T - 1, f), at f = T - 1, T - 2, T - 3:",
      {f"{t} of {n}": [round(log2(comb(n, f) / comb(t - 1, f)), 1) for f in (t - 1, t - 2, t - 3)] for t, n in ((5, 7), (8, 8), (7, 10), (11, 15), (14, 20))})

print("5. Glaze: one copy after the first request of the list, a recorded branch, and disks that are read later")
P44 = 2**44 - 17
H = lambda *a, n=32: hashlib.shake_256(repr(a).encode()).digest(n)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
pack = lambda v: b"".join(x.to_bytes(6, "little") for x in v)
unpack = lambda b: [int.from_bytes(b[i:i + 6], "little") for i in range(0, len(b), 6)]


def play(seed, signers=8, attempts=36, unread=0, linked=False, copied=True):
    g = random.Random(seed)
    i = 0
    disk = {j: g.randbytes(32) for j in range(1, signers)}  # the lasting pair keys of the compiler
    link = {j: g.randbytes(32) if linked else b"" for j in disk}  # secrets of a period, erased before the read
    tag = lambda key, extra, j, node: H("tag", H("key", key, extra), j, i, node)

    def pool():
        return [g.randrange(P44) for _ in range(attempts)], [[g.randrange(P44) for _ in range(4)] for _ in range(attempts)]

    def sealed(state, node, toss):
        e, mu = state
        body = pack([(mu[k][c] + toss[c] * e[k]) % P44 for k in range(attempts) for c in range(4)])
        key = bytes(32)
        for j in disk:
            key = xor(key, tag(disk[j], link[j], j, node))
        return xor(body, H("seal", node, i, key, n=len(body)))

    def toss_of(node):
        return [int.from_bytes(H("toss", node, c, n=16), "little") % P44 for c in range(4)]

    state = pool()
    true, other = H("node", "true list", seed), H("node", "list of the coordinator", seed)
    first = sealed(state, true, toss_of(true))
    key = bytes(32)
    for j in disk:  # all signers tag the true node, so this seal opens in the run
        key = xor(key, tag(disk[j], link[j], j, true))
    a = unpack(xor(first, H("seal", true, i, key, n=len(first))))
    second = sealed(state if copied else pool(), other, toss_of(other))  # nobody else tags this node
    key = bytes(32)
    for j in disk:  # later: the disks are read
        key = xor(key, tag(disk[j] if j > unread else bytes(32), b"", j, other))
    b = unpack(xor(second, H("seal", other, i, key, n=len(second))))
    step = pow((toss_of(true)[0] - toss_of(other)[0]) % P44, -1, P44)
    return sum((a[4 * k] - b[4 * k]) * step % P44 == state[0][k] for k in range(attempts))


runs = {"all other disks read": {}, "one disk stays unread": {"unread": 1}, "link keys, erased": {"linked": True}, "no copy, a new pool": {"copied": False}}
found = {name: [play(s, **k) for s in range(5)] for name, k in runs.items()}
for name, x in found.items():
    print(f"   {name}: shares of E found among 36, on five seeds: {x}")
assert found["all other disks read"] == [36] * 5 and all(x == [0] * 5 for name, x in found.items() if name != "all other disks read")
