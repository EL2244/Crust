#!/usr/bin/env python3
"""Checks and figures for proofs/ogive-as-specified.md.
Run, from code/: python3 calc/security/ogive-as-specified.py      (it imports code/ogive/reference; about two minutes)

Part 1 lists the lengths of the inputs that the games program. Part 2 records all labels in whole runs of the reference.
Part 3 gives the degrees of the check. Part 4 prices short streams and masks. Part 5 compares rows. Part 6 sums the bounds."""
import importlib
import sys
from fractions import Fraction as Fr
from math import ceil, comb, e, log, log2
from pathlib import Path

code = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(code / "ogive" / "reference")]
group, pools, proof, check = map(importlib.import_module, "group pools proof check".split())
fips, suites = importlib.import_module("fips"), importlib.import_module("suites")
word = lambda ok: "pass" if ok else "fail"
fr = lambda *parts: 64 + sum(8 + p for p in parts)
lg = lambda x: log2(x.numerator) - log2(x.denominator)

print("Part 1. Inputs that a game programs, beside challenge inputs")
SET = {"dkg/rho": {fr(64, 32 * N) for N in range(3, 17)}, "dkg/image": {fr(64, 2, 48)}, "commit": {fr(64, 64, 2, 2, 2, 48)},
       "shift": {fr(96, 64, 2), fr(64, 64, 2)}, "mask": {fr(64, 2, 32)},
       "begin": {282}, "chain": {217}, "show": {208}, "body": {186}, "slot": {226}, "across": {176}, "start": {176}, "key": {195}}
for tag, sizes in SET.items():
    print(f"{tag}: {sorted(sizes)}")
print(f"none has 48 or 832 bytes: {word(not {48, 832} & set().union(*SET.values()))}; control, dkg/rho would need N = {(832 - 144) / 32}")

print("\nPart 2. Whole runs of the reference")
seen, plain = {}, set()
real = fips.shake256


def record(data):
    if data[:5] == b"rime/" or data[:6] == b"ogive/":
        seen.setdefault(data[:64].rstrip(b"\0").decode().split("/", 2)[2], set()).add(len(data))
    elif data[:7] != b"harness":
        plain.add(len(data))
    return real(data)


fips.shake256 = record
for form, number, T, N, team in (0, 1, 2, 3, 0), (0, 12, 3, 5, 0), (1, 13, 3, 4, 3), (2, 15, 4, 5, 13), (2, 16, 3, 4, 5):
    w, sig = check.World("as specified"), None
    w.key(form, number, T, N, team)
    w.S = next(S for S in range(2**N) if w.g.serves(S))
    w.approvers = sum(1 << i - 1 for i in group.members(w.S)[:T])
    o = w.pool(32, 64)
    w.c.stock(o, 24)
    while not sig and w.c.free and (form or o.counter < o.K):
        sig = w.c.list(o, w.approvers, (12, 5, 4, 3 * (form == 2)), b"ctx", b"a message")
    print(f"form {group.FORMS[form].decode()}, row {number}, {T} approvers, N = {N}: signed {word(bool(sig))}")
fips.shake256 = real
print(f"labels met: {len(seen)}; the least input under a label has {min(min(x) for x in seen.values())} bytes")
seen["dkg/image"].discard(fr(64, 2, 0))  # the reference forms and drops an empty pad at a party that deals nothing
print(f"lengths under the labels of part 1 agree: {word(all(seen[t] <= SET[t] for t in SET))}")
READ = {"key generation": "identity description run draw dkg/draw dkg/coin dkg/deal view entry round dkg/rho pair pad tag give dkg/pairkey "
                          "root/key id piece/key piece dkg/image public group mac box certify",
        "pools": "toss pool coins common pool/bit pool/blind pool/pad pool/mac pool/seen pool/salt pool/first pool/second proof coin",
        "blocks": "token commit content nonce first round score-pad dither accept link",
        "lists": "list half across opened shift stage veil zero row hide cancel claim call asked cover blind mask "
                 "mate start begin key body show chain slot fill"}
named = set(" ".join(READ.values()).split())
print(f"each label met is one of the {len(named)} that the text lists, and each listed label is met: {word(set(seen) == named)}")

print("\nPart 3. The check of a pool. g, bits | gates, products | kits | blocks of levels 2 to 5 | largest degree")
worst = 0
for g, nb in (3, 6), (4, 7):
    c = pools.circuit(g, nb, 2)
    products = sum(len(x.products) for x in c.gates)
    for kits in range(16, 4097, 16):
        L = proof.sizes(kits // 16 * 2 * products)
        top = max(30, 2 * max(L[:3]) - 2, 2 * L[3])
        worst = max(worst, top)
    print(f"{g}, {nb} | {len(c.gates)}, {products} | {kits} | {L} | {top}")
print(f"over all sizes the degree is at most {worst}, so a call lifts with chance 2^{lg(Fr(worst, 2**256 - 2**16)):.2f}: under 2^-250 {word(worst < 64)}")

print("\nPart 4. Short streams and masks, in log2")
tail = lambda n, k, p: sum(comb(n, r) * p**r * (1 - p)**(n - r) for r in range(k))  # fewer than k of n are accepted


def ball(tau, size):
    room = size - 8 - tau
    mass = [Fr(1)] + [Fr(0)] * room
    for i in range(256 - tau, 256):
        no, new = Fr(255 - i, 256), []
        for r in range(room + 1):
            new.append(mass[r] * (1 - no) + (new[r - 1] * no if r else 0))
        mass = new
    return 1 - sum(mass)


shift, cap, poly = tail(3072, 1280, Fr(9, 16)), ball(49, 256), tail(336, 256, Fr(fips.q, 2**23))
print(f"a shift runs out {lg(shift):.2f}; SampleInBall at 256 bytes {lg(cap):.2f}; a polynomial of ExpandA at 336 candidates {lg(poly):.1f}")
print(f"a pad runs out {lg(tail(1100, 768, Fr(242, 256))):.1f} at L = 22 and {lg(tail(1100, 768, Fr(240, 256))):.1f} at L = 24")
print(f"shift under -180, both caps under -425: {word(lg(shift) < -180 and max(lg(cap), lg(poly)) < -425)}")
a, p = 2**14, 2**20 - 3
low, over = divmod(2**80, p)
up, down = Fr((low + 1) * p, 2**80) - 1, Fr(low * p, 2**80) - 1  # relative errors of the two masses
square = (over * up**2 + (p - over) * down**2) / p
mask = lg(square) + log2(a / 2) + 0.01  # the divergence is at most a/2 times the mean square, times e^(a 2^-60)
print(f"ten bytes modulo p' at the order 2^14: {mask:.2f}, under -105.1 {word(mask < -105.1)}")
p0, es = 0.9885, 1 + 2.0**-108
print(f"2,330 trials fail among two pairs: {2330 * log2(1 - p0 * (1 - 2.0**-70) / (8 * es)):.1f}; 2^20 among three signers: {2**20 * log2(1 - 0.38 * 0.008 / 8):.1f}")

print("\nPart 5. Rows 13 to 16 against Rime's rows for 2 of 2")
byte = {s.byte: s for s in suites.SUITES.values()}
for number, suite in (13, 1), (14, 5), (15, 1), (16, 5):
    r, P = group.row(number), suites.params(byte[suite], 2, 2)
    x = P.places[0]
    same = (r.V, r.lnMZ, r.nom, r.tilt, r.off, r.nb, r.vp) == (x.V, x.lnMZ, x.nom, P.tilt, P.off, x.nb, P.vp) and P.L == 1
    print(f"row {number}, parameter set {suite}: all values but hid agree {word(same)}; hid {r.hid} and {P.hid}; K = {P.K}")

print("\nPart 6. The bounds with all advantages at zero, in log2, for one run at each party and 2^64 pools")
add = lambda *x: max(x) + log2(sum(2.0**(y - max(x)) for y in x))
ORDER = dict(zip(range(1, 13), ((144, 2.03), (136, 2.11), (128, 2.20), (200, 1.64), (184, 1.69), (176, 1.74),
                                (144, 2.04), (136, 2.12), (128, 2.19), (200, 1.61), (184, 1.73), (176, 1.77))))  # order and bits lost
Qp, out = 64, 1 - 2.0**-14


def front(Qh, N, late):
    once = add(log2(late) + 2 * Qh - 513, log2(N * N + 2.0**Qh * (N - 1 + (N + 0.01) * N)) - 256)
    spec = add(log2(3 * N) - 256, log2(3) + Qp - 384, Qh - 425)
    return once, spec, add(Qh - 256, 2 * log2(N - 1) - 512), add(-219, -540)


def three(number, Qh, Qa=70):
    N, grid, (order, lost) = group.ROWS[number][0], number > 6, ORDER[number]
    pool = add(1 + Qp + Qh - 384, add(log2(3) + Qh, 3 + Qp) - 256, add(Qh, log2(18) + Qp) - 250)
    e3 = add(Qa - 197, Qa + 20 - 700) if grid else Qa - 197
    core = add(Qa + add(Qh, 12 + Qa) - 830, Qa + 2 - 200, lost + 0.005 - 204 / order + e3 * (1 - 1 / order))
    return add(*front(Qh, N, 7), pool, Qh + add(-384, -254), 0.002 / log(2) + core * out)


def two(number, Qh, N):
    Qa = 64 + log2(12 if number % 2 else 9)
    e3 = add(Qa - 443, Qa + 20 - 700) if number > 14 else Qa - 443
    core = add(Qa + add(Qh, 12 + Qa) - 830, 1643 / 4096 / log(2) + 0.001 + e3 * (1 - 1 / 4080))
    return add(*front(Qh, N, 3), 2 * Qp - 385, Qh + add(-384, -253), 0.002 / log(2) + core * out)


safe = lambda x: ceil(10 * x) / 10
for Qh in 96, 128:
    print(f"Qh = 2^{Qh}: three signers at most {safe(max(three(n, Qh) for n in ORDER))};"
          f" two pairs at most {safe(max(two(n, Qh, 4) for n in range(13, 17)))} at N = 4 and {safe(max(two(n, Qh, 16) for n in range(13, 17)))} at N = 16;"
          f" the new term at most {safe(front(Qh, 16, 3)[1])}")
print(f"the factor on both advantages among two pairs: {e**(1643 / 4096 + 0.002):.3f}")
