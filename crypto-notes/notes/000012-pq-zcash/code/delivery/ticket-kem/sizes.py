# python3 -B sizes.py
"""Ticket KEM: failure bounds, lattice block sizes, bytes and hash calls (Section G)."""
import re, sys
from functools import cache
from math import ceil, comb, floor, log, log2, sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared' / 'tachyon-sizes'))
from lattice_size import lwe_block
from tachyon_sizes import PER_ACTION, block

Q, p = 2 ** 24, 2 ** 14
POINTS = 76346497024  # points.out
EPS_PT = (324 / POINTS) ** 4
# N: levels, ticket rank, bits of q0, bits of pU, proof-of-work bits
SETS = {64: (5, 22, 21, 13, 24), 128: (6, 23, 22, 13, 24), 256: (7, 23, 22, 14, 25)}


def chernoff(T, groups, top, div):
    """Minimum over theta of exp(-theta T) prod (1 - top theta^2 c)^(-n/div). Its logarithm is convex."""
    def f(t): return -t * T - sum(n / div * log(1 - top * t * t * c) for n, c in groups)
    lo, hi = 0, 1 / sqrt(top * max(c for _, c in groups))
    for _ in range(60):
        a, b = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        lo, hi = (lo, b) if f(a) < f(b) else (a, hi)
    return 2 ** (f(lo) / log(2))


def noise(L, m0, lU, stored=21):
    """The pairs (n, c) of Lemma 4. lU = None leaves the root unrounded."""
    header = 4 ** (24 - stored) / 3
    groups = [(256 * (2 * m0 + 24 * (L - 1)), header * 128 ** 2 / 12 / (4 * Q * Q)),
              (64 * m0 + 1536 * (L - 1), 1 / (24 * p * p))]
    return groups + ([(1536, 1 / (24 * 4 ** lU))] if lU else [])


def budget(m0, lq): return 2 ** -6 + 2 ** -14 + (128 * m0 + 1) / 2 ** lq


def delta(L, m0, lq, lU, stored=21):
    g, B = noise(L, m0, lU, stored), budget(m0, lq)
    return 16 * comb(64, 4) * chernoff(1 / 8 - 4 * B, g, 16, 8) + 128 * chernoff(1 / 16 - B, g, 1, 2)


def eps(N, d, w): return 2 * N * d + (N + 1) * EPS_PT / 2 ** w
def addresses(N, d): return floor(-128 - log2(N * d))


@cache
def ticket_block(m0, lq): return lwe_block(64 * m0, 64 * (m0 + 2), 2 ** lq, sqrt(1 / 2))


@cache
def header_block(rank, m0):
    """Scaling the secret up to the width of the error is the same as scaling error and modulus down."""
    return lwe_block(256 * rank, 512 * m0, Q * sqrt((1 / 2) / (63 / 12)), sqrt(1 / 2))


def calls(n): return ceil(n / 64)


# Proof sizes in kB, for the two tree depths of the payment: alone, and with the check at each N.
CIRCUIT = (Path(__file__).parent / 'circuit' / 'sizes.out').read_text()
def proof(what): return [int(x) for x in re.findall(what + r', blocks.* kB (\d+)', CIRCUIT)]
ARITHMETIC = {int(n): int(b) for n, b in re.findall(r'N = (\d+), .*\n.*arithmetic: blocks (\d+)', CIRCUIT)}
KEM, KEM_KEY = 1088, 1184  # ML-KEM-768
# The cheapest attack on the tickets' instance for N = 64, in bits at core-SVP rates.
PRICES = (Path(__file__).resolve().parents[2] / 'shared' / 'lattice_prices.out').read_text()
PRICE = float(re.search(r'ticket KEM, tickets for N = 64 +\S+ +\S+ +(\S+)', PRICES)[1])


for N, (L, m0, lq, lU, w) in SETS.items():
    nW, d, g = 2 * m0 + 24 * (L - 1), delta(L, m0, lq, lU), noise(L, m0, lU)
    print(f'N = {N}')
    print(f'  16B {16 * budget(m0, lq):.4f}; 1/16 over the deviation of the tree noise {1 / 16 / sqrt(sum(n * c for n, c in g)):.1f}')
    print(f'  log2 of delta {log2(d):.2f}, 2N delta {log2(2 * N * d):.2f}, eps_pt {log2(EPS_PT):.2f}, eps_N {log2(eps(N, d, w)):.2f}; addresses 2^{addresses(N, d)}')
    print(f'  log2 of delta without the syndrome {log2(128 * chernoff(1 / 32 - budget(m0, lq), g, 1, 2)):.1f},'
          f' with 20-bit headers {log2(delta(L, m0, lq, lU, 20)):.1f}, with the root unrounded {log2(delta(L, m0, lq, None)):.1f}')
    for m, l in (21, 20), (22, 21):
        e = delta(L, m, l, lU)
        print(f'  at rank {m} and q0 = 2^{l}: block size {ticket_block(m, l)}; log2 of eps_N {log2(eps(N, e, w)):.1f}'
              + (f'; addresses 2^{addresses(N, e)}' if addresses(N, e) > 0 else ''))
    print(f'  block size: tickets {ticket_block(m0, lq)} ({ticket_block(m0 - 1, lq)} at rank {m0 - 1}),'
          f' headers {header_block(6, m0)} ({header_block(5, m0)} at rank 5)')
    if N == 64:
        reach = PRICE - log2(256 + 1)
        print(f'  tickets at 2^{PRICE}: the term of Corollary 6 is 1 at work 2^{reach:.1f} over all addresses; with 2^{addresses(N, d)} addresses'
              f' at q = 2^{reach - addresses(N, d):.1f}, or 2^{reach - addresses(N, d) - 32:.1f} with 2^32 runs of Chk per query')

    U, ticket, path = 192 * lU, 8 * m0 * lq, 224 * nW
    entry = 64 + ticket + 672 * (2 * m0 + 24 * (N // 2 - 2))
    full, half = ((U + 96) / used + 17 + 4 + 33 + 16 for used in (N, N // 2))
    print(f'  bytes: U {U}, ticket {ticket}, tree path {path}, key path {672 * nW}, entry {entry}, matrices {m0 * ticket + 6 * 768 * nW}')
    print(f'  on chain: full {full:.2f}, half full {half:.2f}, short tag {full - 16:.2f}; scan {full + 8 + 16 + 32:.2f}')
    pf = proof(f'N = {N}')
    more = 1000 * max(a - b for a, b in zip(pf, proof('alone')))
    print(f'  sender traffic {entry + ticket + path + 1632 + U + 96 + more}, of which {more} for the larger proof')
    print(f'  direct setting, kept per slot: {min(pf) + (ticket + 1632) / 1000:.0f} to {max(pf) + (ticket + 1632) / 1000:.0f} kB')
    print(f'  against {KEM + 32} on chain: saves {KEM + 32 - full:.0f}, smaller from {floor((U + 96) / (KEM + 32 - 70)) + 1} slots;'
          f' a scan of {KEM + 16} is {(KEM + 16) / (full + 56):.1f} times ours; {(full + 56) * 86400 / 1e6:.0f} MB a day at one first contact per second')
    products = m0 + 6 * L  # each of a ternary element (norms 16 and 256) with one of coefficients up to 1/2 (norm 8)
    fft = 7 * (1 + 4 * sqrt(2)) + 4  # Higham's bound for seven radix-2 stages, and the twist, in units of 2^-53
    err = products * ((2 * fft + 3 + 3 * products) * 16 * 8 + fft * 256 * 8) / 2 ** 53
    print(f'  pad in double precision: error below 2^{log2(err):.1f}, or 2^{log2(err + 2 ** -23 + 2 ** -25):.1f} after rounding it and its constant term to single precision')

    # The four values of a ring element take 21 bytes.
    count = {'Inj': 3, 'Prg': 48, 'dg': calls(1632 + 32 + 21 * nW + 21 + 32 + 1),
             'Omega': calls(42 * m0) + (L - 1) * calls(32 + 21 * 24), 'varpi': calls(21 * 33 + 32), 'Tag': calls(32 + 288)}
    # Per point: 256 products with coefficients of P, 16 + nW of field values, and 17 with quotients.
    print(f'  sender: {sum(count.values())} hash calls {count}, {4 * (272 + nW)} products and {4 * 17} with quotients')
    digits = (N // 4 * 2 * m0 + (N // 4 - 1) * 24) / N
    print(f'  validator, per slot: {ticket + 1632} bytes, {6 * digits:.0f} ring products, {4 * (256 * digits + 64 * m0):.0f} multiply-adds;'
          f' {1632 + 21 * (digits + 1):.0f} bytes with proved packing, and {6 * 1024 * nW / N:.0f} multiply-adds for D(c)')
    # Products per slot in Rel_A, by the bits of the factor that is not a power of a point: digits, tickets, Pi, field values.
    rel_a = {7: 1024 * digits, lq: 256 * m0, 44: 1024 * 6 * (N // 2 - 1) / N, 42: 24 * digits + 4 * m0}
    s2 = {48: 4 * (256 + 17), 42: 4 * (16 + nW)}
    total, weight = sum(rel_a.values()), lambda parts: sum(bits * n for bits, n in parts.items())
    print(f'  Rel_A, per slot: {total:.0f} products, {rel_a[44] + rel_a[42]:.0f} of them for Pi and inner products, {rel_a[7] / total:.2f} of them with a digit;'
          f' {total / (4 * (272 + nW)):.1f} times (S2); about {ARITHMETIC[N] * weight(rel_a) / weight(s2):.0f} blocks')
    print(f'  chain proof, per slot: {calls(1632) + count["dg"]} hash calls for H_y and dg')

low, high = block(910, 3) / 910, block(910, 4) / 910
print(f'Tachyon payment in a full block: {low:.0f} or {high:.0f} bytes, {low + (KEM + 32) / 100:.0f} to {high + (KEM + 32) / 10:.0f} with 1% to 10% first contacts; one more action {PER_ACTION}')
print(f'ML-KEM-768 key and ciphertext {KEM_KEY + KEM}; 31,748 cycles at 3 GHz are {31748 / 3000:.1f} us')
