#!/usr/bin/env python3
"""The collision finder's work beyond running the attacker and the validator, for the theorems supply and joined.

One step is a multiplication in GF(2^128) with an addition, or one call to the permutation of H. All counts are upper bounds.
The shapes of block proof are read from the validator's source. Usage: python3 finder_cost.py"""
import os
import re
from math import isqrt, log2

ENTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../lean/systems/lean-validator-trust/Validator/ValidatorParts/Ents.lean')
PROOFS, GROUPS, LEAVES = 2 ** 33, 2 ** 44, 2 ** 46  # block proofs, wallet proofs, mints and actions
CALL = 11  # steps for one call of the permutation of H in the two searches
lg = lambda n: (n - 1).bit_length()


def shapes():
    """For each shape, its trees from first to last, as (columns n, rows w, row length k, pins np)."""
    for line in open(ENTS, encoding='utf8'):
        trees = re.findall(r'⟨((?:\d+,){11}\d+)⟩', line)
        if trees:
            yield [(nco << lk, w, H << lm, np) for w, nco, _, _, _, np, _, lk, lm, H, _, _ in (map(int, t.split(',')) for t in trees)]


def fft(d):
    """Evaluation or interpolation of a polynomial of degree below d on a subspace, change of basis included."""
    n = 1 << lg(d)
    return n * lg(n) ** 2


def unique(n):
    """One row from at most n values: vanishing polynomial, interpolation, Euclid's algorithm, a division."""
    return 6 * n * n


def monomials(D, k, l):
    """Monomials x^i y^j with j <= l and i + (k - 1) j < D."""
    j = min(l, (D - 1) // (k - 1))
    return (j + 1) * D - (k - 1) * j * (j + 1) // 2


def interpolate(n, s, l):
    """Koetter's iteration at single points, joined by halving the set of points."""
    leaf = n * (s * (s + 1) // 2) * (l + 1) * (s * s + (l + 1) * (s + 1))
    inner = 0
    for depth in range(lg(n)):
        m = -(-n >> depth)  # points at a node
        d = 2 * s * m
        product = lambda cols: 2 * d * (l + 1) ** 2 * cols + 3 * (l + 1) ** 2 * fft(d)
        remainder = (l + 1) * s * 40 * fft(d)  # division by Newton's iteration
        inner += (product(l + 1) + product(s) + 3 * remainder) << depth
    start = (l + 1) * s * 50 * fft(2 * s * n) + unique(n)
    return leaf + inner + start


def roots(D, k, l):
    """Roth and Ruckenstein: at most l nodes at each of k levels, a shift of y at each node, roots in the field at each level."""
    return k * l * D * (l + 1) * lg(2 * l + 2) + k * 128 * 128 * 4 * (l + 1) ** 2


def list_decode(n, w, k):
    t = isqrt(257 * n * k // 256)  # least agreement: 257 n k < 256 t^2
    while 257 * n * k >= 256 * t * t:
        t += 1
    best = None
    for s in range(32, 513):
        D, need = s * t, n * s * (s + 1) // 2
        lo, hi = 1, (D - 1) // (k - 1)
        if monomials(D, k, hi) <= need:
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if monomials(D, k, mid) > need else (mid + 1, hi)
        c = interpolate(n, s, lo) + roots(D, k, lo)
        if best is None or c < best[0]:
            best = c, s, lo
    c, s, l = best
    tables = n * (t - k + 1) // (t * t - n * (k - 1)) + 1  # Johnson's bound, also for tables of the first rows
    return w * (c + l * fft(n) + tables * l * n), s, l, tables


def passes(n, w, k, np):
    """passA at all columns of a last tree; an inverse takes 254 multiplications."""
    return n * ((1 << lg(k)) + 26 + (np + 1) * 254 + np * (w + 2) + 2 * k + w + 200)


def inner_passes(n, w, k):
    """pass at all columns of an earlier tree, with the value of the next tree's polynomial."""
    return n * (w + 700) + fft(n)


def keep():
    """keep at all 2^16 columns of a wallet proof, at the largest tables that load (be = NB = 32)."""
    m3, NB = 129, 32
    axes = 2 * (64 ** 2 + 32 ** 2 + m3 ** 2) + 3 * 254 + 6 * (64 + 32 + m3)
    cx = axes + 64 * NB + 2176 + 128 * 64 + 8 * NB * 640 + 200
    colW = 128 * 64 + 1023 + 4 * 640 + 8 * NB * 640 + 64 * 64 + 2 * 64 * NB + 400
    return 2 ** 16 * (cx + colW + 1024 + 128 + 8192 + 7008 + 2 * 640 + 64 * NB)


S = list(shapes())
show = lambda name, x, note='': print(f'  {name:50} 2^{log2(x):5.1f}  {note}')
read = max(sum(n * (lg(n) + (16 * w + 87) // 88) for n, w, k, _ in s) for s in S)
dec = [(list_decode(*s[0][:3]), s[0]) for s in S]
(worst, mult, deg, _), at = max(dec)
tables = max(d[0][3] for d in dec)
one = [s[0] for s in S if len(s) == 1]
pass1 = max(passes(*t) for t in one)
frac1 = max(w * unique(n) for n, w, k, _ in one)
passJ = max(passes(*s[-1]) + sum(inner_passes(*t[:3]) for t in s[:-1]) for s in S)
fracJ = max(sum(w * unique(n) for n, w, k, _ in s) for s in S)
public = 105 * LEAVES + 6 * 2 ** 13  # the revealed notes are charged to the attacker
paths = 105 * (GROUPS * (40 * 16 + 6 * 5) + 2 ** 44 * (37 * 7 + 4))  # at most 104 blocks of a string are read
print(len(S), 'shapes; per block proof')
show('reading columns from the queries', read)
show('supply: list decoding', worst, f'worst at n = {at[0]}, w = {at[1]}, k = {at[2]}: multiplicity {mult}, y-degree {deg}')
show('supply: column test, unique decoding', pass1 + frac1, f'column test 2^{log2(pass1):.1f}')
show('supply: states', (tables + 1) * 2 ** 21, f'at most {tables} tables in a list')
show('joined: column tests, unique decoding', passJ + fracJ, f'column tests 2^{log2(passJ):.1f}')
show('joined: states', 2 ** 21)
print('per run, at 2^33 block proofs')
show('public strings', public)
show('looking up columns and messages', paths)
show('supply: total', PROOFS * (read + worst + pass1 + frac1 + CALL * (tables + 1) * 2 ** 21) + CALL * public + paths)
show('joined: total', PROOFS * (read + passJ + fracJ + CALL * 2 ** 21) + CALL * public + paths)
print('charged per item')
show('revealed note', CALL * (4 + 2 * 1024 + 2))
show('mint', CALL * 105)
print('once, at 2^44 wallet proofs')
show('column test, per wallet proof', keep())
show('unique decoding, per wallet proof', 2048 * unique(2 ** 16))
show('total', GROUPS * (keep() + 105 * 16 * 2 ** 16 + 2048 * unique(2 ** 16) + CALL * 2 ** 17))
