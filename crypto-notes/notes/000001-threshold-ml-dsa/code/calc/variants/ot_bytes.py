#!/usr/bin/env python3
# Bytes that a signer of Nunatak on oblivious transfer sends for one signature, from counts of the batch of proofs/nunatak-ot.md (section 2)
# and of the set-up in specs/nunatak-ot.md. No count holds the public part of a batch, which one signer sends to the coordinator.
# Run: python3 ot_bytes.py   (standard library, under a minute)
import functools, importlib, math, os

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ot_rounds.py')).read()
env = {}
exec(src[:src.index('rnd = ')], env)
rates, release, FORMS = env['rates'], env['release'], env['FORMS']
up = lambda bits: math.ceil(bits / 8)
ceil = lambda a, b: -(-a // b)
check = lambda text, good: print('%s: %s' % (text, 'pass' if good else 'FAIL'))
near = lambda a, b, tol: abs(a / b - 1) <= tol
KINDS = ('transfers', 'layers', 'tests', 'parities', 'columns', 'tie', 'macs', 'rest')

@functools.lru_cache(None)
def nodes(n, t):
    """mean number of nodes in the opening of t random leaves of n"""
    lg = math.lgamma
    hit = lambda c: 1.0 if n - c < t else 1 - math.exp(lg(n - c + 1) - lg(n - c - t + 1) - lg(n + 1) + lg(n - t + 1))
    known = [n // 2**l * hit(2**l) + (hit(n % 2**l) if n % 2**l else 0) for l in range((n - 1).bit_length() + 1)]
    return sum(2 * above - below for below, above in zip(known, known[1:]))

def tree(parties, low, top, root=True):
    """the ANDs of a tree of ripple adders, as (count, group, receivers, senders); the root's top bits open as they appear"""
    if len(parties) == 1: return []
    left, right = parties[:len(parties) // 2], parties[len(parties) // 2:]
    half = 1 + (top - 1 if root else 0)
    return [(half, parties, left, right), (low + top - 1 - half, parties, parties, parties)] + tree(left, low, top, False) + tree(right, low, top, False)

def tied(b, top):
    """bits of the tie for one slot: the number; the top of I', zeta and the wrap; the low part; the dither; the quotient"""
    quotient = (((2**top - 1) * (b + top) + 2**(23 - b) + 2**(top + 1)) // 2**top).bit_length()
    return b + top + (9 if top == 4 else 0) + 24 - b + top + quotient

@functools.lru_cache(None)
def code(M, field):
    """the code with the most secrets at M positions: (M, K, P, P')"""
    fits = []
    for opened in range(150, 6000, 5):
        D = math.ceil(M * (1 - 2**(-128 / opened))); K = (M - D + 2) // 2 - opened - 128
        if K > opened + 128 and M + K <= 2**field and 2 * D < M - K - opened - 128: fits.append((K, opened))
    return (M, max(fits)[0], max(fits)[1] + 128, max(fits)[1]) if fits else None

def batch(T, B, B2, shape, nonces, attempts, row=7992, field=17, silent=False, masks=None):
    """bytes by kind for each signer. row is the number of values in a row over F_q, and masks gives the bits of the two masks in the stock form."""
    M, K, P, opened = shape
    pack, reps = {17: (7, 9), 15: (6, 10)}[field]
    receive, send = (27 * 1.5, 27 * 3) if silent else (32 * field, field * field)      # bits for one position of a product
    parts, salt, H = [(ceil(nonces * 1280, pack * K), B, 3), (ceil(attempts * 1536, pack * K), B2, 4)], 32, row + 200
    out = []
    for i in range(T):
        k = dict.fromkeys(KINDS, 0)
        ands = [(g * n, *a) for g, low, top in parts for n, *a in tree(tuple(range(T)), low, top) if i in a[0]]
        mine, depth = sum(a[0] for a in ands), len({a[1] for a in ands})
        for j in set(range(T)) - {i}:
            k['transfers'] += up(M * sum(n * (receive * (i in a and j in b) + send * (j in a and i in b)) for n, _, a, b in ands)) + 992 + 32 + 4112
        inputs = sum(g * (low + top) for g, low, top in parts)
        k['layers'] = (mine + sum(g * top for g, _, top in parts)) * up(field * M) + up(parts[1][0] * pack * K * (B2 + 4))
        k['tests'] = reps * (depth * up(field * M) + up(field * (3 * (K + P) - 1)))
        k['parities'] = 128 * up(field * (K + P))
        k['columns'] = opened * (up(field * (pack * inputs + (field + 2) * mine + 3 * reps * (depth + 1) + 128)) + salt) + 48 * nodes(M, opened)
        bits = sum(g * pack * K * tied(low, top) for g, low, top in parts) + 128 * K + (attempts * (1280 * masks[0] + 1536 * masks[1]) if masks else 0)
        values = 77 + (attempts * 1280 if masks else 0)
        second = ceil(128 * K * ceil(pack * inputs, 2).bit_length(), row) + 21
        k['tie'] = 200 * (up(23 * (ceil(bits, row) + ceil(values, row))) + up(23 * second) + 2 * salt) + 96 * nodes(8 * H, 200) + up(23 * (35 * H - 14))
        five, six = 256 * nonces * (2 if masks else 1) + 7, 512 * attempts + 7
        k['macs'] = (T - 1) * (up(23 * 22 * five) + up(23 * 23 * six))
        k['rest'] = (T - 1) * 1500 + 1500     # tags, coins, echoes and frames
        out.append(k)
    return out

total = lambda b: [sum(k.values()) for k in b]
# The set-up toward a later place and toward an earlier one, by the table of rounds in specs/nunatak-ot.md: the base run as base_ot_terms.py counts it,
# 77 trees of 640 bytes, the corrections of a call of 384 or 640 transfers, the answer to a check, 360 flips, a seed and a fresh value.
SETUP = [base + 77 * 640 + 31 * (call + 256) // 8 + 4112 + 360 + 64 for base, call in ((2680874 + 48 * 909, 384), (1228896 + 1, 640))]
print('The set-up of a session takes %d bytes from the receiver of the base transfers and %d from the sender' % tuple(SETUP))
# A session's fixed part at each place: the set-up, the MACs on the share, step 7.
setup = lambda T, more=0: [(T - 1 - i) * SETUP[0] + i * SETUP[1] + (T - 1) * (up(256 * 45 * 23) + 43200 + more) for i in range(T)]
def online(T, B, B2, width):
    a, b = rates(T, B, B2, width)
    return (1536 * 27 / (a * b) + 1280 * 23 / b + 1280 * release(T, B, bool(width))[1]) / 8 + 1165 * (T - 1)

def later(T, B, B2, width, silent=False, short=False):
    """the best batch of 30 to 33 signatures on carried nonces, with the fixed part spread over eight batches: (mean, busiest, first batch, session of eight, M)"""
    a, b = rates(T, B, B2, width); field = 15 if silent else 17; pack = 6 if silent else 7; found = []
    masks = ((release(T, B, True)[0] - 1).bit_length(), (width - 1).bit_length()) if width else None
    for M in range(12000, 32001, 500):
        c = code(M, field)
        if not c: continue
        for n in {min(g * pack * c[1] // 1536, int(h * pack * c[1] // 1280 / a)) for g in range(3, 12) for h in (1, 2, 3)}:
            if not 30 <= n * a * b <= 33: continue
            o = dict(field=field, silent=silent, masks=masks); fixed = setup(T, 1.2e6 * silent)      # a silent set-up, as in ot_bytes_recount.py
            x = [y - short * (T - 1) * n * up(1536 * 23 * (23 / 6 - 0.2)) for y in total(batch(T, B, B2, c, math.ceil(n * a), n, **o))]
            x = [(y + z / 8) / (n * a * b) for y, z in zip(x, fixed)]
            found.append((sum(x) / T, max(x), c, n, o, sum(fixed) / T))
    m, top, c, n, o, fixed = min(found, key=lambda f: f[0]); on = online(T, B, B2, width)
    start = (sum(total(batch(T, B, B2, c, n, n, **o))) / T + fixed) / (n * a * b)
    return (m + on) / 1e6, (top + on) / 1e6, (start + on) / 1e6, ((start + 7 * (m - fixed / 8 / (n * a * b))) / 8 + on) / 1e6, c[0]

def first(T):
    """small batches over GF(2^15) with rows of 3,896 values in the tie, repeated in one session until one signs: (busiest, mean)"""
    lo = 12 + int(math.log2(T - 1)); found = []
    for B in range(lo + 2, lo + 6):
        for B2 in range(lo + 1, lo + 5):
            p = math.prod(rates(T, B, B2, None))
            for n, M in ((n, M) for n in (4, 5, 6) for M in range(3000, 6001, 500)):
                x = [(y / (1 - (1 - p)**n) + z + online(T, B, B2, None)) / 1e6 for y, z in zip(total(batch(T, B, B2, code(M, 15), n, n, field=15, row=3896)), setup(T))]
                found.append((max(x), sum(x) / T))
    return min(found)

print('MB per signature: mean over the signers; busiest signer of a fixed tree; mean in a first batch; mean over a session of eight batches')
# The second count is ot_bytes_recount.py.
SECOND = importlib.import_module('ot_bytes_recount').means()
SILENT = ((2, 15, 14, None), (3, 17, 15, None), (5, 20, 17, None), (7, 19, 17, None), (17, 20, 18, None))      # 1.5 bits a transfer, nine products in GF(8) a position
agree = lambda got, form, tol: all(near(g, x, tol) for g, x in zip(got, SECOND[form]))
for form, rows in (*FORMS.items(), ('silent', SILENT)):
    got = [later(*r, silent=form == 'silent') for r in rows]
    print('   %s: ' % form + '; '.join('T = %d: %.1f, %.1f (+%.0f%%), %.1f, %.1f, M = %d' % (r[0], g[0], g[1], 100 * (g[1] / g[0] - 1), *g[2:]) for r, g in zip(rows, got)))
    check('      the means return the second count within 1.5%', agree([g[0] for g in got], form, 0.015))
    print('      control, the busiest signer against it: %s' % ('FAIL' if agree([g[1] for g in got], form, 0.015) else 'differs'))
got = [later(*r, silent=True, short=True)[0] for r in SILENT]
print("      control, zeta at a fifth of a value under the MACs of xi': %s: %s" % (', '.join('%.1f' % x for x in got), 'FAIL' if any(near(g, x, 0.015) for g, x in zip(got, SECOND['silent'])) else 'each differs'))
got = [first(T) for T in (2, 3, 5, 7, 17)]
print('   first signature, busiest and mean: ' + '; '.join('T = %d: %.0f, %.0f' % (T, *g) for T, g in zip((2, 3, 5, 7, 17), got)))
check('      the means return the second count within 1.5%', agree([g[1] for g in got], 'first', 0.015))
print('      control, the busiest signer against it: %s' % ('FAIL' if agree([g[0] for g in got], 'first', 0.015) else 'differs'))
