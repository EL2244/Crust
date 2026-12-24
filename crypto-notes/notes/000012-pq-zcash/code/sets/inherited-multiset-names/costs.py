#!/usr/bin/env python3
"""Counts of committed data and hash calls for Section E, priced with the saved times. Run: python3 costs.py

A unit is one BLAKE3 compression in a circuit, or 14,000 committed bits. Items marked (allowance) are estimates of
work in the recursive verifier, by the formula in the code. All other items are counted from the page's layouts."""
import os, re
from math import ceil, exp, lgamma, log, log1p, log2, sqrt, sin, pi
import sizes
from sizes import core_svp, n, sis_block_l2

UNIT = 14000
SLOW = (30, 65)      # microseconds a call: the BLAKE3 proof system, 2^12 calls at rate 1/4 and 2^15 at rate 1/16
FAST = (4.4, 7.6)     # microseconds a call: the wide batch prover, one batch and a whole tree
here = os.path.dirname(os.path.abspath(__file__))
read = lambda path: open(os.path.join(here, path)).read()
calls = lambda size: ceil(size / 64)


def show(title, items):
    total = sum(items.values())
    print('  %s: %.0f units = ' % (title, total) + ' + '.join('%s %.1f' % kv for kv in items.items() if kv[1]))
    return total


# ---------------------------------------------------------------- E.1
COLUMN, K_BITS = 2048 * 162, 144
NAME_DIGITS, NAME_BITS = 10 * 162 * 18 + 161 * 18, 162 * 36 + sizes.B3_ROWS * 36
CANONICAL = 10 * 162 * 8 + (162 + sizes.B3_ROWS) * 7
#        cited, created, helper cells a row, base-4 digits a position, field elements sent, drawn, weighted tables
OPS = {'Concat': (2, 1, 0, 0, 3, 10, 10), 'Cut': (1, 2, 0, 0, 3, 10, 10), 'Quot': (2, 1, 80, 0, 10, 18, 15),
       'Part': (1, 2, 80, 2, 11, 19, 16), 'Union': (2, 1, 160, 8, 14, 25, 20), 'Mem': (1, 0, 0, 0, 0, 4, 5)}


def operation(op):
    cited, created, helper, digits, sent, drawn, tables = OPS[op]
    names, columns = cited + created, 2 * (cited + created) + (helper > 0)
    products, deferred = tables * 25 * 2, 2 * (1 + 2 * names) * 25 * 2
    hashes = 6 * names + calls(18 * (sent + 25)) + calls(18 * drawn) + calls(19 * columns) + calls(36 * names) + 1
    items = {'new lists': n * 257 / UNIT if created else 0,
             'name chains': (names * (2 * NAME_DIGITS + NAME_BITS) + created * 2 * CANONICAL) / UNIT,
             'pages': columns * 12 * 162 * 36 / UNIT, 'helper': 2048 * helper / UNIT, 'gaps or digits': 2 * n * digits / UNIT,
             'hash calls': hashes, 'field products (allowance)': products * K_BITS / UNIT,
             'rule R7 (allowance)': deferred * K_BITS / UNIT}
    ranged = names * (NAME_DIGITS + NAME_BITS) + created * CANONICAL + n * digits + (products + deferred) * K_BITS // 2
    return items, names, columns, ranged, hashes


def phases(text, label):
    line = next(l for l in text.splitlines() if l.startswith(label + ' '))
    return {a: float(b) for a, b in re.findall(r'(\S+) (\d+\.\d+)', line)}


def tree(leaves, per_call):
    total = level = ceil(leaves / per_call)
    while level > 1:
        level = ceil(level / 3)
        total += level
    return total


def exceeds(trials, p, cap):
    """The probability that a binomial variable exceeds cap."""
    term = lambda i: (lgamma(trials + 1) - lgamma(i + 1) - lgamma(trials - i + 1) + i * log(p)
                      + (trials - i) * log1p(-p))
    return 1 - sum(exp(term(i)) for i in range(cap + 1))


def evidence_root(stamps, step_ms):
    """Steps to build the tree of Section B.5 from stamps of n random values, with leaves of at most n values."""
    inner = [1] + [2**j * exceeds(stamps * n, 2.0**-j, n) for j in range(1, 15)]
    leaves, levels = 1 + sum(inner), sum(x > 1 / 2 for x in inner)
    first, second = 2 * stamps * leaves, 4 * stamps * levels
    print('  evidence root for %d stamps: %.0f leaves, %d levels' % (stamps, leaves, levels))
    print('    split, then join: %.1e steps, %.0f-%.0f days' % (first, *(first * t / 864e5 for t in step_ms)))
    print('    join between levels: %.1e steps, %.1f-%.1f hours' % (second, *(second * t / 36e5 for t in step_ms)))


def section_e1():
    print('== E.1 inherited names: what an operation adds to a step')
    for op in OPS:
        show(op, operation(op)[0])
    runs = dict(re.findall(r'== (.*)\n((?:[^=].*\n)+)', read('fold/times.out')))
    for limbs in '12':
        text = runs['lists, limbs ' + limbs]
        p = phases(text, 'Merge')
        any_column = (p['gf2'] + p['fold']) / 40 + p['packG+D'] / 42
        fresh, value, contract = p['commit'] / 30, p['V(B)'] / 27, p['contract'] / 19
        ranged = any_column + fresh + contract + (p['range123'] + p['rounds'] + p['r4']) / 13
        binary, slot = any_column + fresh + value, any_column + value
        table = contract * 426e3 / COLUMN      # one pass over B2 and B3: one for each name, and three for rule R7
        native = phases(text, 'native O:')
        new_list = native['digits'] + native['commit']
        print('  limbs %s: step %.1f ms; a column takes %.2f ms if range-checked, %.2f if binary, %.2f in a slot; a new list %.1f;'
              ' its range check would take %.1f' % (limbs, p['sum'], ranged, binary, slot, new_list, n * 257 / 2 / COLUMN * ranged))
        for op, label in ('Concat', 'Concat'), ('Quot', 'QuotL'), ('Part', 'Part(O; idle full)'), ('Union', 'Merge'):
            _, names, columns, cells, hashes = operation(op)
            lattice = (columns * slot + (columns % 2) * fresh + columns / 42 * 3 * (slot + contract) + phases(text, label)['lists']
                       + cells / COLUMN * ranged + (names + 3) * table + new_list)
            ms = [lattice + hashes * (UNIT / COLUMN * binary + r / 1000) for r in SLOW]
            print('    %s: %.1f ms, and %.2f-%.2f with its %d hash calls' % (op, lattice, *ms, hashes))
        circuit = 16 * COLUMN / UNIT
        whole = [p['sum'] + 2 * slot + 6 * table + new_list + circuit * r / 1000 for r in SLOW]
        print('    a whole step for one union, with %.0f hash calls: %.0f-%.0f ms' % (circuit, *whole))
    for per_call in 3, 2:
        both = tree(n, per_call) + 2 * tree(n // 2, per_call)
        print('  rehashing, %d elements in a leaf call: %d calls, %.0f-%.0f ms on a fast prover, %.0f-%.0f on a slow one'
              % (per_call, both, *(both * r / 1e3 for r in FAST + SLOW)))
    # ms and whole now hold the times of a union and of a whole step with two limbs
    units = sum(operation('Union')[0].values())
    print('  rehashing m elements in 1.5 m or m calls costs more than a union from m = %.0f-%.0f in units, %.0f-%.0f in time'
          % (units / 1.5, units, 1e3 * ms[0] / (1.5 * FAST[1]), 1e3 * ms[1] / FAST[0]))
    evidence_root(4096, whole)


# ---------------------------------------------------------------- E.2
def width(deviation):
    """Bits that hold 6.4 deviations either side."""
    return ceil(log2(12.8 * deviation))


def opening_bits(columns, norm):
    """The committed bits of one combined opening, with the integer quotients by q and q'."""
    grow, parts = norm * sqrt(columns), sizes.parts()
    bits = sum(cells * width(grow * sqrt(ms)) for cells, ms in parts.values())
    for rows, part in (sizes.KEY['k1'], 'z'), (sizes.KEY['k2'], 't'):
        cells, ms = parts[part]
        bits += (rows + sizes.t) * 64 * width(grow * sqrt(ms * cells / 12))
    return bits


def kernel(label):
    """Time, and the units that a parent pays to check this part of the proof, counted as in Section G.4 of
    notes/recursion/accumulator-only-ranging.md: 192 bits for a binary product, 152 for one modulo the prime, and a second product tree for the weights of the rows.
    The time adds a pass over A', scaled from the pass over A, and the parent's products modulo the prime, at the rate per bit."""
    lines = read('discharge/discharge.out').split(label + ':\n')[1].splitlines()
    time = lambda pattern: float(re.search(pattern, lines[0]).group(1))
    parts = [tuple(map(int, m)) for m in re.findall(r'calls (\d+) bytes \d+ GF (\d+) FP (\d+)', lines[1])]
    hashed, binary, prime = (sum(p[i] for p in parts) + parts[-1][i] for i in range(3))
    ms = time(r'total (\S+) ms') + 0.09 * time(r'passA (\S+)') + 304 * prime * time(r'\((\S+) ns/bit') / 1e6
    return ms, hashed + (192 * binary + 152 * prime) / UNIT


def name_units(bits):
    """A commitment, the stages of its name with their quotients, and the last hash."""
    chain = sizes.name_chain(bits)
    inputs = [bits // 4 * 15, chain[0][0], chain[1][0]]
    bits += sum(out + out // 16 * ceil(log2(i)) for (out, _, _), i in zip(chain, inputs))
    return bits / UNIT + calls(32 + chain[2][0] / 8)


# A node takes two calls when it is made and two when it is opened, a record four when it is logged, and a line of the table one.
# An export is a union, made and opened, and gives an exp node. Half the imports are exp nodes, and half anc nodes with their records.
EXPORT, IMPORT = 2 + 2 + 2 + 1, ((2 + 1) + (2 + 4 + 2 + 1)) / 2
SEALER = 0.52        # ms a column for values, digits and combinations, from recursion/accumulator-only-ranging/prices.out


def seal(title, imports, exports, size):
    columns, product = imports + exports, 64 * (9 + 16)
    (t1, v1), (t2, v2) = kernel(size + ' seal, out opening'), kernel(size + ' seal, in opening')
    items = {'openings': (opening_bits(sizes.K_OUT, sizes.c_norm) + opening_bits(sizes.K_IN, sizes.tau0)) / UNIT,
             'checking the kernels': v1 + v2,
             'evaluation modulo g': (2 * 65 * 64 * (9 + 28) + 128 * product) / UNIT,
             'names': columns * name_units(sizes.commitment_bits()),
             'challenges': imports * (2 + 67 / 64 + 1048 / UNIT) + exports * (1 + 1048 / UNIT) + columns / 2,
             'history': imports * (IMPORT + product / UNIT) + exports * (EXPORT + 2 * product / UNIT)}
    total = show(title, items)
    ms = [t1 + t2 + SEALER * columns + total * r / 1e3 for r in SLOW]
    print('    kernels %.0f ms; in all %.0f-%.0f ms; per name %.1f units, %.1f-%.1f ms'
          % (t1 + t2, *ms, total / columns, *(x / columns for x in ms)))


def section_e2():
    print('== E.2 the seal, inside another step')
    seal('66 imports and 34 exports', 66, 34, 'full')
    seal('two imports and one export', 2, 1, 'small')
    print('  the sets of a full seal: %.0f MB at 9 bits a cell' % (100 * 4096 * 64 * 9 / 8e6))


# ---------------------------------------------------------------- E.3
d, d1, k, lq, l, lB, lBe, bucket = 256, 16, 9, 38, 2, 12, 14, 4
LEAVES, INNER, D = 2 ** 22, 11, 7


def paths(j, jmax, h, reps, kappa, z=None):
    """Bytes a path, log2 beta, block size and log2 of epsilon_1."""
    variance = (h + 1) * (2 * h + 1) / 6
    z = z or sqrt(2 * log(4 * reps * 2 * k * d * (4 * l + 1)))
    mu, x = (d1 * sin(pi / (2 * d1))) ** -2, kappa * log(2)
    beta = (sqrt(1 + 2 * sqrt(mu * x) + 2 * mu * x) + z) * sqrt(variance * d1 * jmax * k * d * (4 * l * 4 ** lB + 4 ** lBe) / 4)
    spread = z * sqrt(variance * d1 * j)
    wS, wE = ceil(log2(spread * 2 ** lB + 1)), ceil(log2(spread * 2 ** lBe + 1))
    leaf_cells = 16 * d1 * ceil((bucket + 1) * 128 / lB / d1)
    folds = INNER * k * d * (4 * l * wS + wE) + leaf_cells * wS + k * d * wE + D * k * d * lq
    size = reps * folds / 8 / j + (D - 1) * d1 * lq / 8 + (bucket + 1) * 16 + 3
    return size, log2(beta), sis_block_l2(k * d, k * d * (4 * l + 1), 2 ** lq, beta), reps * log2((2 * h) ** -d1 + 2 * 2.0 ** -kappa)


def visited(level, j):
    return 2 ** level * (1 - (1 - 2.0 ** -level) ** j)


def multiproof(j, digest):
    """Bytes a path in a binary tree whose leaves hold g + 1 neighboring keys, for the best g."""
    return min(sum(2 * visited(i - 1, j) - visited(i, j) for i in range(1, 29 - a)) * digest / j + (2 ** a + 1) * 16 + (28 - a) / 8
               for a in range(5))


def section_e3():
    print('== E.3 paths in a tree of 2^28 keys of 128 bits')
    nodes = sum(LEAVES // 4 ** i for i in range(INNER + 1))
    print('  a name %d bytes, a fingerprint %d; names %.0f GB, rounding errors %.0f GB, keys %.1f GB; a prover reads %.0f kB a path'
          % (k * d * l * lB / 8, d1 * lq / 8, nodes * k * d * l * lB / 8e9, nodes * k * d * lBe / 8e9, 2 ** 32 / 1e9,
             (INNER * k * d * (4 * l * lB + lBe) / 8 + 16 * (bucket + 1) * 16 + k * d * lBe / 8) / 1e3))
    js = 64, 256, 1024
    for title, h, reps, kappa, digest in ('one repetition', 128, 1, 128, 32), ('two repetitions', 140, 2, 129, 48):
        rows = [paths(j, 1024, h, reps, kappa) for j in js]
        eps = rows[0][3]
        print('  %s: bytes a path %s; beta 2^%.1f, block %d, epsilon_1 2^%.1f, 6 Q^2 epsilon_1 = 1 at Q = 2^%.1f, digests at 2^%.1f'
              % (title, ', '.join('%.0f' % r[0] for r in rows), rows[0][1], rows[0][2], eps, (-eps - log2(6)) / 2, (8 * digest - log2(18)) / 3))
        cost = core_svp(rows[0][2], quantum=True)
        print('    quantum core-SVP cost 2^%.1f, reached by 4 Q^2 at Q = 2^%.1f' % (cost, (cost - 2) / 2))
        print('    Merkle multiproof, %d-byte digests: %s' % (digest, ', '.join('%.0f' % multiproof(j, digest) for j in js)))
    wide = [paths(j, 1024, 128, 1, 128, 14.3) for j in js]
    print('  without retries (z = 14.3): units a path %s; beta 2^%.1f, block %d; challenges %.2f calls a path'
          % (', '.join('%.1f' % (8 * r[0] / UNIT) for r in wide), wide[0][1], wide[0][2], D * 16 / 64))
    cells = 2 * k * d * (4 * l + 1) * D
    print('  some cell out of range at z = 14.3: 2^%.0f' % (log2(2 * cells) - 14.3 ** 2 / 2 / log(2)))
    levels = [2 ** 28 / 3 ** i for i in range(1, 18)] + [1]
    print('  ternary hash paths, four keys in a leaf call: %d calls each, or shared %s'
          % (len(levels), ', '.join('%.1f' % (sum(s * (1 - (1 - 1 / s) ** j) for s in levels) / j) for j in js)))
    shared = lambda j: sum(s * (1 - (1 - 1 / s) ** j) for s in levels) / j
    folded = lambda j: 8 * paths(j, 1024, 128, 1, 128, 14.3)[0] / UNIT + D * 16 / 64
    print('    the folded path, with its challenges, is the smaller from j = %d, or from j = %d against shared paths'
          % (next(j for j in range(1, 1025) if folded(j) < len(levels)), next(j for j in range(1, 1025) if folded(j) < shared(j))))
    print('    inputs of a hash path: %d bytes, %.2f unit; at j = 1024 on a fast prover, %d-%d us, or shared %d-%d'
          % (64 * len(levels), 8 * 64 * len(levels) / UNIT, *(len(levels) * r for r in FAST), *(round(shared(1024) * r) for r in FAST)))
    print("  the tree of fingerprints/paths.out, norm 2^28.81 at 4,096 paths: block " + ', '.join(
        '%d at rank %d' % (sis_block_l2(128 * r, 128 * r * 13, 2 ** 32, 2 ** 28.81), r) for r in (12, 13)))


if __name__ == '__main__':
    section_e1()
    section_e2()
    section_e3()
