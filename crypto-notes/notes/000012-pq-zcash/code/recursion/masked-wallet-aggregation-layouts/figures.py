# figures.py : three figures of the page on layouts, from the levels in ../masked-wallet-aggregation/levels.out.
# Floating point.
import os, re
from math import ceil, floor, log2, sqrt

here = os.path.dirname(os.path.abspath(__file__))
formats, draws = {}, {}
for line in open(os.path.join(here, '..', 'masked-wallet-aggregation', 'levels.out')):
    if m := re.match(r'n(\d+) .* draws(\d+)', line):
        n = int(m[1])
        formats[n], draws[n] = [], int(m[2])
    elif m := re.match(r' +L\d R(\d+) N(\d+) k(\d+) t(\d+) g(\d+),(\d+) (?:a(\d+) j(\d+) D(\d+)|r(\d+))', line):
        names = 'R N k t g_points g_folds a j D r0'.split()
        formats[n].append({x: int(v) for x, v in zip(names, m.groups()) if v})

# Section S3, the worked example: level 0 of the format with 32 slots.
R, N, k, t, g_points, g_folds, a, j, D = formats[32][0].values()
nu = max(17, (k - 1).bit_length())
J = N * (a - k + 1) // (a * a - N * (k - 1))
base = 3 * log2(J / D) + (R + 3) * log2(R + nu - 1) - 128 * R
bad = [D, 1 + (N - a) // (j + 1), sum(2 ** (128 + base / i) for i in range(1, R + 1)), 2]
A = a + (R - 1) * j
print(
    'example, folds: bad challenges %d + %d + %.1f + %d' % tuple(bad),
    '= 2^%.3f; %.3f bits with grinding' % (log2(sum(bad)), 128 + g_folds - log2(sum(bad))),
)
points = -t * log2((A - 1) * (1 / N + 2**-64))
print('example, points: A = %d, A/N = %.4f, %.4f bits; %.4f with grinding' % (A, A / N, points, points + g_points))


# Section S3: a sampled level under Theorem 5.12 of Dao, Kominers and Thaler (ePrint 2026/2056) in its exact form,
# their equation (68). The weaker of a fold and the points, at the best agreement; no list size is charged.
def exact(level, w):  # the agreement is 1 + 1/2w times Johnson's
    N, d = level['N'], level['k'] - 1
    agree, m = ceil((1 + 0.5 / w) * sqrt(N * d)), max(ceil(w), 3)
    B, H = floor((m + 0.5) * sqrt(N / d)), floor((m + 0.5) ** 2 * N / (3 * d))
    psi = 1 + (2 * d - 1) * (2 * B - 1) + 2 * max(B - 2 * d - 1, 0)
    E = (2 * B - 1) * H + (N - d) / (agree - d) * (B + H * psi) + (N - d - 1) * B
    return min(128 + level['g_folds'] - log2(E + 2), level['g_points'] - level['t'] * log2(agree / N))


grid = [w / 100 for w in range(30, 300)] + list(range(3, 400))
bits = [max(exact(level, w) for w in grid) for levels in formats.values() for level in levels[:-1]]
print('exact form of Theorem 5.12, %d sampled levels: %.2f to %.2f bits' % (len(bits), min(bits), max(bits)))


# Section S6: transcript steps. One for each draw, one for each root, and one for each full four words between draws.
def steps(n):
    levels = formats[n]
    # values, slopes and constants; ring switch; folds 2 to 8
    runs = [2 * 14 + 130, 32] + [2 + 14] * 7
    for level in levels[1:-1]:
        samples = level['R'] + 3
        runs += [2 * samples] + [2 + samples] * (level['R'] - 1)
    runs += [levels[-1]['k'] + levels[-1]['r0'], levels[-1]['k']]
    return draws[n] + len(levels) + sum(words // 4 for words in runs)


print('most transcript steps: %d, at %d slots' % max((steps(n), n) for n in formats))
