# The page's estimates that follow from sizes.out and fold.out: crossovers, wraps, the verifier's hashing, quantum
# bounds. Also the density of a BLAKE3 call written out as binary R1CS.
import ast
from math import ceil, log2

S = {}
F = {}
for l in open('sizes.out'):
    B, _, lam, p = l.split(' ', 3)
    p = ast.literal_eval(p)
    S[int(B), int(lam), p['w']] = p
for l in open('fold.out'):
    B, lam, nu, n, sh = l.split(' ', 4)
    F[int(B), int(lam), int(nu)] = (int(n), ast.literal_eval(sh))


def interp(t, x):
    "log-linear interpolation in a table {nu: bytes}"
    k = sorted(t)
    a = max([y for y in k if y <= x and y < k[-1]] or k[:1])
    b = k[k.index(a) + 1]
    return t[a] * (t[b] / t[a]) ** ((x - a) / (b - a))


def solve(f, lo, hi):
    for _ in range(60):
        m = (lo + hi) / 2
        if f(m) > 0:
            lo = m
        else:
            hi = m
    return lo


def wraps(size, fold, name):
    for B, lam in ((32, 128), (26, 128), (38, 128), (32, 256)):
        s, f = size(B, lam), fold(B, lam)
        print(
            name,
            'meets folding: budget',
            B,
            'lam',
            lam,
            'nu %.1f' % solve(lambda x: interp(f, x) - interp(s, x), 20, 29),
        )
    for lam, g, bs in ((128, 10416, (64, 32)), (256, 36288, (128, 48))):
        s = size(32, lam)
        for b in bs:
            x = solve(lambda x: interp(s, x) - b * 2**x / g, 17, 29)
            print(name, 'wrap breaks even: lam', lam, 'b', b, 'nu %.1f kB %.0f' % (x, interp(s, x) / 1e3))
    for what, lam, W in WR:
        print(
            name,
            'wrap:',
            what,
            'log2 W %.1f' % log2(W),
            'kB %.0f' % (interp(size(32, lam), log2(W)) / 1e3),
            'folding kB %.0f' % (interp(fold(32, lam), log2(W)) / 1e3),
        )
    print(name, 'reaches 51,832 bytes at nu %.1f' % solve(lambda x: 51832 - interp(size(32, 128), x), 20, 28))


kara = lambda n: n ** log2(3)  # AND gates of a Karatsuba product in GF(2^n)
WR = [
    ('1,350 calls, hashing only', 128, 1350 * 10416),
    ('207 kB at 64 bytes a call, hashing only', 128, 207e3 / 64 * 10416),
    ('1,350 calls, 10^4 products of 2,000', 128, 1350 * 10416 + 2e7),
    ('4,900 calls, 10^4 products of 4,400', 128, 4900 * 10416 + 4.4e7),
    ('4,900 calls of 14,000, the same', 128, 4900 * 14000 + 4.4e7),
    ('P2, 3,048 calls, hashing only', 256, 3048 * 36288),
    ('P2, with 10^4 products in 320 bits', 256, 3048 * 36288 + 1e4 * kara(320)),
]
fold = lambda B, lam: {nu: v[0] for (b, l, nu), v in F.items() if (b, l) == (B, lam)}


def horizon(eps, c, sig):
    return solve(lambda x: 1 - 320 * 2 ** (2 * x - eps) - c * 2 ** (3 * x - sig), 1, 200)


def blake3_entries(calls, sums):
    """Mean number of matrix entries per constraint in a chain of BLAKE3 calls, with one witness bit per message bit
    and per AND gate: the gate's output, or with sums the next bit of the sum. A wire is a linear form over GF(2),
    held as a bit mask, and constants go to the offsets."""
    count, rows = [0], []

    def new():
        count[0] += 1
        return 1 << count[0]

    def add(a, b):
        out, c = [], 0
        for i in range(32):
            out.append(a[i] ^ b[i] ^ c)
            if i < 31:  # the next carry is c + (a + c)(b + c)
                carry = new() ^ (a[i + 1] ^ b[i + 1] if sums else c)
                rows.append((a[i] ^ c).bit_count() + (b[i] ^ c).bit_count() + (carry ^ c).bit_count())
                c = carry
        return out

    xor = lambda a, b: [x ^ y for x, y in zip(a, b)]
    rot = lambda a, n: a[n:] + a[:n]
    lanes = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
    lanes += [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
    h = [[0] * 32] * 8
    for _ in range(calls):
        m = [[new() for _ in range(32)] for _ in range(16)]
        v = h + [[0] * 32] * 8
        for _ in range(7):
            for i, (a, b, c, d) in enumerate(lanes):
                for w, r, s in ((m[2 * i], 16, 12), (m[2 * i + 1], 8, 7)):
                    v[a] = add(add(v[a], v[b]), w)
                    v[d] = rot(xor(v[d], v[a]), r)
                    v[c] = add(v[c], v[d])
                    v[b] = rot(xor(v[b], v[c]), s)
            m = [m[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
        h = [xor(v[i], v[i + 8]) for i in range(8)]
    assert len(rows) == 10416 * calls
    return sum(rows) / len(rows)


if __name__ == '__main__':
    print('Karatsuba gates at 128, 192, 320 bits: %d %d %d' % tuple(kara(n) for n in (128, 192, 320)))
    print(
        '207 kB: calls at 64 bytes %d, with half of the bytes on paths %d'
        % (207e3 / 64, 207e3 / 2 / 64 + 207e3 / 2 / 32)
    )
    wraps(lambda B, lam: {nu: p['tot'] for (b, l, nu), p in S.items() if (b, l) == (B, lam)}, fold, 'poly')
    from sys import path

    path.insert(0, '../../shared/polynomial-test')
    from cost_model import nodes, fac

    for nu in (20, 25):
        p = S[32, 128, nu]
        kap = p['L'] * p['D']
        c = ceil(p['cbits'] / 256)
        col = p['q'] * ceil((p['r'] * p['L'] + 72) / 512) + nodes(p['h'], p['q']) + p['q'] - 1
        tr = (
            ceil((p['eta'] * (p['k'] + p['e'] - 1) + 2 * p['k'] - 1) * p['L'] / 512)
            + 2 * p['R']
            + ceil((nu + p['r']) * kap / 256)
            + nu
            + sum(ceil(f * kap / 256) for f in fac(kap))
        )
        print(
            'nu',
            nu,
            'verifier calls: challenge',
            c,
            'columns and paths %d' % col,
            'transcript',
            tr,
            'gates per witness bit %.0f' % ((c + col + tr) * 10416 / 2**nu),
        )
    n, (kap, c, lv, _) = F[32, 128, 25]
    h = 0
    for i, (a, H, q) in enumerate(lv):
        h += q * ceil((2**a * (32 if i == 0 else kap) + 72) / 512) + nodes(H, q) + q - 1
    print('folding verifier at nu 25: calls %d' % (h + ceil(2**c * kap / 512) + 3 * (25 + 20 + 5)))
    print(
        'challenge bits per witness bit',
        *('%d:%.2f' % (nu, p['cbits'] / 2**nu) for (b, l, nu), p in sorted(S.items()) if (b, l) == (32, 128)),
    )
    print('longest proof over expected: %.3f' % max(p['worst'] / p['tot'] for p in S.values()))
    for c in (6080, 6300):
        print(
            'quantum bound with', c, 'reaches 1 at: P1 %.2f P2 %.2f' % (horizon(128.5, c, 256), horizon(256.5, c, 384))
        )
    print(
        'with challenges drawn in blocks: P1 %.2f P2 %.2f'
        % (horizon(128.5, 6300, 256) - 1, horizon(256.5, 6300, 384) - 1)
    )
    d = [(p['q'] * p['h'] - {128: 256, 256: 384}[l]) / 8 for (b, l, nu), p in S.items() if nu <= 27]
    print('positions in place of the last chaining value, nu up to 27: %.1f to %.1f bytes' % (min(d), max(d)))
    for name, sums in (('gate outputs', False), ('sum bits', True)):
        print(
            'entries per constraint, chains of 1, 2, 3 BLAKE3 calls, %s as witness:' % name,
            *('%.0f' % blake3_entries(n, sums) for n in (1, 2, 3)),
        )
    print(
        'classical bound below t/2^128 up to %.2f, reaches 1/2 at %.2f'
        % (
            log2((2**-128 - 2**-128.5) / 1.5) + 256,
            solve(lambda x: 0.5 - 2 ** (x - 128.5) - 1.5 * 2 ** (2 * x - 256), 100, 130),
        )
    )
