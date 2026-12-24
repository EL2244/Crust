# Shapes of the BLAKE3 wallet proof's IOP for very large circuits, with round errors by its Theorem 1.
import ast, pathlib, re
from math import ceil, log2

here = pathlib.Path(__file__).parent
tree = ast.parse((here / '../../short-proofs/blake3-leaf-proof/shapes.py').read_text())
tree.body = [n for n in tree.body if isinstance(n, (ast.ImportFrom, ast.FunctionDef))
             or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') in ('q', 'G')]
exec(compile(tree, 'shapes.py', 'exec'))

TARGET, GRIND = 132, 20


def shape(nu, M):
    """Fold 6 variables, then 4 at a time, until at most 2^9 entries are left. The rates are about 1/4, 1/16 and then 1/64.
    The agreement threshold is (1 + 1/2M) sqrt(nD), so a small M takes more openings and fewer bad folds."""
    m, levels = nu + 8, []
    while not levels or m > 9:
        k = 4 if levels else 6
        m -= k
        length = 2 ** (m + 2 + 2 * min(len(levels), 2))
        for t in range(8, 600):
            d = ceil(log2(length / t))
            n = t << d
            if GRIND - t * log2((thr(n, 2**m - 1, M) - 1) / n) > TARGET + .05:
                break
        levels.append((k, d, t, GRIND))
    return '%d,64,1,0,0,2,%d,' % (nu, 2**m) + ','.join(str(x) for lv in levels for x in lv), levels, m


for nu, M in ((20, 16), (30, 16), (38, 16), (44, 4), (50, 1)):
    s, levels, last = shape(nu, M)
    rounds = table(s, [M] * len(levels))[0]
    worst = max(rounds, key=lambda r: r[1])
    openings = sum(t * (8 * (64 if l == 0 else 3 << k) + 32 * ceil(log2(t << d))) for l, (k, d, t, g) in enumerate(levels))
    queries = sum(2 * (t << d) + 2**g for k, d, t, g in levels)
    print('2^%d blocks, M %d: %s; least bits %.2f (%s); openings and final message %.0f kB; prover queries 2^%.1f'
          % (nu, M, levels, lg(worst[1]), worst[0], (openings + 24 * 2**last) / 1e3, log2(queries)))

# Sizes of the circuits, at one product for each AND gate and four products per block.
program = (here / '../../recursion/masked-wallet-aggregation/circuit/section2.out').read_text()
products = int(re.search(r'products (\d+)', program).group(1))
keccak, arithmetic = 3000 * 24 * 1600, products * 3**7       # Karatsuba in GF(2^128) takes 3^7 AND gates
print('910 groups: Keccak-f 2^%.1f blocks; %d products in GF(2^128) per group 2^%.1f; together 2^%.1f'
      % (log2(910 * keccak / 4), products, log2(910 * arithmetic / 4), log2(910 * (keccak + arithmetic) / 4)))
model = (here / '../../recursion/local-merge-verifier/cost.out').read_text()
keys = 1e6 * int(re.search(r'^ +5 +512 .* (\d+)$', model, re.M).group(1))
# Two hints read each 8-byte key word, each with two products modulo a 64-bit q. We allow 3 * 64^2 AND gates for one.
print('one pass of the clear form over %d MB of keys: 2^%.1f blocks' % (keys / 1e6, log2(keys / 8 * 4 * 3 * 64**2 / 4)))
