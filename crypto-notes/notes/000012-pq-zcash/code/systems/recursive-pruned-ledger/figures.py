# Figures at the constants of the design: age bound, heights at which a form can be mined, bounds of a wide quorum, privacy terms.
E, L, K, C = 4096, 511, 16384, 4
print('E-L', E - L, 'years', K / C * E * 75 / 86400 / 365.25, 'anchors fit', E + L + 1 <= 2 * E)
s = set()
ok = True
ep = lambda l: max(l - 1 - L, 0) // E
for ls in range(18, 3 * E + 700):
    l = 8 * ((ls - 10) // 8)
    ex = l + 56
    s.add(ex - ls + 1)
    e = ep(l)
    for h in range(ls, ex + 1):
        ph = 16 * (h // 16)
        ok &= l <= h and h // E - 1 <= e and l <= ph <= h and ep(l) >= ep(ph) - 1 and ep(ph) == ep(h)
print('heights', sorted(s), 'N2 and one lift', ok)
from itertools import combinations as cb

for bd in range(-1, 5):
    fit = [s for s in cb(range(4), 3) if s[1] <= bd < s[2]]
    print('3 of 4, lambda 2, bound', bd, 'sets', fit, 'veto', [p for p in range(4) if all(p in s for s in fit)])
from math import log2

print(
    'public memo: log2 bound at Z=2^40, Q=2^100, 2^128:',
    log2(2 * (2**140 + 2**200) / 2**256),
    log2(2 * (2**168 + 2**256) / 2**256),
)
print(
    'encrypted memo: log2 of hash terms at Q=2^100, Z=2^40, I=2^20:',
    log2(2 * ((2 * 2**140 + 2**200) / 2**256 + 2**60 / 2**120)),
)
# Hashes of one scan of a one-group payment (one entry, four pairs), every trial run to the end; the KEM's own hashes and per-key constants are left out.
pk = ['beta', 'nk', 'ak', 'H(nk)', 'pk']
note = ['H(text)', 'sd', 'rcm', 'kappa', 'cm']
In = ['mu', 'Pi1', 'key picked by k', 'Pi2', 'Pi3', 'Pi4', 'at', 'hr', 'fp'] + pk + note
Out = ['Pi5', 'Pi1', 'Pi6', 'Pi2', 'Pi3', 'Pi4', 'fp'] + pk + note
chg = ['Pi7'] + pk + ['kappa*', 'cm*', 'sd of return notes'] + ['rcm', 'kappa', 'cm'] * C
n = 1 + 8 * len(In) + len(Out) + len(chg)
print(
    'hashes in a scan: hc 1, In 8 x',
    len(In),
    ', Out',
    len(Out),
    ', change field',
    len(chg),
    ', total',
    n,
    '; accounts covered by Z=2^40 for a year at one payment a second',
    int(2**40 / (n * 86400 * 365.25)),
)
print(
    'index term ZI/2^120 passes Q^2/2^256 at log2 Z =',
    log2(2**200 / 2**256 * 2**120 / 2**20),
    '; KEM failures at G=n_c=2^40, delta1=2^-174.8: log2',
    1 + 80 - 174.8,
)

# The KEM's factors at G=n_c=2^40, and where a failure rate charged per query uses them up.
print(
    'factors 2 G n_c, 2 G^2 n_c: log2',
    1 + 80,
    1 + 120,
    '; 2 G n_c q delta1 reaches 1 at log2 q =',
    round(174.8 - 81, 1),
)
print(
    'search for a KEM failure, G Q delta1 at G=2^40, Q=2^100: log2',
    round(40 + 100 - 174.8, 1),
    '; Q^2 delta1 reaches 1 at log2 Q =',
    174.8 / 2,
)


# Theorem 14 at 2^40 nodes, I=2^20, G=n_c=2^40, without the three deltas, at generic values for time t and Q=t words.
# The epsilon beside delta2 is for a program of a few calls, taken as 2^10.
def fixed_hash(t, quantum):
    Z, I, G, nc, W = 27 * 2.0**40, 2.0**20, 2.0**40, 2.0**40, 2.0**256
    e = lambda s: (s * s if quantum else s) / W
    ec = t**3 / W if quantum else t * t / (2 * W)
    return log2(
        2 * (Z * (4 * e(t) + 5 * t / W) + 2 * ec + Z * I / 2**119 + G * e(t) + G * nc * (G * e(2.0**10) + 2 * e(t)))
    )


half = lambda q: next(b / 10 for b in range(810, 1300) if round(fixed_hash(2 ** (b / 10), q), 2) >= -1)
print(
    'fixed hash: log2 of the index term',
    round(log2(2 * 27 * 2**60 / 2**119), 1),
    '; quantum bound at t=2^81',
    round(fixed_hash(2.0**81, 1), 1),
    '; bound reaches 1/2 at log2 t =',
    half(1),
    'quantum,',
    half(0),
    'classical',
)
