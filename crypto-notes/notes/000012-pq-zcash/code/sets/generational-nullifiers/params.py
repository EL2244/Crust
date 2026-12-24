# Parameters (memory, caps, covers, leak, bytes, ladder) and finite checks
from math import log, log2, exp, ceil
import random, re

# measured by the programs in circuit/
CALLS = [
    int(x)
    for x in re.search(r'none, 3 claim slots, 1 outputs.*\[(.*)\]', open('circuit/counts.out').read())[1].split(',')
]
PROOF = int(re.search(r'hypertree class 0:.* (\d+) bytes, verify', open('circuit/bench.out').read())[1])
H0 = 4096
G = 2048
J = 3
bpy = 365.25 * 86400 / 75
H = [H0 * 16**j for j in range(J + 1)]
phi = [H0 / h for h in H] + [0]
psi = [phi[j] - phi[j + 1] for j in range(J + 1)]
print("1/psi", [round(1 / psi[k], 1) for k in (1, 2, 3)], "psi %", [round(100 * psi[k], 4) for k in (1, 2, 3)])
for n, e in ((256, 41), (384, 57)):
    for tps in (100, 50000):
        nu = tps * 75
        cap = [nu] + [ceil(2 * psi[k] * nu) for k in (1, 2, 3)]
        m = [cap[k] * (2 * H[k] + G) * e for k in range(3)]
        print(
            "n",
            n,
            "tps",
            tps,
            "caps",
            cap,
            "bytes",
            ["%.4g" % x for x in m],
            "sum %.4g open/yr %.3g" % (sum(m), cap[3] * bpy * e),
        )
        full = [nu * (2 * H[k] + G) * e for k in range(3)]
        print(
            "  full class",
            ["%.4g" % x for x in full],
            "open full/yr %.3g" % (nu * bpy * e),
            "lottery only %.4g" % (sum(psi[k] * full[k] for k in (1, 2))),
            "storage ratio to class 0",
            [round(full[k] / full[0]) for k in (1, 2)],
        )
        print(
            "  forced room per year",
            ["%.3g" % ((cap[k] - psi[k] * nu) * bpy) for k in (1, 2, 3)],
            "cap share",
            ["%.4f" % (cap[k] / nu) for k in (1, 2, 3)],
        )
        t = [cap[k] * (H[k] + G) for k in range(3)]
        print(
            "  table keys",
            ["%.3g" % x for x in t],
            "d",
            [ceil(log2((x + 1) / 3)) for x in t],
            "tern",
            [ceil(log((x + 1) / 2, 3)) for x in t],
        )
        print("  table bytes: class 0 at full load %.3g, largest %.3g" % (nu * H0 * n / 8, max(t) * n / 8))
        print(
            "  per year: tables %.3g leaves %.3g bodies187 %.3g bodies195 %.3g; unaggregated proof B/s %.3g; block leaves B %.3g"
            % (nu * bpy * n / 8, 2 * nu * bpy * n / 8, nu * bpy * 187, nu * bpy * 195, tps * PROOF, 2 * nu * n / 8)
        )
# bytes per segment of a block
win = 2 * H0 * 300
used = sum([1, 2 * psi[1], 2 * psi[2]][k] * (2 * H[k] + G) * 41 for k in range(3))
print(
    "window of two epochs at 0.3 kB %.3g, %.3g" % (win * 7500, win * 3.75e6),
    "forced share at which the caps reach it",
    ["%.4f" % (psi[k] + (win - used) / ((2 * H[k] + G) * 41)) for k in (1, 2)],
)
# Poisson lanes, rate r a year: share of segments with age class >= k (birth uniform in its period)
for r in (1000, 316, 200, 100, 52, 12):
    q = lambda k: (lambda x: (exp(-x) - exp(-2 * x)) / x)(r * H[k - 1] / bpy)
    a = [q(1), q(2), q(3)]
    le = [1 - a[0], 1 - a[1], 1 - a[2], 1]
    cl = [le[k] * (1 - phi[k + 1]) for k in range(4)]
    sh = [cl[0]] + [cl[k] - cl[k - 1] for k in (1, 2, 3)]
    print(
        "rate",
        r,
        "age>=1,2 %.4f %.5f" % (a[0], a[1]),
        "class shares",
        ["%.4f" % x for x in sh],
        "TB at 50k %.2f" % sum(sh[k] * 3.75e6 * (2 * H[k] + G) * 41e-12 for k in range(3)),
    )
# cover sizes; an answer is two leaves with their paths
ANS = 2 * (96 + 22 * 64)
P = lambda j, x: x // H[j] if j < J else 0
A = lambda j, h: max(P(j, h) - 1, 0) * H[j] if j < J else 0
cov = lambda k, h: sum(max(P(j, h) - 1 - A(k, h) // H[j], 0) for j in range(k))
for y in (5, 20, 40):
    hs = range(int((y - 2.5) * bpy) // H0 * H0, int(y * bpy), H0)
    mx = [max(cov(k, h) for h in hs) for k in (1, 2, 3)]
    av = [sum(cov(k, h) for h in hs) / len(hs) for k in (1, 2, 3)]
    print(
        "year",
        y,
        "cover max",
        mx,
        "mean",
        [round(x) for x in av],
        "per tx lottery only max %.2f mean %.2f, mean at full caps %.2f"
        % (
            sum(psi[k + 1] * mx[k] for k in range(3)),
            sum(psi[k + 1] * av[k] for k in range(3)),
            2 * sum(psi[k + 1] * av[k] for k in range(3)),
        ),
        "MB max",
        [round(x * ANS / 1e6, 2) for x in mx],
    )
print("answer B binary", 2 * (128 + 33 * 32), "ternary", ANS, "path", 24 * 32, 15 * 64)


# Theorem 7 against the classes. M counts young entries filed since the birth; M2 is all that the caps allow, at 50,000
# per second
# least factor that meets the hypothesis: a state born at 0 and spent at x has class max(age class, draw)
def ours(k, T, y):
    res = lambda j, x: (x // H[j] + 2) * H[j] + G - x if j < J else 1e99
    best = 1
    for x in range(0, T, 512):
        a = min(j for j in range(J + 1) if j == J or x < 2 * H[j])
        q = sum(psi[j] for j in range(J + 1) if res(j, x) >= y)
        p = sum((psi[j] if j > a else 1 - phi[a + 1]) for j in range(a, J + 1) if res(j, x) >= y)
        best = max(best, p / q)
    return best


for k, K, T in ((1, 4, 2 * H[1]), (2, 6, 2 * H[2]), (3, 7, H[3]), (3, 7, 2 * H[3])):
    M = psi[0] * (2 * H0 + G) + sum(psi[i] * min(2 * H[i] + G, T) for i in (1, 2)) + psi[3] * T
    M2 = 2 * H0 + G + 2 * sum(psi[i] * (2 * H[i] + G) for i in (1, 2)) + 2 * psi[3] * T
    z = T // (2 * K) * 2 * K
    f = ours(k, z, z // (2 * K))
    lb, lb2 = z / ((4 * K + 2) * M), z / ((4 * K + 2) * M2)
    print(
        "k",
        k,
        "K",
        K,
        "T yr %.1f y/H0 %.1f M/H0 %.2f bound %.2f ours %.0f ratio %.0f; all caps: M/H0 %.2f bound %.2f ratio %.0f"
        % (T / bpy, z / (2 * K) / H0, M / H0, lb, f, f / lb, M2 / H0, lb2, f / lb2),
    )
for n in (256, 384):
    rec = ceil((n + 254) / 8)
    print(
        n,
        "rec",
        rec,
        "body",
        3 * n // 8 + 27 + rec,
        "nf,lab,cm,scm,rec",
        3 * n // 8 + 6 + rec,
        "spr",
        n - 85,
        (n - 88) / 2,
        "prf",
        n - 48 - log2(14),
        (n - 48) / 2 - 1 - log2(14),
        "stat",
        91 + 40 - n,
    )
for n, e in ((256, 128), (384, 256)):  # queries at which each term reaches 1, as powers of two, with N=2^45
    sol = lambda f: max(x / 100 for x in range(100 * n) if f(x / 100) <= 1)
    print(
        n,
        "cr",
        n / 2,
        round(n / 3, 1),
        "ks classical",
        sol(lambda x: 2 ** (x - e) + 2 ** (2 * x + 1 - n)),
        "quantum, N proofs",
        sol(lambda x: 2 ** (45 + 2 * x - e) + 2 ** (45 + 3 * x - n)),
        "one proof",
        sol(lambda x: 2 ** (2 * x - e) + 2 ** (3 * x - n)),
    )
print(
    "provers' queries 2^%.1f" % (45 + log2(3.2e6)),
    "entry bytes",
    32 + 5 + 4,
    48 + 5 + 4,
    "ternary segment",
    3 * 32 + 27 + 72,
    "ladder segment",
    3 * 32 + 27 + 72 - 1 + 10 * 5,
)
print("2^45 years", 2**45 / (3.75e6 * bpy), "keygen", 22 * 512 * 3 * 256, "sign", 22 * 512 * 3)
print(
    "tables a year %.0f" % sum(bpy / h for h in H[:J]),
    "age-forced entries per lane",
    [(2 * H[k] + G - 2) // H[k - 1] // 2 + 1 for k in (1, 2)],
    "years to 1 TB, one class, 100 tx/s %.1f" % (1e12 / 41 / 7500 / bpy),
)
# Ladder circuit, in hash calls, without the signature. From class 0: no draw (-1), ten more labels (+10), which add a
# call each to the public input and the context (+2).
# A slot hashes its entry in the anchor, a label, a leaf and a path, so it costs its ternary depth plus 3.
BASE = CALLS[0] - 1 + 10 + 2


def lad(x, Js):
    a = lambda j: max((x >> j) - 1, 0) << j
    return [(j, p) for j in range(Js) for p in range((a(j + 1) if j < Js - 1 else 0) >> j, a(j) >> j)]


for y, E in ((1, 103), (5, 512), (10, 1024), (20, 2048), (40, 4096)):
    for nu in (7500, 3.75e6):
        c = [BASE + sum(ceil(log(nu * (H0 * 2**j + G) / 2, 3)) + 3 for j, p in lad(x, 11)) for x in range(E)]
        s = [len(lad(x, 11)) for x in range(E)]
        print(
            "ladder to epoch",
            E,
            "nu",
            nu,
            "max slots",
            max(s),
            "mean last half %.1f" % (sum(s[E // 2 :]) / len(s[E // 2 :])),
            "max calls",
            max(c),
        )
# merging at 50,000 a second: one step for 16 proofs, then steps for 8 merges at every level above
m16, m8 = [int(x) / 1e3 for x in re.findall(r'prove (\d+) ms', open('circuit/merge.out').read())[:2]]
print(
    "merging: s a transaction, two levels %.3f; cores, all levels %.0f"
    % (m16 / 16 + m8 / 128, 5e4 * (m16 / 16 + m8 / 128 * 8 / 7))
)
print(
    "stream B/tx",
    32 * 10,
    "peak B/s at 50k %.3g" % sum(5e4 * 32 * H0 * 2**j / (H0 * 2**j - G) for j in range(1, 11)),
    "top table B %.3g" % (3.75e6 * 1024 * H0 * 32),
    "labels/yr %.3g" % (3.75e6 * bpy * 87),
    "bound K=24",
    4096 / 98,
)


def ladrun(h0, g, Js, T, mut=''):
    n = ds = st = 0
    for h2 in range(T):
        cv = lad(h2 // h0, Js)
        cv = cv[1:] if mut == 'slot' else cv
        st += sum((p + 2) * (h0 << j) > h2 for j, p in cv)
        cv = set(cv)
        for t2 in range(h2 + 1, h2 + g + 1):
            lo = max(max(t2 - g + (mut == 'ret'), 0) // h0 - 1, 0) * h0
            for h1 in range(t2):
                for t1 in range(h1 + 1, min(h1 + g, t2) + 1):
                    n += 1
                    ds += not (
                        h1 >= lo
                        or any(
                            (j, h1 // (h0 << j)) in cv and t1 < (h1 // (h0 << j) + 1) * (h0 << j) + g - (mut == 'early')
                            for j in range(Js)
                        )
                    )
    return n, ds, st


print(
    "ladder cases,double,unregistered",
    [ladrun(*a) for a in ((2, 1, 4, 200), (3, 2, 4, 300), (3, 3, 5, 300), (4, 2, 6, 500))],
    "mutants",
    [ladrun(3, 2, 4, 200, m) for m in ('slot', 'ret', 'early')],
)
# random nested schedules: active ("on") table slots lie in the cover
random.seed(2)
n = bad = mut = 0
for _ in range(300):
    g = random.randint(1, 3)
    T = 90
    B = [[]]
    x = 0
    while True:
        x += random.randint(g, g + 3)
        if x > T:
            break
        B[0].append(x)
    for j in (1, 2):
        B.append([b for b in B[-1] if random.random() < 0.4])
    B.append([])
    Pj = lambda j, x: sum(b <= x for b in B[j])
    st = lambda j, p: ([0] + B[j])[p]
    Aj = lambda j, h: st(j, Pj(j, h) - 1) if Pj(j, h) else 0
    for h in range(T):
        for k in range(4):
            C = {(j, p) for j in range(k) for p in range(Pj(j, h) - 1) if st(j, p) >= Aj(k, h)}
            C2 = {(j, p) for j, p in C if st(j, p) >= Aj(j + 1, h)}
            for c in range(Aj(k, h), h + 1):
                for j in range(k):
                    cur = c
                    for _ in (0, 1):
                        if cur < Aj(j, h):
                            p = Pj(j, cur)
                            n += 1
                            bad += (j, p) not in C
                            mut += (j, p) not in C2
                            cur = st(j, p + 1)
print("on slots", n, "outside cover", bad, "outside the smaller set (mutant)", mut)
