"""sim.py FILE SEED KEYS BATCHES PAIRS: the law of batches and phases in the clear, from SPEC.md 5 to 8 (kappa 5); output as run.py writes it.
Pairs of challenges come from a pool of PAIRS selections out of 32 points, each use turned by a random power of X."""
import sys
from clear import *
g = np.random.default_rng(int(sys.argv[2])); P = 16291530649; kap = 5; G = 16; W = writer(sys.argv[1], kap)
F = [712483534798848, 691105809543520, 670369512636739, 650255398329884, 630744798333753, 611819604492168, 593462251975454,
     575655702978190, 558383430906100, 541629405037407, 525378075644419, 509614359561535, 494323626186269, 479491683900317,
     465104766898046, 451149522410191, 437612998310893, 424482631096594, 411746234225608, 399391986807559, 387408422632196,
     375784419527382, 364509189036396, 353572266404967, 342963500868732, 332673046232125, 322691351729934, 313009153163057,
     303617464300223, 294507568537703, 285671010809262, 277099589738856, 268785350028778, 260720575076197, 252897779811232,
     245309703749919, 237949304255618, 230809750002607, 223884414635805, 217166870620721, 210650883277940, 204330404996601,
     198199569621492, 192252687008565]
A = [71378065018238, 142620356097795, 213727131505162, 284698649015561, 355535165913880, 426236938995603, 496804224567744,
     567237278449775, 637536355974553, 707701711989245, 777733600856255, 847632276454141, 917397992178540, 987031000943086,
     1056531555180323]
F, A = np.array(F), np.array(A)
part = [(5, [-1648, 1470, 228, -382], [-273, 360, 297, 400], 8, [0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821, 275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877]),
        (6, [1392, 1940, -1852, 1094, -818, -1104, 1722, 104, 986], [177, -966, -64, 250, 833, -243, 441, -597, 279], 16, [0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477])]
tab = []
for m, a, r, h, core in part:
    n = len(a); sg = 2.0 * (np.arange(1 << n + 4)[:, None] >> np.arange(n + 4) & 1) - 1; T = (sg[:, :n] @ a + sg[:, :n] @ r * sg[:, n:].sum(1)) / 4; assert (T == np.rint(T)).all()
    H = np.array([[(-1.0) ** ((core[u // h] >> v // h & 1) + bin(u % h & v % h).count('1')) for v in range(32 * m)] for u in range(32 * m)]); assert (H @ H.T == 32 * m * np.eye(32 * m)).all(); tab.append((m, n + 4, T, H))
hb = np.array([2.0] * 5 + [9.0] * 6)[:, None]; tried = 0
def key():
    global tried
    while True:
        tried += 1; s = (3 * g.integers(-1, 2, 2816) + g.integers(-1, 2, 2816)).reshape(11, 256).astype(float); S = fw(s); Gam, Gp = bw((hb * abs(S) ** 2).sum(0)), bw((abs(S[:5]) ** 2).sum(0))
        if Gam[0] <= 114679 and (Gam[1:128] ** 2).sum() <= 1045557020 and Gp[0] <= 9204 and (Gp[1:128] ** 2).sum() <= 11500000: return S, Gam
def nonces():
    o = []
    for m, n, T, H in tab: r = g.integers(0, 2 << n, (32 * m, 256)); o.append(((2.0 * (r >> n) - 1) * (H @ h256(T[r & (1 << n) - 1]))).reshape(32, m, 256))
    return np.concatenate(o, 1)
def select():
    c = np.zeros((32, 256)); i = np.argpartition(g.random((32, 256)), 49, axis=1)[:, :49]; np.put_along_axis(c, i, 2.0 * g.integers(0, 2, (32, 49)) - 1, 1)
    c = c[(auto(c)[:, 1:128] ** 2).sum(1) <= 1450]; C = fw(c)
    for b in range(1, len(c)):
        p = abs(C[:b] + C[b]) ** 2; y0 = np.rint(p.mean(1)); s = np.rint(((p ** 2).mean(1) - y0 ** 2) / 2); z = 13984475 - 114679 * y0; k = np.flatnonzero((z >= 0) & (4 * 1045557020 * s <= z * z))
        if len(k): return c[k[0]], c[b]
pool = [select() for _ in range(int(sys.argv[5]))]; none = sum(x is None for x in pool); C = np.array([x for x in pool if x is not None]); Au = auto(C); C4 = np.concatenate([C, -C, C], 2)
above = lambda l, u: (u[:, None] < l).sum(1)
def kits():
    n = G * kap; u = g.integers(0, 1 << 50, n); o = []
    for x in (u, (1 << 50) - 1 - u):
        r = g.integers(0, 1 << 34, n); E = (above(F, x) - 1 << 27) - (above(A, g.integers(0, 1 << 50, n)) - 15 << 23) + g.integers(0, 1 << 23, (n, 3)).sum(1); o.append((E, r, x < F[0]))
    E, r, live = (np.array(x).T for x in zip(*o)); return E, r, live, (r < P).all(1)
for kk in range(int(sys.argv[3])):
    S, Gam = key(); put = lambda **k: W(kk, **k); put(kind='key', G0=Gam[0], tried=tried, nopair=none / len(pool)); Fm = form(Au.reshape(-1, 256), Gam).reshape(-1, 2)
    for b in range(int(sys.argv[4])):
        u = bw((fw(nonces()) * S.conj()).sum(1)); E, r, live, ok = kits(); cell = r >> 27; er = (E + r) % P; valid = np.flatnonzero(ok).tolist(); nph = min(24, len(valid) // 3)
        put(kind='batch', batch=b, phases=nph, valid=valid, cell=np.where(live, cell, -1)[ok].tolist(), y=np.where(live, (er - (cell << 27)) % P, -1)[ok].tolist())
        def test(a, t):
            i, k = g.integers(len(C)), g.integers(512); s = [-int(C4[i, d, k:k + 256] @ u[a] + Fm[i, d]) for d in (0, 1)]
            x = [int(live[t, d] and admits((s[d] + int(er[t, d])) % P, int(cell[t, d]), 27, P, 2657569003, 9000416779)) for d in (0, 1)]; return s, x, x[0] != x[1]
        phases(put, b, valid, 3, nph, test)
