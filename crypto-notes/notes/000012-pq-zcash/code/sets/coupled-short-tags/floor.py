# stratified floor: LP over shapes, every cell certified by a rescaled dual solution (elastic LP, so no cell is skipped
# on solver status)
import numpy as np, math
from scipy.optimize import linprog
from multiprocessing import Pool

LE = math.log2(math.e)


def br(x, u, sig):
    a = u * (1 - x)
    B = (1 - x) + u * x - u * (1 - x)
    C = -u * x
    with np.errstate(all='ignore'):
        D = np.sqrt(B * B - 4 * a * C)
        w = np.where(B > 0, -2 * C / (B + D), (-B + D) / (2 * a))
    w = np.clip(np.nan_to_num(w, nan=1.0), 2.0**-sig, 1)
    t = -np.log2(w)
    return -np.log2(x + (1 - x) * w) - u * (t - LE * (1 - w))


def run(b, k, l, lamA, logN, c, q0, st=16, sig=512, mst=5):
    K = (k - l - 140) / b
    one = c is None
    c = c or 0
    Ns = np.unique(np.floor(2.0 ** np.arange(0, logN + 0.01, 1 / st)))
    Nu = np.maximum(np.append(Ns[1:] - 1, Ns[-1]), Ns)
    mus = 2.0 ** np.arange(-math.log2(k) - 6, math.log2((lamA - c) / l) - 0.01, 1 / mst)
    RA = lamA - mus * l
    RB = RA - c
    fs = np.array([0.0] if one else [0, 0.3, 0.5, 0.65, 0.8, 0.9, 0.97])
    tt = np.concatenate([[0], 2.0 ** np.linspace(-5, math.log2(sig), 170)])
    ph = tt - LE * (1 - 2.0**-tt)
    w = 2.0**-tt
    tabs = []
    for N, U in zip(Ns, Nu):
        ms = np.unique(
            np.concatenate([np.arange(0, 17), [N], np.floor(2.0 ** np.arange(4, math.log2(N) + 0.01, 1 / 8))])
        )
        ms = ms[ms <= min(N, K)]
        x = (ms / U)[:, None]
        u = np.maximum(mus[None, :] * (N - ms)[:, None], 1e-300)
        pc = mus[None, :] * b * ms[:, None]
        v = br(x, u, sig) + pc
        if one:
            co = (v / RA)[:, :, None]
        else:
            p = x + (1 - x) * w[None, 1:]
            G = np.log2(1 + ((1 - x) * w[None, :-1] / p) * (1 - w[None, 1:]) / (N * p))
            vb = np.minimum(v, (G[:, None, :] - u[:, :, None] * ph[None, None, :-1]).max(axis=2) + pc)
            co = np.maximum(
                (v / RA)[:, :, None],
                np.maximum(vb[:, :, None] - fs * (RB / q0)[None, :, None], 0) / ((1 - fs) * RB[None, :, None]),
            )
        tabs.append((ms, np.minimum.accumulate(co.reshape(len(ms), -1), axis=0)))
    best = 1e9
    Ms = 2.0 ** np.arange(math.log2(K / 120), math.log2(K) + 0.01, 0.125)
    for i, M in enumerate(Ms):
        Mp = Ms[i + 1] if i + 1 < len(Ms) else 1e18
        if Mp * q0 < K:
            continue
        ka = np.array([t[1][np.searchsorted(t[0], M, side='right') - 1] for t in tabs]).T
        A = np.vstack(
            [ka, -np.minimum(Ns, M)[None] / K, np.minimum(np.minimum(Nu, Mp)[None] / K, 1), -Ns[None] / 2.0**logN]
        )
        r = np.concatenate([np.ones(len(ka)), [-1, 1, -1]])
        s = linprog(-r, A_ub=A.T, b_ub=np.ones(len(Ns)), bounds=(0, 1e4), method='highs')
        assert s.status == 0
        y = np.maximum(s.x, 0)
        y /= max(1, (A.T @ y).max())
        best = min(best, r @ y)
    return best


lk = lambda n: (n * 255 - math.lgamma(n + 1) / math.log(2))
k13, k12, k20 = lk(2**13), lk(2**12), lk(2**20)
J = [
    (768, k13, 256, 109.5, 24, 33, 33),
    (768, k13, 256, 125.5, 24, 49, 36),
    (768, k13, 256, 109.5, 24, 33, 34),
    (768, k13, 256, 125.5, 24, 49, 37),
    (768, k13, 8192, 109.5, 24, 33, 28),
    (768, k13, 8192, 125.5, 24, 49, 32),
    (768, k13, 8192, 125.5, 24, 49, 33),
    (792, k13, 256, 109.5, 24, 33, 32),
    (792, k13, 256, 125.5, 24, 49, 36),
    (896, k13, 256, 109.5, 24, 33, 31),
    (896, k13, 256, 125.5, 24, 49, 35),
    (768, k12, 256, 109.5, 24, 33, 30),
    (768, k12, 256, 125.5, 24, 49, 33),
    (768, k20, 256, 109.5, 28, 37, 49),
    (768, k20, 256, 125.5, 28, 53, 55),
    (768, k13, 128, 128 - 16 - math.log2(5 * 1.54) - 0.01, 24, 33, 33),
    (768, k13, 128, 128 - math.log2(5 * 1.33) - 0.01, 24, 49, 36),
    (768, k13, 256, 128 - 47 - 1.1, 24, None, 40),
]


def f(j):
    return run(*j)


if __name__ == "__main__":
    print(
        '(b, k, digest bits, 125.5 - g, log N, log r, q0): a dual bound above q0 excludes q0 strata; log r = None is Theorem 5(b)'
    )
    with Pool() as P:
        for j, r in zip(J, P.imap(f, J)):
            print(j, 'dual bound %.3f' % r, 'excluded' if j[5] and r > j[6] else '', flush=True)
