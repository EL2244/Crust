# Exhaustive test of the coupling lemma (entropy budget, dependence on later labels, win bound) on random nonlinear
# schemes; q0=1.
import numpy as np, itertools, collections, sys

sys.path.insert(0, '..')
from floors import d as DG, psi

PS = psi(DG)
f = lambda x: 2.0 ** (-np.interp(x, DG, PS))


def run(seed, p=4, M=3, B=3, q0=1, s=2):
    rng = np.random.default_rng(seed)
    Y = 2**s
    # x_i depends on (u,y_<i); skewed maps to make posteriors lumpy
    X = [
        np.minimum(
            rng.integers(0, 2**B, (2**M,) + (Y,) * i), rng.integers(0, 2**B, (2**M,) + (Y,) * i) if seed % 2 else 99
        )
        for i in range(p)
    ]
    res = {}
    for r in range(p):
        for Kp in itertools.combinations(range(p - 1), r):
            K = set(Kp) | {p - 1}
            joint = collections.defaultdict(lambda: collections.defaultdict(float))
            # (u,y) uniform; other fibre entry uniform. label p-1's own y is never read: drop it
            for u in range(2**M):
                for y in itertools.product(range(Y), repeat=p - 1):
                    for o in itertools.product(range(Y), repeat=len(Kp)):
                        I = []
                        for i, oo in zip(Kp, o):
                            x = X[i][(u,) + y[:i]]
                            I.append((x >> q0, (y[i], oo) if x & 1 == 0 else (oo, y[i])))
                        I.append(X[p - 1][(u,) + y] >> q0)
                        joint[tuple(I)][(u,) + y] += 1
            tot = sum(sum(v.values()) for v in joint.values())
            nk = [i for i in range(p - 1) if i not in K]
            dd = {i: 0.0 for i in nk}
            Js = [J for t in range(1, len(nk) + 1) for J in itertools.combinations(nk, t)]
            win = {J: 0.0 for J in Js}
            for I, v in joint.items():
                pre = collections.defaultdict(float)
                for t, w in v.items():
                    for l in range(1, p + 1):
                        pre[t[:l]] += w
                for t, w in v.items():
                    a = {i: np.log2(pre[t[: i + 2]] / pre[t[: i + 1]] * Y) for i in nk}
                    for i in nk:
                        dd[i] += w / tot * a[i]
                    for J in Js:
                        win[J] += w / tot * np.prod([min(1, 2 ** -a[i]) for i in J])
            res[Kp] = (dd, win)
    bad = [0, 0, 0]
    tight = 9
    for Kp, (dd, win) in res.items():
        if sum(dd.values()) > (B - q0) * (len(Kp) + 1) + 1e-9:
            bad[0] += 1
        for i, x in dd.items():
            if abs(x - res[tuple(k for k in Kp if k > i)][0][i]) > 1e-9:
                bad[1] += 1
        for J, w in win.items():
            lb = np.prod([f(dd[i]) for i in J])
            tight = min(tight, w / lb)
            bad[2] += w < lb - 1e-12
    return bad, tight


T = np.zeros(3)
mn = 9
for s in range(24):
    b, t = run(s)
    T += b
    mn = min(mn, t)
print("violations (budget, dependence, win bound):", T, " min win/bound", round(mn, 3))
assert not T.any()
