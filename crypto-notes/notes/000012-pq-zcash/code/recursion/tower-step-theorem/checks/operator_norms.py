# exact operator norms over all start states with |D| <= T (reachable or not), C calls in a row
from compressed_runs import *


def basis(w, T):
    B = [t for t in itertools.product(range(w.d), repeat=w.V) if sum(c != w.bot for c in t) <= T]
    x = np.zeros((w.d,) * w.V + (len(B),))
    for i, t in enumerate(B):
        x[t + (i,)] = 1
    return x


def opn(A, B, n):
    G = np.zeros((n, n))
    for h in set(A) | set(B):
        d = (A.get(h, (0,))[0] - B.get(h, (0,))[0]).reshape(-1, n)
        G += d.T @ d
    return float(np.sqrt(np.linalg.eigvalsh(G)[-1]))


N = 4096
for V, k, Ts, Cs in ((2, 8, (0, 1, 2), (1, 2, 4, 8)), (3, 3, (0, 1, 2, 3), (1, 3)), (4, 2, (0, 1, 2), (2,))):
    w = W(N, k, V)
    for T in Ts:
        x = basis(w, T)
        w.start = lambda v: x
        print(
            'look-up calls V',
            V,
            'T',
            T,
            [
                (
                    C,
                    round(
                        opn(
                            lookup(w, 0, [('b', y) for y in range(C)], 1),
                            lookup(w, 0, [('b', y) for y in range(C)], 0),
                            x.shape[-1],
                        )
                        / (V / N) ** 0.5,
                        2,
                    ),
                    round((2 * C) ** 0.5 * (2 * T**0.5 + 1 + (T + 1) ** 0.5), 1),
                )
                for C in Cs
            ],
            flush=True,
        )
w = W(N, 2, 5)
for T in (0, 1, 2):
    x = basis(w, T)
    w.start = lambda v: x
    o = []
    for cs in ((0,), (2,), (0, 1), (2, 3, 4), (0, 2, 3), (2, 0, 3, 1), (1, 2, 0, 3, 4), (4, 3, 2, 1, 0)):
        pr = [('m',)] + [('c', c) for c in cs]
        o.append(
            (
                len(cs),
                round(opn(run(w, 2, [0, 1], x, pr, 0, 0), run(w, 2, [0, 1], x, pr, 1, 0), x.shape[-1]) * N**0.5, 2),
                round(2.9 * ((T + 1) * len(cs)) ** 0.5, 1),
            )
        )
    print('pinch calls T', T, o, flush=True)
