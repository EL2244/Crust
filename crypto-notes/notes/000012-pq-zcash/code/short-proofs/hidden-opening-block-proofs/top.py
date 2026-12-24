# The top layer: layered front, switch and the one-row last level on 50 cells a call. Prints calls, t, bytes of the last
# level, model seconds, shape.
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'flat-block-proof'))
import rounds as C

lam = 132
rounds = lambda l: 25 + l + 8 * (l + 12) + 7 + 12  # for 2^l calls
fr = lambda l: 16 * (2 + 50 + 2 * l + 8 * (2 * l + 23) + 7) + 3 + rounds(l) * 2.54 / 8


def top(J, TG):
    cells = 50 * J
    o = {}
    for H in range(22, 40):
        k = H << 4
        w = -(-cells // (4 * k))
        if 4 * w * k > 1.025 * cells:
            continue
        for t, g in TG:
            f0 = {17: 1.7, 15: 1.8, 14: 1.85, 13: 1.95, 12: 2.05, 11: 2.2, 10: 2.3}[t]
            for f in (f0 - 0.08, f0 + 0.07):
                G = 1 << C.cl(k)
                n = -(-int(f * k * 2 ** ((lam - g) / t)) // G) * G
                x = C.last(lam, w, 4, H, n, t, g)
                if x:
                    b, s = (
                        t * 16 * w
                        + 32 * C.sib(t, n)[0]
                        + 32
                        + 32 * (C.cl(w) + 4)
                        + 16 * H
                        + 16 * x['p']
                        + 256
                        + 4 * (k - 1)
                        + 6,
                        n * C.tcol(w, k, 1) + 33e-9 * 2**g + x['p'] * w * (k + G) * 1e-9,
                    )
                    if t not in o or b + 400 * s / (0.9 * 1.75 ** (10 - t)) < o[t][0]:
                        o[t] = (b + 400 * s / (0.9 * 1.75 ** (10 - t)), b, s, (w, 4, H, n, t, g), x)
    return o


TG = dict(((17, 17), (15, 18), (14, 19), (13, 20), (12, 21), (11, 22), (10, 23)))
if __name__ == '__main__':
    for J in map(int, sys.argv[1:] or (816, 896, 976)):
        for t, x in top(J, TG.items()).items():
            print(J, t, round(x[1]), round(x[2], 4), x[3], flush=True)
