# share of payments that do not fit under the two other age fits of 2020/1550, Table 3, density (ln t)^(a-1) t^-b, t in
# 600 s blocks, cut at chain age
import numpy as np

E = 4096.0


def mk(a, b, lo, Y, w0):
    x = np.linspace(np.log(lo), np.log(Y), 200001)
    p = x ** (a - 1) * np.exp((1 - b) * x)
    c = np.cumsum(p)
    c /= c[-1]
    return lambda t: np.where(t < lo, w0 * t / lo, w0 + (1 - w0) * np.interp(np.log(np.maximum(t, lo)), x, c))


for a, b, lo in ((0.151, 0.86, 10), (0.062, 0.585, 2)):
    w0 = (1 - (1 + lo) ** -0.172) / 0.9
    for K, e in ((64, 128), (128, 256), (256, 512), (512, 1022)):
        F = mk(a, b, lo, e * E, w0)
        u = (np.arange(400) + 0.5) / 400
        z = F((1 - u) * E)
        o = 1 - F((K + 1 - u) * E)
        m = 1 - z - o
        print(
            a,
            b,
            lo,
            'below range',
            round(w0, 2),
            K,
            'mix free, common, worst %',
            [round(50 * float(v.mean()), 2) for v in (o * o + 2 * o * m, o, o + np.minimum(o, m))],
        )
