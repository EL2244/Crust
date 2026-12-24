"""The size reduction in solutions of f G - g F = 1 by field norms (Pornin and Prest)."""
import numpy as np


def shorten(F, G, f, g, times):
    """Return (F - k f, G - k g) for an integer k near the projection of (F, G) onto (f, g) in Z[X]/(X^n + 1), found in rounds of 53 leading bits. times is the exact product."""
    twist = np.exp(1j * np.pi * np.arange(len(f)) / len(f))  # p(X) -> p(twist X) turns values at the roots of X^n + 1 into a plain FFT
    excess = lambda p, q: max(max(int(c).bit_length() for c in (*p, *q)) - 53, 0)
    values = lambda p, cut: np.fft.fft(np.array([float(c >> cut) for c in p]) * twist)
    length = lambda p, q: sum(c * c for c in (*p, *q))
    low = excess(f, g)
    u, v = values(f, low), values(g, low)
    while True:
        high = excess(F, G)
        ratio = (np.fft.ifft((values(F, high) * u.conj() + values(G, high) * v.conj()) / (abs(u) ** 2 + abs(v) ** 2)) / twist).real  # projection / 2^(high - low)
        scale = max(high - low + int(np.frexp(abs(ratio).max())[1]) - 53, 0)  # the projection's bits below 2^scale are left to later rounds
        k = np.array([int(c) for c in np.rint(np.ldexp(ratio, high - low - scale))], dtype=object)
        P, Q = F - times(k, f) * (1 << scale), G - times(k, g) * (1 << scale)
        if length(P, Q) >= length(F, G): return F, G  # k = 0, or rounding noise only
        F, G = P, Q
