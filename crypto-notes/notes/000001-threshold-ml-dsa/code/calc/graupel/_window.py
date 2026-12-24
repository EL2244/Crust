"""The chance that Graupel's test accepts, from the exact distribution of the noise E on uniform residues.

The test opens v = E + r + L theta modulo M = 769^4 and accepts if (group(v) - top(r)) mod 32 lies in the window.
The chance is a sum over Fourier terms of E against the window. Terms above degree 2,000 are left out: the
smoothing part of E damps them below 2^-100.
"""
import numpy as np

P = 769
M = P**4
Q = 8380417
MAPS = (
    ([36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]),
    ([40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16], [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140]),
)
SQUARES = ((223, 17365), (123, 31483))
SMOOTHING = ((40, 1), (40, 300), (40, 90000), (99, 385727))
TERMS = 2000


def counts(step):
    """Residues that a step map sends to each value."""
    out = {0: 33}
    for width, value in zip(*step):
        out[value] = out.get(value, 0) + width
        out[-value] = out.get(-value, 0) + width
    return out


def unit():
    """Distribution of one look-up in each map, added."""
    out = np.zeros(2 * 339 + 1)
    for a, m in counts(MAPS[0]).items():
        for b, n in counts(MAPS[1]).items():
            out[339 + a + b] += m * n / P**2
    return out


UNIT_VARIANCE = sum(2 * w * v * v for m in MAPS for w, v in zip(*m)) / P
MEANS = [n * w * UNIT_VARIANCE for n, w in SQUARES]
L = 4 * MEANS[0] * MEANS[1] / (MEANS[0] + MEANS[1])
turn = lambda x: np.exp(2j * np.pi * (x % M) / M)


def noise_terms():
    """E exp(2 pi i k E / M) for k = 1 .. TERMS, with no offset."""
    k, one, out = np.arange(1, TERMS + 1, dtype=np.int64), unit(), np.ones(TERMS, complex)
    size = 1 << 18
    wrapped = np.zeros(size)
    wrapped[np.arange(-339, 340) % size] = one
    for n, weight in SQUARES:
        reach = int(9 * (n * UNIT_VARIANCE) ** 0.5)
        mass = np.fft.ifft(np.fft.fft(wrapped) ** n).real[: reach + 1]
        mass[1:] *= 2
        squares = weight * np.arange(reach + 1, dtype=np.int64) ** 2 % M
        out *= np.array([mass @ turn(j * squares) for j in k])
    values = np.arange(-339, 340, dtype=np.int64)
    for n, weight in SMOOTHING:
        out *= np.array([one @ turn(j * weight * values) for j in k]) ** n
    return out


def accept(terms, offset, first, last, shift=0.0):
    """The chance to accept, averaged over theta of mean -shift^2/2 and deviation shift."""
    k = np.arange(1, TERMS + 1, dtype=np.int64)
    weights = [(M + 2**i) >> (i + 1) for i in range(12)]
    edge = lambda g: -(-P * (g % 32) // 32) * P**3 + g // 32 * M
    total, flat = np.zeros(TERMS, complex), 0
    for bits in range(4096):
        mask = sum(w for i, w in enumerate(weights) if bits >> (11 - i) & 1)
        low, high = edge((bits >> 7) + first) - mask - offset, edge((bits >> 7) + last + 1) - mask - offset
        total += turn(-k * (low % M)) - turn(-k * (high % M))
        flat += high - low
    window = total / 4096 / M / (1 - turn(-k))
    w = 2 * np.pi * k * L / M
    moved = np.exp(-1j * w * shift**2 / 2 - w * w * shift**2 / 2)
    return flat / 4096 / M + 2 * (terms * moved * window).real.sum()
