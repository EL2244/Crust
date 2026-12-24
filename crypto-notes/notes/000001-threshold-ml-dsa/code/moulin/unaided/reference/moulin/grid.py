"""Sections 2 to 5 of signs-on-lines.md at 18 directions: the sums along lines and the mixer, modulo P, with their transposes."""
import functools
import numpy as np
from .field import P, mul

PRIME, LEVELS, DIRECTIONS, LINES, ATTEMPTS = 193, 97, 18, 670_400, 238
POINTS, COORDINATES, ROW = LEVELS * PRIME**2, 2816 * ATTEMPTS, -(-PRIME // 8)
OUT_FROM, OUT, CLASSES, OWN = 446_906, 82, (422_512, 445_897), (40, 22)
RUNS = (((8, 80), (12, 2), (11, 8), (12, 1), (7, 2)),
        ((8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)),
        ((8, 60), (7, 2), (4, 3), (10, 26), (4, 2)))
WT = np.array([[1] * 4 + [w for w, n in runs for _ in range(n)] for runs in RUNS], dtype=np.int8)
SIGN_BYTES, QUARTER = LEVELS * PRIME * ROW, pow(4, -1, P)
PLACE = np.arange(LINES) + OUT * (np.arange(LINES) >= OUT_FROM)             # the place of each line in the list


class Sums:
    """Step 1 of Nonce under the public signs of bytes_0 to bytes_17."""

    def __init__(self, signs):
        kind = np.zeros(DIRECTIONS * PRIME**2, dtype=np.int64)
        kind[PLACE] = np.searchsorted(CLASSES, np.arange(LINES), side="right")
        bits = np.unpackbits(np.frombuffer(b"".join(signs), np.uint8).reshape(DIRECTIONS, LEVELS, PRIME, ROW), axis=3, bitorder="little")
        weight = WT[kind].reshape(DIRECTIONS, PRIME, PRIME, LEVELS).transpose(0, 3, 1, 2)
        self.factor = weight * (1 - 2 * bits[..., :PRIME].astype(np.int8))  # wt(m) pub(a, m, i_0, j_0)

    def __call__(self, x):
        """Points, first and second own signs to all short sums and then all long sums."""
        pt, out = x[:POINTS].reshape(LEVELS, PRIME, PRIME), np.zeros((2, DIRECTIONS, PRIME, PRIME), dtype=np.int64)
        for a in range(DIRECTIONS):
            for m in range(LEVELS):
                out[int(m >= 4), a] += self.factor[a, m] * np.roll(pt[m], (-a * m, -a * a * m), (0, 1))
        short, long = (out.reshape(2, -1)[:, PLACE] + np.array(OWN)[:, None] * x[POINTS:].reshape(2, LINES)) % P
        return np.concatenate([mul(short, QUARTER), long])

    def transposed(self, g):
        g = np.stack([mul(g[:LINES], QUARTER), g[LINES:]])
        at, pt = np.zeros((2, DIRECTIONS * PRIME**2), dtype=np.int64), np.zeros((LEVELS, PRIME, PRIME), dtype=np.int64)
        at[:, PLACE] = g
        at = at.reshape(2, DIRECTIONS, PRIME, PRIME)
        for a in range(DIRECTIONS):
            for m in range(LEVELS):
                pt[m] += np.roll(self.factor[a, m] * at[int(m >= 4), a], (a * m, a * a * m), (0, 1))
        return np.concatenate([pt.ravel(), OWN[0] * g[0], OWN[1] * g[1]]) % P


@functools.cache
def _character():
    """The transform of two periods of the quadratic character modulo LINES - 1."""
    chi = -np.ones(LINES - 1)
    chi[np.arange(LINES - 1, dtype=np.int64) ** 2 % (LINES - 1)] = 1
    chi[0] = 0
    return np.fft.rfft(np.tile(chi, 2), 2**21)


def _convolve(x):
    """The sums over j of chi(i - j) x_j modulo P, on limbs of 15 bits in floating point, with a test of the error."""
    out = 0
    for shift in (0, 15, 30):
        wide = np.fft.irfft(_character() * np.fft.rfft((x >> shift & 2**15 - 1).astype(float), 2**21), 2**21)[LINES - 1:2 * LINES - 2]
        assert np.abs(wide - np.rint(wide)).max() < 0.01
        out = out + mul(np.rint(wide).astype(np.int64) % P, 2**shift)
    return out


def mixer(en):
    """The kept values of U en. The character is odd, so chi(s - r) = -chi(r - s)."""
    return (np.concatenate([[(en % P).sum(dtype=object) % P], en[1:] - en[0] - _convolve(en[1:])]).astype(np.int64) % P)[:COORDINATES]


def mixer_transposed(g):
    g = np.concatenate([g, np.zeros(LINES - COORDINATES, dtype=np.int64)])
    return np.concatenate([[(g[0] - g[1:].sum(dtype=object)) % P], g[1:] + g[0] + _convolve(g[1:])]).astype(np.int64) % P
