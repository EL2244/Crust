"""The test on a returned token: places and bound for each size of crew, by exact sums over scores."""
from functools import lru_cache
from math import log2

import numpy as np

SIGMA_LOCK, LEVEL, MISS, ZERO = 4.250945, 192, 2.0**-20, 12
ROWS = {int(t): (int(n), int(b)) for t, n, b in (x.replace(":", ",").split(",") for x in """
2:37,1383 3:39,1447 4:41,1503 5:42,1533 6:43,1568 7:44,1583 8:45,1617 9:46,1632
10:47,1664 11:48,1695 12:49,1720 13:49,1711 14:50,1742 15:50,1736 16:51,1764 17:52,1782
18:52,1783 19:53,1800 20:53,1809 21:54,1833 22:54,1838 23:55,1858 24:55,1863 25:56,1877
26:56,1879 27:56,1876 28:57,1897 29:57,1896 30:58,1927 31:58,1929 32:58,1928 33:59,1946
34:59,1945 35:59,1948 36:60,1970 37:60,1960 38:60,1967 39:61,1988 40:61,1996 41:61,1989
42:62,2017 43:62,2015 44:62,2017 45:63,2037 46:63,2034 47:63,2035 48:64,2061 49:64,2053
50:64,2062 51:64,2051 52:65,2080 53:65,2074 54:65,2078 55:66,2099 56:66,2106 57:66,2096
58:66,2094 59:67,2128 60:67,2129 61:67,2136 62:67,2131 63:68,2145 64:68,2150 65:68,2142
66:68,2143 67:69,2161 68:69,2164 69:69,2167 70:69,2167 71:70,2189 72:70,2196 73:70,2196
74:70,2184 75:71,2208 76:71,2207 77:71,2205 78:71,2207 79:72,2231 80:72,2231 81:72,2225
82:72,2229 83:72,2237 84:73,2257 85:73,2257 86:73,2263 87:73,2254 88:73,2256 89:74,2266
90:74,2273 91:74,2276 92:74,2272 93:75,2297 94:75,2296 95:75,2302 96:75,2309 97:75,2304
98:76,2317 99:76,2314 100:76,2318 101:76,2315 102:76,2316 103:77,2340 104:77,2339 105:77,2341
106:77,2337 107:77,2337 108:78,2364 109:78,2361 110:78,2365 111:78,2360 112:78,2364 113:78,2357
114:79,2378 115:79,2378 116:79,2377 117:79,2378 118:79,2386 119:80,2405 120:80,2413 121:80,2410
122:80,2407 123:80,2402 124:81,2424 125:81,2415 126:81,2422 127:81,2428 128:81,2430
""".split())}  # size of the crew: places, bound


def gap(t, bits=7, extra=0.0):
    """Distribution of d, the returned sum less the token at one place on a true pass, modulo 2^bits."""
    step, grid = 2 ** (11 - bits), np.arange(2048)
    centred = (grid + 1024) % 2048 - 1024
    noise = sum(np.exp(-(centred + 2048 * k) ** 2 / (2 * t * (SIGMA_LOCK**2 + extra))) for k in (-1, 0, 1))
    one = np.zeros(2048)
    one[np.arange(1 - step // 2, step // 2 + 1) % 2048] = 1 / step  # rounding a uniform value adds one of these
    x = np.maximum(np.fft.irfft(np.fft.rfft(noise / noise.sum()) * np.fft.rfft(one) ** (t - 1), 2048), 0)
    d = np.zeros(2**bits)
    np.add.at(d, (grid + step // 2) // step % 2**bits, x)  # the last rounding makes the sum a multiple of the step
    return d / d.sum()


def weight(t, bits=7):
    d = (np.arange(2**bits) + 2 ** (bits - 1)) % 2**bits - 2 ** (bits - 1)
    unit = 10 * t if bits == 7 else int(t * (SIGMA_LOCK**2 + (4 ** (11 - bits) - 1) / 12) / 4)
    return (2 ** (12 - bits) * d - t) ** 2 // unit


def tally(mass, score, places, most):
    """Mass of each total score up to most, over independent places, and a scale in bits."""
    keep = {}
    for m, s in zip(mass, score):
        if s <= most:
            keep[int(s)] = keep.get(int(s), 0) + m
    total, scale = np.zeros(most + 1), 0.0
    total[0] = 1
    for _ in range(places):
        new = np.zeros(most + 1)
        for s, m in keep.items():
            new[s:] += m * total[: most + 1 - s]
        top = new.max()
        total, scale = new / top, scale + log2(top)
    return total, scale


def test(t, places, bits=7):
    """The least bound that a true pass exceeds with chance under 2^-20, and log2 of the chance that a guess keeps it."""
    score = weight(t, bits)
    true, scale = tally(gap(t, bits), score, places, 40 * places + 600)
    bound = int(np.argmax(1 - np.cumsum(true * 2.0**scale) < MISS))
    guess, scale = tally(np.full(2**bits, 2.0**-bits), score, places, bound)
    return bound, log2(guess.sum()) + scale


@lru_cache(None)
def token(t, bits=7):
    """The row of the appendix of the specification: places, bound and log2 of the chance of a guess, counted in integers."""
    if bits != 7:
        return search(t, bits)
    return ROWS[t] + (log2(counted(t, *ROWS[t])) - 7 * ROWS[t][0],)


def search(t, bits=7):
    """The least number of places at which a guess passes with chance 2^-192 at most, with its bound and level."""
    places = int(LEVEL * 40 / -test(t, 40, bits)[1]) - 7
    assert test(t, places, bits)[1] > -LEVEL
    while test(t, places, bits)[1] > -LEVEL:
        places += 1
    return (places,) + test(t, places, bits)


@lru_cache(None)
def counted(t, places, bound):
    """The number of vectors modulo 128 whose score is at most the bound, in integers."""
    width, counts = 7 * places + 1, {}
    for d in range(-64, 64):
        score = (32 * d - t) ** 2 // (10 * t)
        counts[score] = counts.get(score, 0) + 1
    total, mask = 1, (1 << width * (bound + 1)) - 1
    for _ in range(places):
        total = sum(m * (total << width * s & mask) for s, m in counts.items() if s <= bound)
    return sum(total >> width * s & (1 << width) - 1 for s in range(bound + 1))


def refused(t, places, bound):
    """log2 of the chance to refuse a true pass, when each draw is also rounded to an integer."""
    true, scale = tally(gap(t, 7, 1 / 12), weight(t), places, 40 * places + 900)
    return log2(1 - np.cumsum(true * 2.0**scale)[bound])
