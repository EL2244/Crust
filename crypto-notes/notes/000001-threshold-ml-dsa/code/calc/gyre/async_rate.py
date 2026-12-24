# The chance that an attempt of the Gyre circuit passes the public test, for a circuit with narrower masks (second mask on
# [-8, 8)) and for the specified one (second mask on [-9, 8]), with uniform opened values, a uniform challenge and a low part t0 drawn
# uniformly, as for a uniform t. Prints 1 - p, the chance that one attempt fails.
# Run: python3 calc/gyre/async_rate.py
import random
from math import comb

Q = 8380417
BETA, GAMMA2, OMEGA = 196, 261888, 55
random.seed(20261202)

def challenge():
    c = [0] * 256
    for i in random.sample(range(256), 49):
        c[i] = random.choice((-1, 1))
    return c

def times(c, t):
    # c t in Z[X]/(X^256 + 1), for a ring element t with small integer coefficients.
    out = [0] * 256
    for i, ci in enumerate(c):
        if ci:
            for j in range(256):
                k = i + j
                if k < 256:
                    out[k] += ci * t[j]
                else:
                    out[k - 256] -= ci * t[j]
    return out

def rate(low, high, up, down, trials_keys=20, trials_c=20):
    # v is uniform on [low, high]; a coefficient may take a hint if v + up + e > gamma2 or v - down + e <= -gamma2.
    width = high - low + 1
    # v = floor((psi' + w1)/16) - shift for psi' uniform mod q: each value of the window has chance 16/q.
    window = width * 16 / Q
    psi = ((Q - 16 * BETA) / Q) ** 1280
    hs = []
    for _ in range(trials_keys):
        t0 = [[random.randint(-4095, 4096) for _ in range(256)] for _ in range(6)]
        for _ in range(trials_c):
            c = challenge()
            probs = []
            for poly in t0:
                for e in times(c, poly):
                    hi = max(0, min(width, high - (GAMMA2 - up - e)))
                    lo = max(0, min(width, (-GAMMA2 + down - e) - low + 1))
                    probs.append(min(1.0, (hi + lo) / width))
            dist = [1.0] + [0.0] * OMEGA
            for p in probs:
                for k in range(OMEGA, 0, -1):
                    dist[k] = dist[k] * (1 - p) + dist[k - 1] * p
                dist[0] *= 1 - p
            hs.append(sum(dist))
    h = sum(hs) / len(hs)
    return psi * window ** 1536 * h

narrower = rate(-261684, 261682, 8, 7)
specified = rate(-261683, 261682, 9, 8)
print("narrower masks:    1 - p = %.4f" % (1 - narrower))
print("specified circuit: 1 - p = %.4f" % (1 - specified))
