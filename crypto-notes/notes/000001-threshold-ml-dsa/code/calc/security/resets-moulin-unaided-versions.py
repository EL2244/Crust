#!/usr/bin/env python3
# python3 resets-moulin-unaided-versions.py
# Two stored versions of one share under one online pad (unaided Moulin, round 4), at the true q, P and sizes.
# Signers: a hit honest party i, a good honest party g, and corrupt others. The good party never sends on
# the two digests used here, so the pad between i and g stays unknown and no round closes.
# The adversary stores versions sq_i + eps by a resumed copy in the key session, restarts the batch on the
# same string, and reads the differences of round-4 messages on one digest.
# Only round 4 is played. A version is the stored share plus its shift, with the blinds moved so that the list for C11
# stays equal. Challenges are drawn at random in place of Pick, and the pads with corrupt signers, which are known, are left out.
import hashlib, random
q = 8380417; P = 240 * q * 2**13 + 1; N = 256; ELL = 5
psi = pow(1753, 1, q)                       # a primitive 512th root of unity modulo q
assert pow(psi, 256, q) == q - 1
roots = [pow(psi, 2 * k + 1, q) for k in range(N)]
import numpy as np
V = np.array([[pow(r, j, q) for j in range(N)] for r in roots], dtype=object)
Vi = np.array([[pow(r, -j, q) * pow(N, -1, q) % q for r in roots] for j in range(N)], dtype=object)
def ntt(a): return V.dot(np.array(a, dtype=object)) % q
def intt(a): return Vi.dot(a) % q
def mul(a, b): return [int(x) for x in intt(ntt(a) * ntt(b) % q)]
def div(a, b):
    B = ntt(b); assert all(int(x) != 0 for x in B)
    return [int(x) for x in intt(ntt(a) * np.array([pow(int(x), -1, q) for x in B], dtype=object) % q)]
def stream(key, label, n, m):
    out = hashlib.shake_256(key + label).digest(16 * n)
    return [int.from_bytes(out[16 * k:16 * k + 16], "little") % m for k in range(n)]
def ball(rng):
    c = [0] * N
    for k in rng.sample(range(N), 49): c[k] = rng.choice([1, q - 1])
    return c

def play(seed, share_pad, versions):
    rng = random.Random(seed)
    k_ig = rng.randbytes(32)                                 # honest pair key, never shown
    sq = [[rng.randrange(q) for _ in range(N)] for _ in range(ELL)]   # stored share modulo q
    fb = [rng.randrange(q) for _ in range(21)]
    cw = [[rng.randrange(256) - 128 for _ in range(ELL * N)] for _ in range(21)]
    L = rng.randrange(1, q)                                  # Lagrange weight, public
    y = [[rng.randrange(q) for _ in range(N)] for _ in range(ELL)]    # fixed by the string and sid
    zs = stream(k_ig, b"share|dgfin|lw", ELL * N, q) if share_pad else [0] * (ELL * N)
    flat = lambda v: [x for r in v for x in r]
    def c11(sqv, fbv): f = flat(sqv); return [(sum(a * b for a, b in zip(w, f)) + m) % q for w, m in zip(cw, fbv)]
    listed = c11(sq, fb)
    def round4(sqv, c, dg):                                  # the honest step, on a version of the store
        cov = stream(b"cover-of-node", dg, ELL * N, P)       # a function of node and digest
        pad = stream(k_ig, b"online|4|" + dg, ELL * N, P)
        s = [[(L * a + zs[N * j + t]) % q for t, a in enumerate(r)] for j, r in enumerate(sqv)]
        z = [[(a + b) % q for a, b in zip(y[j], mul(c, s[j]))] for j in range(ELL)]
        return [(a + b + d) % P for a, b, d in zip(flat(z), cov, pad)]
    used = -1; zz = []                                       # the first run on the stored share is no restart
    cs = [ball(rng), ball(rng)]
    for c, dg in zip(cs, [b"digest-1", b"digest-2"]):
        base = round4(sq, c, dg); used += 1
        lo = [0] * (ELL * N); hi = [q] * (ELL * N)           # z lies in [lo, hi)
        for _ in range(23):
            mid = [(a + b) // 2 for a, b in zip(lo, hi)]
            t = [(q - m) % q for m in mid]                   # z + t wraps exactly if z >= mid
            if versions:
                cL = [x * L % q for x in c]
                eps = [div(t[N * j:N * j + N], cL) for j in range(ELL)]
            else:
                eps = [[0] * N for _ in range(ELL)]          # control: a plain copy, one version
            sqv = [[(a + e) % q for a, e in zip(sq[j], eps[j])] for j in range(ELL)]
            e = flat(eps)
            fbv = [(m - sum(a * b for a, b in zip(w, e))) % q for w, m in zip(cw, fb)]
            assert c11(sqv, fbv) == listed                   # the version passes C2 on its list for C11
            d = [(a - b) % P for a, b in zip(round4(sqv, c, dg), base)]
            used += 1
            for k in range(ELL * N):
                if hi[k] - lo[k] > 1:
                    if d[k] == (t[k] - q) % P and t[k] != 0: lo[k] = mid[k]
                    else: hi[k] = mid[k]
        zz.append(lo)
    dc = [(a - b) % q for a, b in zip(*cs)]
    got = flat([div([(a - b) % q for a, b in zip(zz[0][N * j:N * j + N], zz[1][N * j:N * j + N])], dc) for j in range(ELL)])
    piece = [(L * a + b) % q for a, b in zip(flat(sq), zs)]
    stored = [L * a % q for a in flat(sq)]
    return used, sum(a == b for a, b in zip(got, piece)), sum(a == b for a, b in zip(got, stored))

ok = True
for name, pad, ver, want in [("as specified, versions", True, True, (1280, 0)),
                             ("no pad labelled share, versions", False, True, (1280, 1280)),
                             ("as specified, one version (control)", True, False, (0, 0))]:
    rows = [play(s, pad, ver) for s in range(3)]
    print(name + ": restarts, right of 1280 in the padded piece, right of 1280 in L*sq:", rows)
    ok &= all(abs(r[1] - want[0]) <= 2 and abs(r[2] - want[1]) <= 2 for r in rows)
print("PASS" if ok else "FAIL")
