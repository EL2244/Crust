# Section 6, for comparison with Theorem 21: the least size of an ideal tree-opening proof whose message is as long
# as itself, as it would be in a proof that checks another of its kind.
import numpy as np
from math import comb, log2

# N[d][t][s] = number of t-sets of leaves of a full binary tree of depth d whose opening shows s sibling digests
TM, SM = 26, 330


def conv(a, b):
    return np.convolve(a, b)[: SM + 1]


N = [np.zeros(SM + 1, dtype=np.longdouble) for _ in range(TM + 1)]
N[1][0] = 1
res = {}
for d in range(1, 25):
    M = [np.zeros(SM + 1, dtype=np.longdouble) for _ in range(TM + 1)]
    for t in range(1, TM + 1):
        M[t][1:] += 2 * N[t][:-1]
        for u in range(1, t):
            M[t] += conv(N[u], N[t - u])
    N = M
    res[d] = [np.cumsum(x) for x in N]


# best(lam, w, D, msg): least size B in bytes of a proof whose message has B bytes too, in k symbols of a code
# under a tree of depth D with w-byte digests. It opens t leaves and sends msg more bytes; a cheater fills k leaves.
# s is the least sibling count such that the t-sets showing at most s siblings number at least 2^lam C(k,t).
# Returns (B, t, k, s, codeword in MB).
def best(lam, w, D, msg=16):
    b = (1e18,)
    for t in range(2, TM + 1):
        for k in sorted(set(int(t * 1.15**i) + 1 for i in range(1, 60))):
            if k >= 2**D:
                continue
            need = lam + log2(comb(k, t))
            c = res[D][t]
            s = int(np.searchsorted(c, np.longdouble(2) ** need))
            if s > SM:
                continue
            B = (w * s + msg) / (1 - t / k)
            if B < b[0]:
                b = (round(B), t, k, s, round(B / k * 2**D / 1e6))
    return b


for D in (16, 20, 24):
    print('bits 112 depth', D, 'w 32', best(112, 32, D), 'w 60', best(112, 60, D))
