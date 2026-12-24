# Salt length for the hash adapter, and the error of a tiny list adapter (Section F).
import random

random.seed(1)
# the share of digests that no salt reaches, for a random function with 14-bit digests
for sb in (14, 16, 20):
    im = set(random.randrange(1 << 14) for _ in range(1 << sb))
    print('digest bits 14, salt bits', sb, 'candidate excluded with probability', 1 - len(im) / (1 << 14))
# list adapter: n=6, sigma=4, m=10, no skips, random G1 and G2, one fixed (w, parities of y, c_B), sampled keys;
# the control does not tie p to the seed
n, sg, m = 6, 4, 10
G1 = [random.getrandbits(n) for _ in range(1 << sg)]
G2 = [random.getrandbits(m) for _ in range(1 << sg)]
par = lambda x: bin(x).count('1') & 1


def trial(tie):
    ok = 0
    N = 20000
    for _ in range(N):
        Rm = [random.getrandbits(n) for _ in range(m)]
        wv = 1
        yp = 0
        cb = 0
        z = sum((par(Rm[i] & wv)) << i for i in range(m)) ^ yp
        ok += any(
            (cb ^ G1[s]) != wv and (not tie or (G2[s] ^ sum(par(Rm[i] & (cb ^ G1[s])) << i for i in range(m))) == z)
            for s in range(1 << sg)
        )
    return ok / N


print('list adapter, sampled rate', trial(True), 'bound', 2 ** (sg - m), 'control', trial(False))
