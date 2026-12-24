# search for a 4-gate NAND step function of longest period, among those with two gates on distinct inputs and a gate
# that reads a gate
import itertools

s = 4
best = (0,)
ops = lambda g: [(a, b) for a in range(s + g) for b in range(a, s + g)]
for G in itertools.product(*[ops(g) for g in range(s)]):

    def st(u):
        r = [u >> i & 1 for i in range(s)]
        for a, b in G:
            r.append(1 ^ (r[a] & r[b]))
        return sum(v << i for i, v in enumerate(r[s:]))

    nx = [st(u) for u in range(16)]
    if sum(a != b for a, b in G) < 2 or not any(b >= s for a, b in G):
        continue
    for u in range(16):
        v = nx[u]
        n = 1
        while v != u and n < 17:
            v = nx[v]
            n += 1
        if n < 17 and n > best[0]:
            best = (n, G, u)
print(best)
