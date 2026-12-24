# Round errors, expected tries and refusal chances of the parameter sets, by exact counts
from math import comb, log2, factorial as F, ceil
from fractions import Fraction as Fr


def sibdist(N, ht, l):
    # poly[(a)][s]: number of a-subsets of a subtree with s siblings sent (a>0)
    cur = {1: {0: 1}}
    for h in range(ht):
        n = {}
        for a, A in cur.items():
            for s, c in A.items():
                n.setdefault(a, {})
                n[a][s + 1] = n[a].get(s + 1, 0) + 2 * c
            for b, B in cur.items():
                if a + b > l:
                    continue
                D = n.setdefault(a + b, {})
                for s, c in A.items():
                    for t, e in B.items():
                        D[s + t] = D.get(s + t, 0) + c * e
        cur = n
    cur[0] = {1: 1}
    tot = {0: {0: 1}}
    for _ in range(N >> ht):
        n = {}
        for a, A in tot.items():
            for b, B in cur.items():
                if a + b > l:
                    continue
                D = n.setdefault(a + b, {})
                for s, c in A.items():
                    for t, e in B.items():
                        D[s + t] = D.get(s + t, 0) + c * e
        tot = n
    return tot[l]


cl = lambda x: (x - 1).bit_length()
for nm, ng, nw, (N, ht, k, l, eta, g1, g, cap, nz, pl) in [
    ('S short', 480, 496, (3328, 7, 8, 15, 5, 10, 6, 107, 5, 0)),
    ('S fast', 480, 496, (1024, 6, 8, 20, 5, 0, 9, 98, 5, 0)),
    ('P5 short', 1536, 1600, (3072, 7, 16, 17, 6, 10, 2, 113, 7, 0)),
    ('P5 fast', 1536, 1600, (1536, 6, 16, 20, 6, 0, 1, 110, 7, 0)),
    ('plain5', 480, 496, (864, 5, 8, 27, 6, 0, 0, 135, 5, 1)),
    ('plain6', 480, 496, (4352, 8, 8, 17, 6, 0, 0, 136, 5, 1)),
]:
    d = k + l - 1
    hb = cl(N)
    T = -(-ng // (4 << nz))
    n = nz + cl(T)
    gt = cl(n) * (1 - pl)
    Ga = 64 * eta + g1 - log2(comb(N, d + 2))
    tau = 128 + gt - log2(n)
    r = 128 + 3 * (1 - pl) - log2(6)
    if pl:
        # d roots spread over l strata: max product of counts
        q, m = divmod(d, l)
        J = ht * l - log2((q + 1) ** m * q ** (l - m))
        print(nm, 'Ga %.2f tau %.2f r %.2f J %.2f' % (Ga, tau, r, J))
        continue
    J = hb * l + g - log2(F(d) // F(d - l))
    D = sibdist(N, ht, l)
    ok = sum(c for s, c in D.items() if s <= cap)
    assert sum(D.values()) == comb(N, l)
    p = Fr(ok * F(l), 2 ** (hb * l + g))
    tr = -log2(p)
    ka = cl(k)
    print(
        nm,
        'Ga %.2f tau %.2f r %.2f J %.2f lg tries %.2f P(sib<=cap) %.3f max sib %d; J exhaust 2^-%.0f, total refusal 2^%.1f'
        % (Ga, tau, r, J, tr, ok / comb(N, l), max(D), 2**24 * float(p) * 1.4427, log2(nz + ka) - 256),
    )
