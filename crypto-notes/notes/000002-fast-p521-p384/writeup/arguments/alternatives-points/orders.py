#!/usr/bin/env python3
"""orders.py: the two hand arguments on orders of additions, tried on every scalar of small cases."""
import itertools


def odd_digits(k, w, m):
    """m odd digits below 2^w in absolute value, for an odd k."""
    d = []
    for _ in range(m - 1):
        d.append(k % 2**(w + 1) - 2**w)
        k = (k - d[-1]) >> w
    return d + [k]


def digits(k, w, m):
    """The lowest digit of either parity, then odd digits."""
    d = (k + 2**w) % 2**(w + 1)
    d = d - 2**(w + 1) if d > 2**w else d or 2**(w + 1)
    return [d] + odd_digits((k - d) >> w, w, m - 1)


print("Lowest digit of either parity: pairs (A, B) of disjoint sets of digit positions, with sums equal or opposite for some k in 1 .. 2^(w m) - 1")
print("width digits   pairs  exceptional  of these: not covering 0 .. j  last sums with both end digits in one half, exceptional")
for w, m in [(2, 5), (2, 6), (3, 4), (3, 5), (4, 4), (5, 3)]:
    terms = []
    for k in range(1, 2**(w * m)):
        d = digits(k, w, m)
        assert sum(x << (w * i) for i, x in enumerate(d)) == k and all(x % 2 and abs(x) < 2**w for x in d[1:])
        assert sum(abs(x) << (w * i) for i, x in enumerate(d)) <= 2**(w * m) + 2**w
        terms.append([x << (w * i) for i, x in enumerate(d)])
    pairs = bad = other = last = lastbad = 0
    for part in itertools.product((0, 1, 2), repeat=m):
        A, B = [[i for i in range(m) if part[i] == s] for s in (1, 2)]
        if not A or not B or A[0] > B[0]:
            continue
        S = sorted(A + B)
        hit = [t for t in terms if abs(sum(t[i] for i in A)) == abs(sum(t[i] for i in B))]
        assert all(t[0] == 2**w for t in hit)
        e = bool(hit)
        pairs += 1; bad += e; other += e and S != list(range(len(S)))
        if len(S) == m and part[0] == part[-1]:
            last += 1; lastbad += e
    print("%5d %6d %7d %12d %30d %44d, %d" % (w, m, pairs, bad, other, last, lastbad))
    assert other == 0 == lastbad
d = digits(64, 5, 4)
print("k = 64 at width 5: digits", d, "; a simple chain ends with", sum(x << (5 * i) for i, x in enumerate(d) if i), "+", d[0])

print("\nUpper and lower halves: K = A + B for odd K below an odd n, A an odd multiple of 2^s, |B| < 2^s, 2^(s+1) < n")
tried = {0: 0, 1: 0}; fail = {0: 0, 1: 0}
for n in range(5, 2**10, 2):
    for s in range(1, n.bit_length() - 1):
        e = False
        for K in range(1, n, 2):
            B = K % 2**(s + 1) - 2**s
            A = K - B
            assert A >> s & 1 and A % 2**s == 0
            e |= (A - B) % n == 0 or (A + B) % n == 0
        bit = n >> s & 1
        tried[bit] += 1; fail[bit] += e
for bit in (0, 1):
    print("bit s of n is %d: %d pairs (n, s), %d with an exceptional last addition" % (bit, tried[bit], fail[bit]))
assert fail[0] == 0
