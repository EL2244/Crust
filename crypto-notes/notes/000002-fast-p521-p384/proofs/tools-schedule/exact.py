"""The exact test for one relation (untrusted copy of NistP/Scalar/ExactCheck.lean).

A relation is an affine form f in the bits of x. Where the coefficients are u times signed powers of two, but for a few bits,
"n divides f(x) for some x with given top bits" has a closed form, so the x of a range are listed without search."""


def carries(a, b):
    """the bit positions into which adding a and b carries"""
    return (a + b) ^ a ^ b


def purse(masks):
    """the sum of the masks, and all bit positions into which adding them up carries"""
    t = c = 0
    for m in masks: c |= carries(t, m); t += m
    return t, c


def payable(t, c, v):
    """v is a sum of parts of the masks"""
    return 0 <= v <= t and carries(v, t - v) & ~c == 0


def value(f, x):
    return f[0] + sum(c * (x >> s & m) for c, s, m in f[1])


def split(f, u):
    """(special bits of x, layers (negative, t, s, m)): f(x) = f(x & special) + u * sum of +-2^t ((x >> s) & m)"""
    seen = special = 0
    for c, s, m in f[1]:
        a = abs(c) // u
        special |= seen & m << s
        if abs(c) % u or a & a - 1 or not a: special |= m << s
        seen |= m << s
    layers = []
    for c, s, m in f[1]:
        m &= ~(special >> s)
        if m: layers.append((c < 0, (abs(c) // u).bit_length() - 1, s, m))
    return special, layers


def subsets(m):
    if not m: return [0]
    b = m & -m
    return [x for y in subsets(m - b) for x in (y, y + b)]


class Relation:
    BITS, MULTIPLES, LIVE = 6, 4096, 64
    tests = 0

    def __init__(self, f, n, u):
        """self.live: pairs (values of the special bits, value that the layers have to take), None if outside the limits"""
        self.special, self.layers = split(f, u)
        self.live = None
        if bin(self.special).count("1") > self.BITS: return
        t, c = purse([m << e for _, e, _, m in self.layers])
        neg = sum(m << e for s, e, _, m in self.layers if s)
        if (u * t // n + 1) << bin(self.special).count("1") > self.MULTIPLES: return
        self.live = []
        for sigma in subsets(self.special):
            d = (u * neg - value(f, sigma)) % n
            for j in range((u * t + n - d) // n):
                v = d + j * n
                if v % u == 0 and payable(t, c, v // u): self.live.append((sigma, v // u - neg))

    def meets(self, cand, q, j):
        """some x with x >> j = q has the special bits and the value of cand"""
        Relation.tests += 1
        sigma, v = cand
        y = q << j
        if (y ^ sigma) >> j << j & self.special: return False
        low = []
        for s, e, sh, m in self.layers:
            p = (y >> sh & m) << e
            lo = (m & (1 << max(j - sh, 0)) - 1) << e
            v += p + lo if s else -p
            low.append(lo)
        return payable(*purse(low), v)

    def least(self, cand, q, j):
        while j: j -= 1; q = 2 * q if self.meets(cand, 2 * q, j) else 2 * q + 1
        return q

    def next(self, cand, a, fix):
        """the least solution from a on among the numbers with the bits of a from fix on"""
        if self.meets(cand, a, 0): return a
        for j in range(fix):
            q = a >> j
            if q & 1 == 0 and self.meets(cand, q + 1, j): return self.least(cand, q + 1, j)

    def zeros(self, lo, hi, fix, cap):
        """('exact', all x of the range), ('many', more than cap of them) or ('outside', []).
        Unlike Lean's test it takes the pairs one by one, and names solutions even if more than LIVE pairs remain."""
        if self.live is None: return "outside", []
        found = []
        for cand in self.live[:self.LIVE]:
            a = lo
            while a <= hi:
                x = self.next(cand, a, fix)
                if x is None or x > hi: break
                found.append(x)
                if len(found) > cap: return "many", found
                a = x + 1
        return ("exact", found) if len(self.live) <= self.LIVE else ("outside", [])
