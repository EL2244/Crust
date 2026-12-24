"""Networks and gate counts of the circuit that recursion-filing.py describes."""
from functools import lru_cache

G, KEEP = 2**14, 3


def exchange(a, b, key):
    """Orders two records of bits by their first bits, lowest first. Gives both, the control bit and the gates."""
    t = [x ^ y for x, y in zip(a, b)]
    c = a[0] & 1 - b[0]
    for i in range(1, key):
        c = a[i] & 1 - b[i] | c & 1 - t[i]
    d = [x & c for x in t]
    return [x ^ y for x, y in zip(a, d)], [x ^ y for x, y in zip(b, d)], c, len(t) + 1 + 3 * (key - 1) + 3 * len(d)


def merge(a, b, net):
    """Batcher's odd-even merge of two sorted lists of wires. Adds comparators to net, and gives the wires in order."""
    if not a or not b:
        return a + b
    if len(a) == len(b) == 1:
        net.append((a[0], b[0]))
        return a + b
    v, w = merge(a[::2], b[::2], net), merge(a[1::2], b[1::2], net)
    pairs = list(zip(w, v[1:]))
    net += pairs
    return v[:1] + [x for p in pairs for x in p] + w[len(pairs):] + v[len(pairs) + 1:]


def sort(a, net):
    return a if len(a) < 2 else merge(sort(a[:len(a) // 2], net), sort(a[len(a) // 2:], net), net)


merges = lru_cache(None)(lambda m, n: m * n if m * n < 2 else merges(-(-m // 2), -(-n // 2)) + merges(m // 2, n // 2) + (m + n - 1) // 2)
sorts = lambda b: (b * b - b + 4) / 4                  # comparators for each of 2^b records, at most
price = lambda key, carried=0: 7 * key - 2 + 4 * carried
printing = lambda n, k: min(-(-(n - k) // t) * (2**t - t - 1 + k) for t in range(1, 12))   # low bits plus a matrix on the rest


def keeping(j, w, keep=KEEP):
    """Step 3, for each call: a count and the selections, and the share of a sort and a merge of 2^j kept records."""
    return 4 * keep + 2 * keep * (w + 1) + keep / G * ((sorts(j) + j) * price(1, w) + w)


def packing(j, w):
    """Step 3 with nothing drawn: j/2 exchanges a call pack the marked ones behind those found so far, by the compaction
    of Sasy, Johnson and Goldberg (eprint 2022/1333). The gates for its control bits are rough."""
    return 2 * j * (w + 1) + 2 * w + 5 * j * j


def reading(key, phases, gather):
    """Steps 1 to 3 for one sorted list, at the best lengths of runs. A phase is log2 B and the bits that it takes out."""
    marking = lambda j, b: merges(2**j, 2**b) / 2**b * (price(key + 1, 1) + 4) + (1 + 2.0**(j - b)) * (2 * key + 5) + 4 * sorts(b)
    return min(sorts(top) * price(key) + sum(min(marking(j, b) for b in range(1, top + 1)) + gather(j, w) for j, w in phases) for top in range(8, 30))


def outer(mu, cut, fold, rate, digest=256, k=176, keep=KEEP):
    """A first tree under the outer hash. The key holds height, place and digest, and a call holds a whole row."""
    depth = mu - fold + rate
    phases = [(j, 2 * digest) for j in range(depth)] + [(depth, 64 * ((2**mu - cut) >> (mu - fold)))]
    return 2 * (1024 + 64) + printing(5 + depth + digest, k) + reading(k + 2, phases, lambda j, w: keeping(j, w, keep))
