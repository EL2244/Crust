"""Three rules of the move of Frazil's key (proofs/key-moves-by-rows.md), each kept and dropped.

Run:  python3 rows_move_rules.py   (seconds)

Part 1: a bare load that reads the sharing on one list of points and its mask on another, on the lowest digit (GF(256)).
Part 2: the step of erasure, in each order of its writes, cut after each write, with the restart that follows.
Part 3: hosts that approve for two chains, and compare the name of a key alone, the description too, or genesis and description.
"""
import random
from itertools import combinations, permutations

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def mul(a, b):
    out = 0
    while b:
        out ^= a if b & 1 else 0
        a, b = (a << 1) ^ (0x11B if a & 0x80 else 0), b >> 1
    return out


def power(a, n):
    out = 1
    for _ in range(n):
        out = mul(out, a)
    return out


INV = [0] + [power(a, 254) for a in range(1, 256)]
ROOTS = [z for z in range(2, 256) if power(z, 4) ^ z ^ 1 == 0]


def small(x, z):
    """The element of GF(16) with the digits of x, in GF(256) by the root z."""
    out = 0
    for i in range(4):
        out ^= power(z, i) if x >> i & 1 else 0
    return out


def phi(points, U, j):
    out = 1
    for u in U:
        out = mul(out, mul(points[j] ^ points[u], INV[points[u]]))
    return out


def load(N, f, C, pair, key_at, mask_at, rng):
    """Whether the cheaters C read the element k from the messages of two honest lines."""
    k, sets = rng.randrange(256), list(combinations(range(N), f))
    coef = [k] + [rng.randrange(256) for _ in range(f)]
    S = [0] * N
    for j in range(N):
        for c in reversed(coef):
            S[j] = mul(S[j], key_at[j]) ^ c
    piece = {U: rng.randrange(256) for U in sets}
    rest = []
    for j in pair:
        O = S[j]
        for U in sets:
            O ^= mul(piece[U], phi(mask_at, U, j))
        for U in sets:  # the cheaters take off known pieces and their own points
            O ^= mul(piece[U], phi(mask_at, U, j)) if U != C else 0
        for c in C:
            w = mul(key_at[j], INV[key_at[c]])
            for u in C:
                w = mul(w, mul(key_at[j] ^ key_at[u], INV[key_at[c] ^ key_at[u]])) if u != c else w
            O ^= mul(S[c], w)
        rest.append(O)
    (a, b), (c, d) = [(phi(key_at, C, j), phi(mask_at, C, j)) for j in pair]
    det = mul(a, d) ^ mul(c, b)
    return det != 0 and mul(mul(rest[0], d) ^ mul(rest[1], b), INV[det]) == k


def part1():
    rng = random.Random(1)
    for N, f in ((4, 1), (7, 2), (10, 3)):
        wide, sets = [j + 1 for j in range(N)], list(combinations(range(N), f))
        count = {}
        for name, lists in (("one", [wide]), ("two", [[small(j + 1, z) for j in range(N)] for z in ROOTS])):
            count[name] = [sum(any(load(N, f, C, p, wide, m, rng) for p in combinations([j for j in range(N) if j not in C], 2)) for m in lists for C in sets), len(lists) * len(sets)]
        check(f"N = {N}: on two lists {count['two'][0]} of {count['two'][1]} sets of cheaters and embeddings read the element, on one list {count['one'][0]} of {count['one'][1]}",
              count["two"][0] == count["two"][1] and count["one"][0] == 0)


SECRET, LAST = ("keys", "rows", "seeds", "working keys"), ("claims", "description")


def erase(order, cut):
    """What stays after a cut and the starts that follow. A start tests the tags of claims and description, and stops for good at a failed one."""
    disk = set(order) - set(order[:cut])
    while True:
        left = disk & set(SECRET)
        if not left:
            return left
        if "tag key" not in disk or not set(LAST) <= disk:
            return left
        disk -= set(order)


def part2():
    printed = [p + LAST for p in permutations(SECRET + ("tag key",))]
    ruled = [p + LAST + ("tag key",) for p in permutations(SECRET)]
    for name, orders in (("claims and description last", printed), ("and the key for tags after them", ruled)):
        plays = [erase(o, c) for o in orders for c in range(1, len(o) + 1)]
        stay = sum(bool(x & {"rows", "seeds", "working keys"}) for x in plays)
        check(f"{name}: rows, seeds or working keys stay in {stay} of {len(plays)} cuts", (stay > 0) == (orders is printed))


def part3():
    places = {("genA", "dscA"): {"kidA"}, ("genB", "dscB"): {"kidB"}}
    tests = {"name": lambda p, w: True, "description": lambda p, w: p[1] == w[1], "genesis and description": lambda p, w: p == w[:2]}
    words = {"a second setting gives out the name": ("genB", "dscB", "kidA"), "a second chain names the list too": ("genB", "dscA", "kidA")}
    want = {("a second setting gives out the name", "name"), ("a second chain names the list too", "name"), ("a second chain names the list too", "description")}
    for N, f in ((4, 1), (7, 2), (25, 8)):
        T = 2 * f + 1
        for move, word in words.items():
            got = {}
            for rule, passes in tests.items():
                takes = word[2] in places["genA", "dscA"] and passes(("genA", "dscA"), word)
                got[rule] = sum(hosts * takes + f >= T for hosts in range(N - f + 1))  # honest hosts that approve for the second chain
            check(f"N = {N}, {move}: its words sign under the protected key for " + ", ".join(f"{got[r]} ({r})" for r in tests) + f" of {N - f + 1} counts of hosts",
                  all(got[r] == (N - T + 1 if (move, r) in want else 0) for r in tests))


part1(), part2(), part3()
print("FAIL" if bad else "all checks pass")
