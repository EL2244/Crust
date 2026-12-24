"""Terms of proofs/outside-tables-second-committees.md: Frazil for outside signers beside committees that the adversary holds.

Run: python3 code/calc/variants/outside_tables_second_committees.py
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import itertools
import os
import sys
import types
from math import comb, e, log2, pi

FQ = types.ModuleType("fq")
FQ.__file__ = os.path.join(os.path.dirname(os.path.abspath(__file__)), "falls_quantum_terms.py")
exec(open(FQ.__file__).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck, kem = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck, FQ.kem
DEL, LQ, W, NU, NONE, P = FQ.DEL, FQ.LQ, FQ.W, FQ.NU, FQ.NONE, FQ.PF
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


lock = add(67 - log2(P**4 - 2**67), 68 - log2(2**256 - 2**67))
one = lambda h, Q: add(log2(h + 4) + Q - 256, log2(h) + Q - 445, lock)

print("1. Classical terms, at 2^12 keys and 2^10 processes on a seed")
nek, r = 2**12, 2**10
c, dec = (nek - 1) * r, 88 * nek * r
check("cells 2^%.2f, under 2^34" % log2(nek * c), nek * c < 2**34)
check("eps_sc 2^%.2f, under 2^-205" % add(24 - 250, log2(dec * c) - 256), add(24 - 250, log2(dec * c) - 256) < -205)
check("eps_one at 2^128 calls and h = 8: 2^%.2f, under 2^-124" % one(8, 128), one(8, 128) < -124)


def quantum(M, h, T2, N, D, nct, K, R1, priced=False, Q=128, late=True):
    """Theorem 5 at 2^nct cells, 2^K names of key generations and 2^R1 set-ups. late=False takes the values of keepers before the index,
    as for one list, where K is the cap of one helper."""
    n, ns, tests, items = min(125, 100 + K), 67 + K, 76 + K, 67 + K
    s, th = add(Q, n), theta(Q, D, n)
    u, v, n0, n1 = (D + Q) / 2 - 128, s / 2 - 128, log2(comb(M, h)), log2(sum(comb(M, j) for j in range(h + 1)))
    lk = luck([log2(14) + add(-256, -11 * LQ, -6 * log2(P))], W, NU, Q, D, n, ns)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    keep, FQ.n = FQ.n, n
    xk, ek = kem(nct, Q, D, priced, False)
    FQ.n = keep
    n2 = add(R1 + log2(comb(M, h) + FQ.COVERS.get((M, h), 0)), K + log2(comb(M + N, 2)))
    sig, both = log2(M) + items, add(nct, n2)
    x2 = add(1.5 + u, 1 + K / 2 + u, v + nct / 2, v + n2 / 2, (s + sig - 384) / 2, x0)
    e2 = add(add(log2(3), K) + n - 256, s + both - 256, 2 * both - 256, add(s, sig) + sig - 384, e0, col(Q, D, n))
    el = log2(h + 1) - 256
    xl, e_l = add(1 + (D + Q + el) / 2, (s + el) / 2), add(n, s) + el
    xs = log2(2 * pi) + (log2(3 * h) + add(1 + Q, n) + DEL) / 2 + add(1 + (log2(h) + D + Q) / 2, log2(h) + n)
    sw = s + 65 - 627
    core = log2(1.0018) + T2 * 2.0 ** (65 - 88.4) * log2(e) + add(-216, root(sw / 2, add(luck([n1 - 319], W, NU, Q, D, n, ns), 65 - 370, 66 - 160, sw)))
    each = add(e_l, lock, th - 256, -400)
    rest = add(e2, tests + add(-256, -11 * LQ), n0 + add(12 + items, 14 + K + log2(M)) - 265, tests - 247, -256, col(Q, D, n), th + DEL)
    if late:
        key = root(add(xl, xs), add(each, core))
        y = root(x0, add(e0, ek, root(add(xk, x2), add(rest, K + key))))
    else:
        key = core
        y = root(x0, add(e0, ek, root(add(xk, x2, xl, xs), add(rest, each, K + core))))
    y = add(24 - 250, lk, y)
    first = add(col(Q, D, n), 2 * n + DEL, n + th + DEL)
    return add(first, root(add(1 + (D + Q + ns + DEL) / 2, (s + ns + DEL) / 2), add(add(n, s, ns - 1) + ns + DEL, y))), key


print("\n2. Quantum terms among 25 helpers with 8 corrupt and 25 holders, Q = 2^128")
x = quantum(25, 8, 17, 25, 64, log2(25 * 24 + 50 * 49), 0, 0, late=False)[0]
check("control: one set-up, one run and one key, in the order and with the ciphertexts of one list: %s" % up(x), up(x) == "-47.0")
base = log2(75 * 49)                                # 75 ML-KEM keys, with one cap for all
one_each = log2(25)                                 # a split request gives one name for each helper
for D in (64, 40):
    row = lambda *a: "; ".join(up(quantum(25, 8, 17, 25, D, *a, pr)[0]) for pr in (False, True))
    print("  D = 2^%d, search among challenges %d, each key adds %s" % (D, D + 128 - 225, up(quantum(25, 8, 17, 25, D, base, 0, 0)[1])))
    for nct, K, R1 in ((base, 0, 0), (base, one_each, 0), (20, 10, 0), (24, 16, 4), (34, 22, 22)):
        print("    2^%.1f cells, 2^%.1f names, 2^%d set-ups: %s" % (nct, K, R1, row(nct, K, R1)))
first = lambda fn: next(k for k in range(61) if fn(k) > -33)
at = lambda *a, **k: quantum(25, 8, 17, 25, 64, *a, **k)[0]
print("  at D = 2^64 the bound passes 2^-33")
print("    with 25 names at 2^%d cells, or 2^%d priced" % (first(lambda k: at(k, one_each, 0)), first(lambda k: at(k, one_each, 0, True))))
print("    with 2^20 cells at 2^%d names" % first(lambda k: at(20, k, 0)))
print("    with one set-up and one run at 2^%d names, at a cap of 2^%d key generations for each helper, and at a cap of 2^%d in the order for one list"
      % (first(lambda k: at(base, k, 0)), first(lambda k: at(base, k + one_each, 0)), first(lambda k: at(base, k, 0, late=False))))
capped = lambda k, r, pr: at(log2(2**k * (2**k - 1) * r), one_each, k + log2(r), pr)
print("    under the cap on processes alone at 2^12 ML-KEM keys with %d processes each, or priced at 2^%d keys with one"
      % (next(r for r in range(1, 99) if capped(12, r, False) > -33), first(lambda k: capped(k, 1, True) if k else NONE)))


def opens(M, h, N, T, shown):
    """Whether recorded messages and what reads show give h + 1 points of the key. shown maps a party to a set of items."""
    has = lambda a, item: item in shown.get(a, ())
    pair = lambda a, b, seed, *kept: any(has(x, k) for x in (a, b) for k in kept) or has(a, seed) and has(b, seed) or has(b, (seed, "before the store of", a))

    def seed(U):
        held = [a for a in range(M) if a not in U]
        maker = held[sum(U) % len(held)]
        return any(pair(maker, a, "setup seed", "setup form") for a in held if a != maker)

    def row(a):
        for S in itertools.combinations(range(N), T):
            start = sum(1 << i for i in S) % M
            if (a - start) % M <= h and all(pair(a, M + i, "run seed", "run form", "signer") for i in S):
                return True
        return False

    point = lambda a: has(a, "share") or row(a) or all(seed(U) for U in itertools.combinations(range(M), h) if a not in U)
    return sum(point(a) for a in range(M)) > h


def search(M, h, N, T, late=(1, 1), free=(), early=False):
    """Some choice of h helpers, T - 1 holders, late lines of the set-up and of the run, and free items that opens the key.
    early: the seed of one holder is read before one helper has stored the run, toward which its ciphertext was replaced."""
    ALL = {"setup seed", "setup form", "run seed", "run form", "share", "signer"}
    for C in itertools.combinations(range(M), h):
        for Cp in itertools.combinations(range(M, M + N), T - 1):
            rest = [a for a in range(M + N) if a not in C + Cp]
            for X in itertools.combinations([a for a in rest if a < M], late[0]):
                for Y in itertools.combinations(rest, late[1]):
                    shown = {a: ALL for a in C + Cp}
                    for a in rest:
                        shown[a] = {"setup seed"} & (ALL if a in X else set()) | {"run seed"} & (ALL if a in Y else set())
                    for a in rest:
                        for role, item in free:
                            if (a < M) == (role == "helper") and opens(M, h, N, T, {**shown, a: shown[a] | {item}}):
                                return True
                    for a, j in itertools.product(rest, rest) if early else ():
                        if a < M <= j and opens(M, h, N, T, {**shown, j: {("run seed", "before the store of", a)}}):
                            return True
                    if opens(M, h, N, T, shown):
                        return True
    return False


print("\n3. The count for parties that leave, on what recorded messages and reads give")
for M, h, N, T in ((3, 1, 3, 2), (3, 1, 5, 3), (4, 1, 3, 3), (5, 2, 4, 3), (7, 2, 3, 2)):
    kept = search(M, h, N, T)
    outside = (("holder", "signer"), ("helper", "share"), ("helper", "run form"), ("helper", "setup form"))
    lost = [search(M, h, N, T, x) for x in ((0, 2), (2, 0))] + [search(M, h, N, T, (0, 0), early=True)] + [search(M, h, N, T, (0, 0), [x]) for x in outside]
    check("%d; %d, %d of %d: one late line of each kind opens nothing; two of one kind, one early seed, or a signer, share, run or set-up outside the stake open the key" % (M, h, T, N),
          not kept and not search(M, h, N, T, (0, 0)) and all(lost))
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
