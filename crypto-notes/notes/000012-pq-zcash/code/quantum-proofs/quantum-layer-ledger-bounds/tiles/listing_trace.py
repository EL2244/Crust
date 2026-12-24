# The listing rule in Python; prints the same lines as "listing trace SEED".
import sys
from math import comb

SEED = int(sys.argv[1])
sh = [(4, 5), (2, 2), (1, 2), (3, 3), (4, 1), (2, 4)]
S = [1, 2, 3, 6, 126][SEED % 5]
X = SEED % 4
Eb = 8
D = 3
T = lambda w, k: comb(w + k, k)
N = []


def B(a, w, k):
    if w == 0 or k == 0:
        return
    m = a + T(w - 1, k)
    N.append((a, m))
    B(a, w - 1, k)
    B(m, w, k - 1)


st = 0
for j in range(12):
    w, k = sh[(SEED + j * j) % 6]
    B(st, w, k)
    N.append((st, st + T(w, k)))
    st += T(w, k)
cl = {b: a for a, b in N}
assert len(cl) == len(N) == st  # cl[y+1]=a_cl(y)
N.sort(key=lambda n: n[1])
ne = min(st, 200)


def ready(a, b, t, U):
    if b > U:
        return False
    if b - a <= S:
        return True
    h = (7919 * a + 104729 * b + 31337 * SEED) % 97
    return h < 80 and 8 * b + 1 + h * (SEED % 3) <= t


win = lambda L: [L[i : i + 7] for i in range(len(L) - 6)] if len(L) >= 7 else ([L] if L else [])
p = lambda L: ','.join('%d-%d@%d' % x for x in L)
C = []
dirset = set()
Up = 0  # tile = (a_v,b_v,s)
for t in range(8 * ne):
    U = max(0, t - D) // Eb
    old = set(C)
    while True:
        F = C[-1][1] if C else 0
        bd = {0} | {x[1] for x in C}
        can = all(s == cl[b] for _, b, s in C)
        c = [
            (a, b)
            for a, b in N
            if ready(a, b, t, U)
            and not any(s <= a and b <= e for _, e, s in C)
            and a in bd
            and (b in bd or (b > F and (b - a > 1 or can)))
        ]
        if c:
            a, b = min(c, key=lambda n: n[1])
            C = sorted([x for x in C if not (a <= x[2] and x[1] <= b)] + [(a, b, a)], key=lambda x: x[2])
        elif U - F > X:
            a, b = max([n for n in N + [(F, F + 1)] if n[0] <= F < n[1] <= U], key=lambda n: (n[1], n[0]))
            C.append((a, b, F))
        else:
            break
    assert all(C[i][2] == (C[i - 1][1] if i else 0) for i in range(len(C)))
    new = [x for x in C if x not in old]
    cov = [w for w in win(C) if any(x not in old for x in w)]
    d = list(new)
    if U > Up:
        u = [(y, y + 1, y) for y in range(U)]
        cov.append(win(u)[-1])
        d.append(u[-1])
    dd = []
    for x in d:
        if x not in dirset:
            dirset.add(x)
            dd.append(x)
    Up = U
    if cov:
        print(f"{t} F={F} covers={';'.join(p(w) for w in cov)} dir={p(dd)}")
