# Majority and helped Moulin beside unfit committees: an exact check with controls that fail, and the terms.
# Command: python3 calc/security/second-committees-sealed-moulin.py   (from code/)
# 1. The gate of a move, with no sealed layer. All new parties are corrupt, and too few holders approve each target. Messages are linear in
#    the shares and in uniform streams, so the key is either fixed by the view or hidden. We run all dealer sets toward
#    all targets at once and test whether the view fixes the key. With no echo, no tag of the run is tested.
# 2. The terms at the largest shapes, and the ML-KEM term with no cap but the messages.
from itertools import combinations, product
from math import comb, log2

P = 10007


def reduce(rows):
    """Rows are dicts. Returns an echelon basis as {pivot: row}, where larger variables are eliminated first."""
    basis = {}
    for row in rows:
        row = {k: v % P for k, v in row.items() if v % P}
        while row:
            top = max(row)
            if top not in basis:
                inv = pow(row[top], -1, P)
                basis[top] = {k: v * inv % P for k, v in row.items()}
                break
            c = row[top]
            for k, v in basis[top].items():
                row[k] = (row.get(k, 0) - c * v) % P
            row = {k: v for k, v in row.items() if v}
    return basis


def add(*terms):
    out = {}
    for c, row in terms:
        for k, v in row.items():
            out[k] = (out.get(k, 0) + c * v) % P
    return out


def weight(points, i, at=0):
    w = 1
    for j in points:
        if j != i:
            w = w * (at - j) * pow(i - j, -1, P) % P
    return w


def share(i, f):
    return {(0, k): pow(i, k, P) for k in range(f + 1)}  # variable (0, 0) is the key


def shown(S, C, A, f, rows_round, echo, pad):
    """The linear forms in the shares that one run shows. A holds the honest dealers that join the run."""
    view, var = [], lambda *name: {(1,) + name: 1}
    edge = lambda label, i, j: var(label, min(i, j), max(i, j)) if label > 3 else var(label, i, j)
    for i, j in product(S, S):
        if i != j and (i in C or j in C):
            view += [edge(label, i, j) for label in (1, 2, 4, 5)]
    blind = {i: {} for i in S}
    for d, i in enumerate(S if rows_round else []):  # the blind, dealt to S at degree f as in the algorithm Deal
        seeded = [S[(d + k) % len(S)] for k in range(1, f + 2)]
        at = lambda x: add(*[(weight(seeded, j, x), edge(1, i, j) if j != i else var(3, i)) for j in seeded])
        for j in S:
            if j in seeded and j != i:
                blind[j] = add((1, blind[j]), (1, edge(1, i, j)))
            elif j == i:
                blind[j] = add((1, blind[j]), (1, at(i)))
            elif i in A:
                view.append(add((1, at(j)), (1, edge(2, i, j))))
                blind[j] = add((1, blind[j]), (1, at(j)))
            else:  # a dealer that is silent or corrupt: the receiver takes a known string less the stream
                blind[j] = add((1, blind[j]), (-1, edge(2, i, j)))
    if echo and any(j not in A and j not in C for j in S):
        return []  # nobody passes the echo, so no message reads a share
    for i in (i for i in S if i in A):  # the parts of the masks are known, since all new parties are corrupt
        for label, x in ((4, share(i, f)), (5, blind[i])):
            pads = [(1 if i < j else -1, edge(label, i, j)) for j in S if j != i and pad]
            view.append(add((weight(S, i), x), *pads))
        if rows_round:
            view.append(add((1, blind[i]), (7, share(i, f))))
    return [row for top, row in reduce(view).items() if top[0] == 0]


def key_falls(T, N, f, rows_round, echo=True, pad=True, least=None):
    """Counts the corrupt sets, out of all with at most f parties, for which the view fixes the key."""
    parties, falls, total = range(1, N + 1), 0, 0
    for c in range(f + 1):
        for C in combinations(parties, c):
            rows = [share(i, f) for i in C]
            honest = [i for i in parties if i not in C]
            for A in combinations(honest, T - 1 - c):  # one target for each largest set that does not agree
                for m in range(least or T, N + 1):
                    for S in combinations(parties, m):
                        rows += shown(list(S), C, A, f, rows_round, echo, pad)
            basis = reduce(rows)
            falls += (0, 0) in basis and basis[(0, 0)] == {(0, 0): 1}
            total += 1
    return falls, total


def agreed_run_shows_key(T, N, f, rows_round):
    S = list(range(1, T + 1))
    basis = reduce([share(i, f) for i in S[:f]] + shown(S, S[:f], S[f:], f, rows_round, True, True))
    return (0, 0) in basis


print("1. corrupt sets for which unagreed moves give the key")
for name, T, N, f, rows in [("majority", 3, 4, 1, True), ("majority", 3, 5, 1, True), ("majority", 5, 6, 2, True),
                            ("helped", 2, 3, 1, False), ("helped", 3, 5, 2, False), ("helped", 4, 5, 1, False)]:
    cells = [key_falls(T, N, f, rows), key_falls(T, N, f, rows, echo=False), key_falls(T, N, f, rows, pad=False),
             key_falls(T, N, f, rows, echo=False, pad=False), key_falls(T, N, f, rows, least=min(f + 1, T - 1))]
    text = ["%d of %d" % x for x in cells]
    print("  %s %d of %d, f = %d: as printed %s; no echo %s; no pad %s; neither %s; fewer than T dealers %s; an agreed"
          " run gives it: %s" % (name, T, N, f, *text, agreed_run_shows_key(T, N, f, rows)))
    assert cells[0][0] == cells[1][0] == cells[2][0] == 0 and cells[3][0] > 0 and cells[4][0] > 0

print("2. log2 of terms at the largest shape (128 parties, f = 63)")
sets = lambda m, f: log2(sum(comb(m, j) for j in range(f + 1)))
assert abs(sets(128, 128) - 128) < 1e-9 and sets(128, 63) < 127
print("  sets %.1f; check %.1f; move %.1f; tag test in a move %.1f" % (
    sets(128, 63), sets(128, 63) - 329, 2 * sets(128, 63) - 690, sets(128, 63) - 338))


def kem(cells, Q=2.0**128, D=2.0**32, cD=11.26):
    """log2 of Kem' with Grover's search for the advantage, of the joined quantum terms, and of the classical search term."""
    k = cells * (4 * D * Q + 4 * Q) / 2.0**256
    return log2(k), log2((cD * k**.5 + 6 * (D * Q / 2.0**256)**.5)**2 + k + 9 * D * Q / 2.0**256), log2(cells * 4 * Q / 2.0**256)


assert abs(kem(600)[1] + 77.7) < 0.1 and abs(kem(1200)[1] + 77.7) > 0.5  # the printed figure for one committee of 25, and a control
k = kem(2.0**(20 + 73))
print("  one committee of 25: joined ML-KEM terms %.1f" % kem(600)[1])
print("  no cap but the messages, 2^20 keys and 2^73 messages: slots %d, Kem' %.1f (void above %.1f: %s), classical search %.1f" % (
    20 + 73, k[0], log2(1 / 18), k[0] > log2(1 / 18), k[2]))
