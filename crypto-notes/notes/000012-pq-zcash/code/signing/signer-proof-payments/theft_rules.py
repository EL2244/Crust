# The link as rules on free terms; malicious hosts hold every opening. Prints (worlds, accepted, thefts) for the intact
# rules and for mutants.
import itertools as it

# intact keys; 'x' corrupt; '0' a place word that no key of the game derives
H = {'a', 'b'}
ACC = {'V1': (1, ('a',)), 'V2': (2, ('a', 'b', 'x')), 'V3': (1, ('a', '0')), 'V0': (0, ('b',)), 'T': (1, ('x',))}


def item(b, lo):
    return (b[lo], b, lo, b[lo - 1])  # txid = the body itself (injective)


def reqs(b, ranges):
    c = len(b)
    out = []
    for k in H:
        for K, (t, L) in ACC.items():
            if k not in L:
                continue
            for lo in range(c):
                for hi in range(lo + 1, c + 1):
                    if not ranges and (lo, hi) != (0, c):
                        continue
                    if all(b[j][:3] == (K, lo, hi) for j in range(lo, hi)):
                        out.append((k, K, b, lo, hi))
    return out


def accepted(b, rows, m, labels):
    c = len(b)
    f = item(b, 0)
    row = lambda y, x: y == 'x' or (y, x) in rows or (m == 'underived' and y == '0')
    for uy in ('a', 'b', 'x', '0'):  # key under u; Ver or pi needs its row on f
        if not row(uy, f):
            continue

        def fin(K):
            t, L = ACC[K]
            tp = t if m == 't0' else max(t, 1)
            for x in (labels if m == 'label' else [f]):
                S = {(tp, frozenset())}
                fr = list(S)
                while fr:
                    n, M = fr.pop()
                    for i, y in enumerate(L):
                        if n > 0 and row(y, x) and (i not in M or m == 'maskpay'):
                            s = (n - 1, M | {i})
                            if s not in S:
                                S.add(s)
                                fr.append(s)
                # done (linked fin on the victim's y, no row) may output ok with free n; next step closes on any u
                if m == 'okdone':
                    if any(n == 1 and len(M) < len(L) for n, M in S):
                        return True
                for n, M in S:
                    if n == 0:
                        return True
                    if n == 1 and any(y == uy and (i not in M or m == 'masklink') for i, y in enumerate(L)):
                        return True
            return False

        ok = True
        for A in b:
            if m == 'free':
                continue
            if m != 'range' and A[1:3] != (0, c):
                ok = False
                break
            if not (any(fin(K) for K in ACC) if m == 'finK' else fin(A[0])):
                ok = False
                break
        if ok:
            return True
    return False


def run(m, ranges, underived_corrupt):
    n = th = acc = 0
    for c in (1, 2):
        cells = [(K, lo, hi, r) for K in ACC for lo in range(c) for hi in range(lo + 1, c + 1) for r in (0, 1)]
        bodies = list(it.product(cells, repeat=c))
        for b in bodies:
            others = [((K, 0, 1, 2),) for K in ACC]
            R = reqs(b, ranges)
            O = [q for o in others for q in reqs(o, ranges)]
            labels = [item(b, 0)] + [item(o, 0) for o in others]
            for k in range(len(R) + 1):
                for ap in it.combinations(R, k):
                    ap = list(ap) + O
                    n += 1
                    rows = {(q[0], item(q[2], q[3])) for q in ap}
                    if not accepted(b, rows, m, labels):
                        continue
                    acc += 1
                    for j, A in enumerate(b):
                        t, L = ACC[A[0]]
                        met = sum(
                            1
                            for y in L
                            if y == 'x'
                            or (underived_corrupt and y == '0')
                            or any(q[0] == y and q[1] == A[0] and q[2] == b and q[3] <= j < q[4] for q in ap)
                        )
                        if met < max(t, 1):
                            th += 1
                            break
    return n, acc, th


for m in ('intact', 'range', 'maskpay', 'masklink', 'label', 'finK', 't0', 'free', 'underived', 'okdone'):
    print(m, 'whole-range devices', run(m, False, False), '| range devices', run(m, True, False))
print('underived, counted corrupt', run('underived', True, True))
# An honest device that signs only whole payments signs no payment whose groups belong to two accounts.
b = (('V1', 0, 2, 0), ('T', 0, 2, 0))
print(
    'co-pay requests an honest device can sign:',
    len(reqs(b, False)),
    len(reqs((('V1', 0, 1, 0), ('T', 1, 2, 0)), False)),
)
