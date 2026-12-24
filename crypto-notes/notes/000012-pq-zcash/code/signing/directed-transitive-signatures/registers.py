def edge(Q, u, v, d):
    cut = [(v in be, u in al, u, v) for al, be in Q.cuts]
    x = u if u in Q.H else None
    return cut, x, [(v, (u, v, d), x)] if v in Q.H else []

def join(L, R):
    cut = []
    for i, (l, r) in enumerate(zip(L[0], R[0])):
        if l[0]: return cut + L[0][i:], L[1], L[2]
        if r[1]: return cut + R[0][i:], R[1], R[2]
        cut.append((r[0], l[1], l[2], r[3]))
    old = [y for y, e, x in L[2]]
    new = [(y, e, L[1] if x is None else x)
           for y, e, x in R[2] if y not in old]
    return cut, L[1] if R[1] is None else R[1], (L[2] + new)[:c]

def one(Q, s, t, X):  # conditions on a single state
    cut, last, lis = X
    if len(cut) != len(Q.cuts): return False
    for (al, be), (cl, has, s1, t1) in zip(Q.cuts, cut):
        if not (s1 in al if has else s1 == s): return False
        if not (t1 in be if cl else t1 == t): return False
        s, t = s1, t1
    seen = []
    ok = lambda x: s not in Q.H if x is None else x in Q.H
    for y, (u, v, d), x in lis:
        if y in seen or y not in Q.H or v != y: return False
        if not valid(u, v, d) or (u in Q.H and x != u): return False
        if not ok(x) or x not in seen + [s, None]: return False
        seen.append(y)
    if not ok(last): return False
    return len(lis) == c or ((t in seen or t not in Q.H)
                             and last in seen + [s, None])

def two(Q, Q1, X, Y):  # condition linking consecutive states
    j = len(Q.cuts); al, be = Q1.cuts[j]; cl, has, s1, t1 = Y[0][j]
    if X[0] != Y[0][:j]: return False
    hit = [(y, x) for y, e, x in X[2] if y in be]
    if not hit and len(X[2]) == c: return True
    if cl != bool(hit) or (hit and t1 != hit[0][0]): return False
    x = hit[0][1] if hit else X[1]
    if x is not None and x not in al: return True
    if has != (x is not None) or (has and s1 != x): return False
    return all(y == t1 or y not in Q.H for y, e, p in Y[2])
