# Shape of the nullifier file on ALL subsets of a 12-word universe (0 and all ones may be filed): reads exist exactly
# for absent words other than 0, top
U = 12
top = U - 1
n = bad = 0
for m in range(1 << U):
    F = [x for x in range(U) if m >> x & 1]
    s = len(F)
    z = lambda i: 0 if i == 0 else (F[i - 1] if i <= s else top)
    for g in range(U):
        has = any(z(3 * a + u) < g < z(3 * a + u + 1) for a in range(s // 3 + 1) for u in range(3))
        n += 1
        bad += has != (g not in F and g not in (0, top))
print('cases', n, 'mismatch', bad)
