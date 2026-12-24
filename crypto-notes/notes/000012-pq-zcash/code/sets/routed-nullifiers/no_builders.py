"""No builders: when the frontier F trails the closed epochs c by more than X, validators admit (v,[F,b_v)) for the closed node v
containing F with the largest end. Tiles per era, horizon of the last K tiles, and epochs sorted per epoch (unit tiles and longer fragments)."""

from schedule import Schedule

S = Schedule(4, 5)
K = 7
for X in (0, 1, 2, 4, 8, 16):
    F = 0
    T = []
    H = []
    for c in range(1, 4 * S.P + X + 1):
        while c - F > X:
            b = max(n.b for n in S.A(F) if n.b <= c)
            T.append((F, b))
            F = b
        if c > S.P + X:
            H.append(F - T[-K][0])
    print(
        "X=%d tiles/era %.0f mean span %.2f horizon epochs min %d mean %.1f lookups/year %.0f sorts %.2f"
        % (
            X,
            len(T) * S.P / F,
            F / len(T),
            min(H),
            sum(H) / len(H),
            102.7 * len(T) / F,
            1 + sum(b - a for a, b in T if b - a > 1) / F,
        )
    )
