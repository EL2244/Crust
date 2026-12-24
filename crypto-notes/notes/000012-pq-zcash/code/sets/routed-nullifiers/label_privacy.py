"""Honest-wallet invariant: never publish a label already queried. Exhaustive over query times, anchors, reorgs that
lower the tip by up to R blocks below the highest tip seen. fin = admission margin, g = oldest anchor the wallet uses (tip-h)."""

from schedule import Schedule


def run(E, G, fin, g, R, rule, B=1, H=26):
    S = Schedule(1, 2)
    seen = {(0, 0, frozenset())}
    st = list(seen)
    wait = 0
    while st:
        t, top, Q = st.pop()
        nx = []
        pub = lambda e: {n.b for n in S.A(e)} | ({(e // S.P + 2) * S.P} if e % S.P >= S.P - B else set())
        bad = [h for h in range(max(0, t - g), t + 1) if Q & pub(h // E)]
        if bad and not rule:
            return "LEAK"
        if t in bad:
            wait = max(wait, max(Q) * E - t)
        if t < H:
            nx.append((t + 1, max(top, t + 1), Q))
        nx += [(u, top, Q) for u in range(max(0, top - R), t)]
        if len(Q) < 2:
            nx += [(t, top, Q | {v}) for v in range(1, H) if t >= v * E + G + fin]
        for s in nx:
            if s not in seen:
                seen.add(s)
                st.append(s)
    return wait


n = 0
for E in (1, 2, 3):
    for G in (1, 2, 3):
        for fin in (0, 1, 2):
            for g in range(G):
                for R in range(8):
                    assert (run(E, G, fin, g, R, False) == "LEAK") == (R + g > G + fin)
                    assert run(E, G, fin, g, R, True) == max(0, R - G - fin)
                    n += 1
print(
    n,
    "configs: without the local rule a leak exists iff R+g > G+fin; with it none, and the wait is max(0,R-G-fin) blocks",
)
