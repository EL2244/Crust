# Shown vs read epochs of one note: reads at hand-out use the newest tile, and signing may abort after them.
# Modes: a wallet that keeps its last expiry, or one that keeps nothing. RS read then shown; SS a retry shares a tag; MR
# a mined version shows a read epoch.
def run(E, L, g, A, sk, mode, abort, NE=6):
    U = lambda t: (t - L) // E
    an = lambda v: (v - A) // g * g
    bad = set()
    s0 = (2 * E, 0, 0, 0)
    seen = {s0}
    q = [s0]
    while q:
        T, rd, sh, xs = q.pop()
        nx = []
        x = xs.bit_length() - 1
        if T < NE * E:
            nx.append((T + 1, rd, sh, xs))
        for e in range(NE + 2):
            if xs >> e & 1 and e - 1 <= T // E <= e:
                if rd >> (e - 1) & 3:
                    bad.add('MR')
        for v in range(T - sk, T + 1):
            u = U(an(v))
            pend = x >= 0 and u <= x
            if mode == 'stateful' and pend:
                continue
            b = U(an(v - sk)) if mode == 'stateful' else u - 1
            for y in range(max(1, b - 2), b):
                nx.append((T, rd | 1 << y, sh, xs))
            r2 = rd | 1 << (u - 1)
            if abort:
                nx.append((T, r2, sh, xs))
            if rd & 3 << u:
                bad.add('RS')
            if sh & 3 << u:
                bad.add('SS')
            nx.append((T, r2, sh | 3 << u, xs | 1 << u + 1))
        for s in nx:
            if s not in seen:
                seen.add(s)
                q.append(s)
    return len(seen), sorted(bad)


for c in ((6, 2, 2, 2), (7, 2, 3, 1)):
    for sk in (0, 2):
        for m in ('stateful', 'stateless'):
            for a in (0, 1):
                print(c, sk, m, a, run(*c, sk, m, a))
