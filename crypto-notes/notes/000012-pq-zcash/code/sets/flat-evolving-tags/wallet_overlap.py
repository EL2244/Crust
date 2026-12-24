# Shown vs read epochs of one note under the wallet rules and mutations of them. The wallet sees tips T-sk..T (any value
# at any time); anchor grid.
# Explicit state: (T, read, shown, last expiry, mined, wait after a restore). Bad: RS read then shown; SS a retry shares
# a tag; MR a mined version shows a read epoch.
def run(E, L, g, A, sk, pre, rt, guard, restore, NE=6):
    U = lambda t: (t - L) // E
    an = lambda v: (v - A) // g * g
    bad = set()
    t0 = 2 * E
    s0 = (t0, 0, 0, -1, False, 0)
    seen = {s0}
    q = [s0]
    while q:
        T, rd, sh, x, mi, wait = q.pop()
        nx = []
        if T < NE * E:
            nx.append((T + 1, rd, sh, x, mi, wait))
        if x >= 0 and not mi and x - 1 <= T // E <= x:
            if rd >> (x - 1) & 3:
                bad.add('MR')
            nx.append((T, rd, sh, x, True, wait))
        for v in range(T - sk, T + 1):
            u = U(an(v))
            if restore and not wait:
                nx.append((T, rd, sh, x, mi, {'e+1': v // E + 2, 'none': 1}[restore]))
            if u < wait:
                continue
            b = {'tip': U(v), 'anchor': u, 'margin': U(an(v - sk))}[pre]
            pend = x >= 0 and u <= x and (not wait or sh >> 20)
            if not mi and not (guard and pend):
                for y in range(max(1, b - 2), b):
                    nx.append((T, rd | 1 << y, sh, x, mi, wait))
            # hand-out: every earlier read is cached; first version, or a retry
            if not mi and (x < 0 or (wait and not sh >> 20) or (U(v) if rt == 'tip' else u) > x):
                m = 3 << u
                if rd & m:
                    bad.add('RS')
                if sh & m:
                    bad.add('SS')
                nx.append((T, rd, sh | m | (1 << 20 if wait else 0), u + 1, False, wait))
        for s in nx:
            if s not in seen:
                seen.add(s)
                q.append(s)
    return len(seen), sorted(bad)


for E, L, g, A in ((6, 2, 2, 2), (7, 2, 3, 1)):
    for a in [
        (2, 'margin', 'anchor', 1, None),
        (2, 'margin', 'anchor', 1, 'e+1'),
        (0, 'tip', 'anchor', 1, None),
        (2, 'anchor', 'anchor', 1, None),
        (0, 'margin', 'tip', 1, None),
        (0, 'margin', 'anchor', 0, None),
        (2, 'margin', 'anchor', 1, 'none'),
    ]:
        print((E, L, g, A), 'skew,query clock,retry clock,pending guard,restore', a, run(E, L, g, A, *a), flush=True)
# delays j at which a retry after n drops avoids catch-up, if the first signed version was r epochs behind
print({(r, n): [j for j in range(4) if r + 2 * n + j <= 3] for r in (-1, 0, 1, 2, 3) for n in (1, 2)})
