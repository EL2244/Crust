"""Tables of multiples and levels of sums as formula lines.  A point is (x, u) with u = 2y, over a common denominator."""
import itertools


class Lines:
    def __init__(s): s.text, s.count, s.phases = [], itertools.count(), []
    def __call__(s, e, name=None, how="="):
        name = name or f"t{next(s.count)}"; s.text.append(f"{name} {how} {e}"); return name
    def cut(s): s.phases.append("\n".join(s.text)); s.text = []
    def scale(s, q, f2, f3, name=(None, None)): return s(f"{q[0]}*{f2}", name[0]), s(f"{q[1]}*{f3}", name[1])
    def others(s, d):
        """The product of all d, and for each the product of the others: 3m - 5 multiplications."""
        if len(d) == 1: return d[0], [None]
        low = [None, d[0]]
        for t in d[1:-1]: low.append(s(f"{low[-1]}*{t}"))
        acc, out = d[-1], [low[-1]]
        for i in range(len(d) - 2, 0, -1): out.append(s(f"{low[i]}*{acc}")); acc = s(f"{acc}*{d[i]}")
        return s(f"{acc}*{d[0]}"), (out + [acc])[::-1]
    def inverses(s, d, frame, unit):
        """1/(2 frame d) for each d, and 1/frame, by one inversion, which the caller makes between two phases (den, inv)."""
        low = [None, d[0]]
        for t in d[1:]: low.append(s(f"{low[-1]}*{t}"))
        s(f"2*{frame}*{low[-1]}" if frame else f"2*{low[-1]}", "den"); s.cut(); acc = i = s("inv*cube") if unit != 1 else "inv"; out = []
        for k in range(len(d) - 1, 0, -1): out.append(s(f"{low[k]}*{acc}")); acc = s(f"{acc}*{d[k]}")
        return (out + [acc])[::-1], frame and s(f"2*{low[-1]}*{i}")
    def conjugates(s, cu, tu, l, xc, q, plus=(None, None), minus=(None, None), two="2*"):
        """c + q and c - q; cu, tu: 2y on the old denominator, xc and q on the new one; a name False leaves that sum out."""
        out = []
        for sign, name in (("-", plus), ("+", minus)):
            if name is False: out.append(None); continue
            m = s(f"{l}*({cu} {sign} {tu})"); x = s(f"{m}**2 - {xc} - {q[0]}", name[0]); out.append((x, s(f"{two}{m}*({q[0]} - {x}) {sign} {q[1]}", name[1])))
        return out
    def double(s, q, l, square=True, more=True):
        """2q, q over the new denominator, N^2, and the tangent at 2q."""
        g = s(f"{q[1]}**2"); b = s(f"{g}*{q[0]}"); x = s(f"{l}**2 - 2*{b}"); gg = s(f"{g}**2") if square else None
        u = s(f"2*{l}*({b} - {x}) - {gg}") if square else s(f"-{g}**2 - 2*{l}*({x} - {b})")
        return (x, u), (b, gg), g, more and s(f"({b} - {x})**2 - {l}*{u}")
    def last_level(s, pairs, centre, U, frame, entry, unit, ys=False, F="F"):
        """pairs (c, j): the entries c + j and c - j; all of U move along.  unit: by an inversion, onto the curve itself; ys: y for 2y."""
        d = [s(f"{centre[c][0]} - {U[j][0]}") for c, j, *_ in pairs]
        if unit: l, f = s.inverses(d, frame, unit)
        else: prod, l = s.others(d); f = s(f"2*{prod}"); s(f"{frame}*{f}", F)
        f2 = s(f"{f}**2"); f3 = s(f"{f}*{f2}")
        if ys: f3 = s(f"half({f3})")
        T = {j: s.scale(U[j], f2, f3, entry(j)) for j in U}; xc = {c: T[c][0] if c in T else s(f"{centre[c][0]}*{f2}") for c in dict.fromkeys(c for c, *_ in pairs)}
        for (c, j, *only), t in zip(pairs, l): s.conjugates(centre[c][1], U[j][1], t, xc[c], T[j], False if only else entry(c + j), entry(c - j), "" if ys else "2*")


def three(L, x1, y1):
    """P and 3P over (2y) h, and the tangent at 3P."""
    u1 = L(f"2*{y1}"); l = L(f"3*{x1}**2 - three"); g = L(f"{u1}**2"); b = L(f"{g}*{x1}"); x = L(f"{l}**2 - 2*{b}"); gg = L(f"{g}**2"); h = L(f"{x} - {b}")
    s = L(f"{l}*({b} - {x}) - {gg}"); h2 = L(f"{h}**2"); h3 = L(f"{h}*{h2}"); F = L(f"{u1}*{h}"); P1 = L.scale((b, gg), h2, h3)
    t = L(f"{P1[0]} + {h3}"); x3 = L(f"{s}**2 - {P1[0]} - {t}"); u3 = L(f"2*{s}*({P1[0]} - {x3}) - {P1[1]}")
    return P1, (x3, u3), F, L(f"({P1[0]} - {x3})*({t} - {x3}) - {s}*{u3}")


def odd_multiples(L, x1, y1, count, entry, affine, ys):
    """P, 3P, .. (count = 8, 16 or 32 entries) around the centres 6, 12, 24, 48."""
    P1, q, F, l = three(L, x1, y1); ch = []; steps = {8: 2, 16: 3, 32: 4}[count]
    for i in range(steps): nxt, old, g, l = L.double(q, l, square=i != {8: 9, 16: 1, 32: 2}[count], more=i + 1 < steps); ch.append((q, old, g)); q = nxt
    N = [c[0][1] for c in ch]
    if count == 8:                                      # 6 -+ 1 and 12 -+ 1, 3
        t = L(f"{N[0]}*{N[1]}"); t2 = L(f"{t}**2"); E = {1: L.scale(P1, t2, L(f"{t}*{t2}")), 3: L.scale(ch[0][1], ch[1][2], L(f"{N[1]}*{ch[1][2]}"))}
        return L.last_level([(6, 1), (12, 1), (12, 3)], {6: ch[1][1], 12: q}, E, L(f"{F}*{t}"), entry, affine, ys)
    if count == 16:                                     # 6 -+ 1 over the denominator of 6P; then 12 -+ 1, 3 and 24 -+ 1, 3, 5, 7
        E1 = L.scale(P1, ch[0][2], L(f"{N[0]}*{ch[0][2]}")); six = ch[1][0]; m = L(f"{N[1]}*{N[2]}"); H = L(f"{six[0]} - {E1[0]}"); f = L(f"2*{H}*{m}"); F = L(f"{F}*{N[0]}"); F = L(f"{F}*{f}")
        r2 = L(f"{f}**2"); r3 = L(f"{f}*{r2}"); U = {1: L.scale(E1, r2, r3), 3: L.scale(ch[0][1], r2, r3)}
        U[7], U[5] = L.conjugates(six[1], E1[1], m, L(f"{six[0]}*{r2}"), U[1]); f4 = L(f"2*{H}"); s2 = L(f"{f4}**2"); s3 = L(f"{f4}*{s2}")
        return L.last_level([(12, 1), (12, 3)] + [(24, j) for j in (1, 3, 5, 7)], {12: L.scale(ch[2][1], s2, s3), 24: L.scale(q, s2, s3)}, U, F, entry, affine, ys)
    (x6, u6), (x12, u12) = ch[1][1], ch[2][0]; t = L(f"{N[0]}*{N[1]}"); t2 = L(f"{t}**2"); E1 = L.scale(P1, t2, L(f"{t}*{t2}")); E3 = L.scale(ch[0][1], ch[1][2], L(f"{N[1]}*{ch[1][2]}"))
    H1, H2, H3 = L(f"{x6} - {E1[0]}"), L(f"{x12} - {E1[0]}"), L(f"{x12} - {E3[0]}")
    m = L(f"{N[2]}*{N[3]}"); a = L(f"{H1}*{H3}"); v = L(f"{H2}*{m}"); f2 = L(f"2*{a}*{v}"); f4 = L(f"2*{H2}*{a}"); F = L(f"{F}*{t}"); F = L(f"{F}*{f2}")
    r2 = L(f"{f2}**2"); r3 = L(f"{f2}*{r2}"); s2 = L(f"{f4}**2"); s3 = L(f"{f4}*{s2}"); U = {1: L.scale(E1, r2, r3), 3: L.scale(E3, r2, r3)}
    x6c = L(f"{x6}*{r2}"); x12c = L(f"{x12}*{r2}")
    U[7], U[5] = L.conjugates(u6, E1[1], L(f"{H3}*{v}"), x6c, U[1]); U[13], U[11] = L.conjugates(u12, E1[1], L(f"{m}*{a}"), x12c, U[1]); U[15], U[9] = L.conjugates(u12, E3[1], L(f"{H1}*{v}"), x12c, U[3])
    L.last_level([(24, j) for j in (1, 3, 5, 7)] + [(48, j) for j in range(1, 16, 2)], {24: L.scale(ch[3][1], s2, s3), 48: L.scale(q, s2, s3)}, U, F, entry, affine, ys)


def two_tables(L, x1, y1, entry, also):
    """The odd multiples to 31 of P and of 32P over one denominator, from ten doublings: 3, 5 = 4 -+ 1, 7 = 8 - 1; 16 -+ j, 32 - j."""
    q = (x1, L(f"2*{y1}")); l = L(f"3*{x1}**2 - three"); ch = []
    for i in range(10): nxt, old, g, l = L.double(q, l, square=i in (0, 2, 3, 4, 5, 7, 8, 9) or 1 << i == also, more=i < 9); ch.append((q, old, g)); q = nxt
    at = {1024: q, 512: ch[9][1]}; G = ch[9][0][1]      # G: from the denominator of 2^(i + 1) P to that of 1024 P
    for i in range(8, -1, -1):
        if ch[i][1][1]: G2 = ch[9][2] if i == 8 else L(f"{G}**2"); at[1 << i] = L.scale(ch[i][1], G2, L(f"{G}*{G2}"))
        G = L(f"{G}*{ch[i][0][1]}")
    d = [L(f"{at[c * b][0]} - {at[b][0]}") for b in (1, 32) for c in (4, 8)]; prod, l = L.others(d); f = L(f"2*{prod}"); G = L(f"{G}*{f}"); f2 = L(f"{f}**2"); f3 = L(f"{f}*{f2}")
    U = {b: L.scale(at[b], f2, f3) for b in (1, 32)}; centre = {c: L.scale(at[c], f2, f3) for c in (16, 512, 1024)}; centre[32] = U[32]
    if also: U[also] = centre.get(also) or L.scale(at[also], f2, f3)      # one more multiple that moves along
    for k, b in enumerate((1, 32)):
        U[5 * b], U[3 * b] = L.conjugates(at[4 * b][1], at[b][1], l[2 * k], L(f"{at[4 * b][0]}*{f2}"), U[b]); U[7 * b] = L.conjugates(at[8 * b][1], at[b][1], l[2 * k + 1], L(f"{at[8 * b][0]}*{f2}"), U[b], False)[1]
    L.last_level([(16 * b, j * b) for b in (1, 32) for j in (1, 3, 5, 7)] + [(32 * b, j * b, "-") for b in (1, 32) for j in (1, 3, 5, 7)], centre, U, G, entry, False, False, "F0")


def sums(L, pairs, out, single, how, unit, F0="F0"):
    """out[j] = the sum of the two points pairs[j], all over one denominator.  how: 'level' (minus the sums, over a new denominator), 'inverse' (over the old one),
    'prepared' (the tables are brought to the new denominator and looked up again: single = the names of both tables, old and new)."""
    h = [L(f"{a[0]} - {b[0]}") for a, b in pairs]
    if how == "inverse": l, _ = L.inverses(h, None, unit)
    else: q, l = L.others(h); f = L(f"2*{q}"); L(f"{F0}*{f}", "F"); W = L(f"{f}**2"); C = L(f"{W}*{q if how == 'level' else f}")
    m = [L(f"{t}*({a[1]} - {b[1]})") for t, (a, b) in zip(l, pairs)]
    if how == "level":
        for s, (a, b), o in zip(m, pairs, out): w = L(f"{W}*({a[0]} + {b[0]})"); L(f"{s}**2 - {w}", o[0]); L(f"{s}*({o[0]} - {w} + {o[0]}) + {C}*({a[1]} + {b[1]})", o[1])
        if single: L(f"-2*{single[0][1]}*{C}", single[1][1]); L(f"{single[0][0]}*{W}", single[1][0])
        return
    if how == "inverse": L(single[0][0], single[1][0]); L(single[0][1], single[1][1])
    if how == "prepared":
        for (x, u), (xx, uu) in single[0]: L.scale((x, u), W, C, (xx, uu))
        for x, xx in single[1]: L(f"{x}*{W}", xx)
        L.cut()
    for s, (a, b), o in zip(m, pairs, out): L(f"{s}**2 - {a[0]} - {b[0]}", o[0]); L(f"2*{s}*({b[0]} - {o[0]}) - {b[1]}", o[1])
