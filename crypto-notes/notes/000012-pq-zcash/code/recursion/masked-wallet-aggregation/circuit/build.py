#!/usr/bin/env python3
"""build.py V.prog S.prog IMAGE [name=file ...] : the slot program P_T, its schedule, the formats with their advice, and the image.

Optional parts: V.circuit, V.expanded, S.circuit, S.expanded, text, source, and V.shape and S.shape, the shapes as ../../../shared/wallet-proof
reads them. Parts that are left out are filled with placeholders that only pass the range tests."""
import heapq, os, sys
from math import comb
import numpy as np
from files import *
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from formats import FORMATS, X, LC, NRB
LA = 13   # bits of an index into the table of anchors


def slot_program(V, S):
    """The union of V, without its anchor constraints, and S, followed by the wires of the index, the bound and the table."""
    U = Program()
    U.ncall, U.nhint, U.npub, U.rec, U.emap = V.ncall + S.ncall, V.nhint + S.nhint + 1, 8, 0, 0
    U.info = 5 + 256 * (2 << LA)
    maps, consts = {}, {}
    map_of = lambda m: maps.setdefault(np.ascontiguousarray(m).tobytes(), len(maps))
    const = lambda c: consts.setdefault((c & 2**64 - 1, c >> 64), len(consts))
    const(0)
    parts = {k: [] for k in 'w X L P az fx'.split()}
    off = dict.fromkeys(parts, 0)
    for r, (A, c0, h0) in enumerate([(V, 0, 0), (S, V.ncall, V.nhint)]):
        mm = np.array([map_of(A.mp[128 * i:128 * i + 128]) for i in range(len(A.mp) // 128)], '<u4')
        cc = np.array([consts.setdefault(tuple(c), len(consts)) for c in A.kc.tolist()], '<u4')

        def lane(l):
            l = l.astype(np.int64)
            h = (l // 50 - A.ncall) * 12 + l % 50 // 4 + h0
            return np.where(l == NOL, NOL, np.where(l < 50 * A.ncall, l + 50 * c0, 50 * (U.ncall + h // 12) + h % 12 * 4 + l % 50 % 4))
        w = A.w.copy()
        t = w['t']
        seen = (t == 0) | (t == 3)
        w['ln'][seen], w['map'][seen] = lane(w['ln'][seen]), mm[w['map'][seen]]
        w['k'][t == 3] = mm[w['k'][t == 3]]
        w['src'][t == 3] += off['w']
        w['k'][t == 1] = cc[w['k'][t == 1]]
        w['x0'][(t == 1) | ((t == 3) & (w['op'] == 2))] += off['X']
        w['l0'][t == 1] += off['L']
        w['p0'][t == 1] += off['P']
        az = A.az
        if r == 0:                       # hide the anchor: its public words become 0, and the constraints that read them go
            hidden = set(np.nonzero((t == 2) & (w['k'] >= 4))[0].tolist())
            named = A.lists()
            az = np.array([i for i in az.tolist() if not (named[i] and hidden & set(named[i][0]))], '<u4')
            for i in hidden:
                w[i] = np.zeros(1, WIRE)[0]
                w['t'][i] = 1
        else:
            w['k'][t == 2] += 4
        L, fx = A.L.copy(), A.fx.copy()
        L[:, 0] += off['w']
        L[:, 1] = cc[L[:, 1]]
        fx['ln'] = lane(fx['ln'])
        for k, v in dict(w=w, X=A.X + off['w'], L=L, P=A.P + off['w'], az=az + off['w'], fx=fx).items():
            parts[k].append(v)
        for k in parts:
            off[k] += len(parts[k][-1])
        if r == 0:
            U.emap = int(mm[A.emap])
    w, Xs, Ls, Ps, az, table = [], [], [], [], [], []

    def put(**f):
        x = np.zeros(1, WIRE)[0]
        for k, v in f.items():
            x[k] = v
        w.append(x)
        return off['w'] + len(w) - 1
    words = lambda f: np.array([(f(i) & 2**64 - 1, f(i) >> 64) for i in range(128)], '<u8')
    view = lambda m, a, b: put(t=0, map=m, ln=[a, NOL, b, NOL])
    bit = lambda z: view(map_of(words(lambda i: int(i == z))), x, NOL)

    def add(c, xs, ls=(), ps=()):
        i = put(t=1, k=const(c), x0=off['X'] + len(Xs), nx=len(xs), l0=off['L'] + len(Ls), nl=len(ls), p0=off['P'] + len(Ps), np=len(ps))
        Xs.extend(xs), Ls.extend((a, const(k)) for a, k in ls), Ps.extend(ps)
        return i
    h = U.nhint - 1
    x = 50 * (U.ncall + h // 12) + h % 12 * 4
    az.append(add(0, [view(map_of(words(lambda j: 0 if j % 16 < LA and j < 48 and j != 32 else 1 << j)), x, x + 2)]))

    def unit(a, n):                      # the wires eq(x_a ... x_(a+n-1), k)
        if n == 1:
            b = bit(a)
            return [add(1, [b]), b]
        lo, hi = unit(a, (n + 1) // 2), unit(a + (n + 1) // 2, n // 2)
        return [add(0, [], ps=[(p, q)]) for q in hi for p in lo]
    v, u = unit(0, LA // 2), unit(LA // 2, LA - LA // 2)
    A, B = [bit(k) for k in range(LA)], [bit(16 + k) for k in range(LA)]
    Gs = [add(0, [])] + [bit(32 + k) for k in range(1, LA)] + [add(0, [])]
    p, q = [add(0, [B[k], A[k]]) for k in range(LA)], [add(0, [Gs[k], A[k]]) for k in range(LA)]
    az += [add(0, [Gs[k], Gs[k + 1]], ps=[(p[k], q[k])]) for k in range(LA)]
    az.append(add(0, [put(t=2, k=8), B[0]], [(B[k], 1 << k) for k in range(1, LA)]))
    l, k0 = off['L'] + len(Ls), len(consts)
    for e in range(2):                   # the table: its entries are the last constants, zero in the file
        b, rows = view(0, 16 + 4 * e, 18 + 4 * e), []
        for i in range(len(u)):
            rows.append(put(t=1, x0=0, l0=l + len(table), nl=len(v)))
            table += [(v[j], k0 + 2 * (len(v) * i + j) + e) for j in range(len(v))]
        az.append(add(0, [b], ps=list(zip(u, rows))))
    cat = lambda k, new, dt: np.concatenate(parts[k] + [np.array(new, dt)])
    U.ops, U.fx = np.zeros(0, OP), np.concatenate(parts['fx'])
    U.w, U.X, U.az = cat('w', w, WIRE), cat('X', Xs, '<u4'), cat('az', az, '<u4')
    U.L, U.P = cat('L', Ls + table, '<u4'), cat('P', Ps, '<u4')
    U.kc = np.array(list(consts) + [(0, 0)] * (2 << LA), '<u8')
    U.mp = np.frombuffer(b''.join(maps), WORD)
    return U


def schedule(U):
    """A product is opened at its depth, and a sum is expanded at its own. Factors are chosen greedily, most products first."""
    named = U.lists()
    need = [False] * len(named)
    for i in U.az.tolist():
        need[i] = True
    for i in range(len(named) - 1, -1, -1):
        if need[i] and named[i]:
            for j in named[i][0]:
                need[j] = True
            for a, b in named[i][1]:
                need[a] = need[b] = True
    order = [i for i, n in enumerate(need) if n]
    depth, terms = [0] * len(named), {}
    for i in order:
        if named[i]:
            d = max((depth[j] for j in named[i][0]), default=0)
            for a, b in named[i][1]:
                l = 1 + max(depth[a], depth[b])
                terms.setdefault(l, []).append((a, b, i))
                d = max(d, l)
            depth[i] = d
    DM = max(terms)
    arrays = [order]
    for l in range(DM + 1):
        t, at = terms.get(l, []), {}
        for j, (a, b, _) in enumerate(t):
            at.setdefault(a, []).append(j)
            if b != a:
                at.setdefault(b, []).append(j)
        degree, owner, chosen = {i: len(v) for i, v in at.items()}, [None] * len(t), []
        heap = [(-d, i) for i, d in degree.items()]
        heapq.heapify(heap)
        while heap:
            d, i = heapq.heappop(heap)
            if degree[i] and -d != degree[i]:
                heapq.heappush(heap, (-degree[i], i))
            elif degree[i]:
                for j in at[i]:
                    if owner[j] is None:
                        owner[j] = i
                        degree[t[j][0] ^ t[j][1] ^ i] -= 1
                degree[i] = 0
                chosen.append(i)
        chosen.sort()
        start, other, total = [], [], []
        for i in chosen:
            start.append(len(other))
            for j in at[i]:
                if owner[j] == i:
                    other.append(t[j][0] ^ t[j][1] ^ i)
                    total.append(t[j][2])
        arrays += [[i for i in reversed(order) if named[i] and depth[i] == l], chosen, start + [len(other)] if l else [], other, total]
    out = [DM, LC, NRB]
    for a in arrays:
        out += [len(a)] + a
    return np.array(out, '<u4').tobytes()


def root_up(x, r):
    lo, hi = 0, 1 << x.bit_length() // r + 1
    while hi - lo > 1:
        m = lo + hi >> 1
        lo, hi = (lo, m) if m ** r >= x else (m, hi)
    return hi


def points_ok(A, N, t, g, extra):
    return (((A - 1) * (2**64 + N)) ** t * 2**128 + extra * (N << 64) ** t) << 128 + X <= (N << 64) ** t << 128 + g


def sampled(first, R, nu, N, k, t, gq, gf, a, j, D):
    """The advice (a, j, D, L, u) if the tests of Lemma 3 pass with the least L and u, and None otherwise."""
    if not (k + (R + 1) * j <= a <= N and a * a > N * (k - 1)):
        return None
    L = N * (a - k + 1) // (a * a - N * (k - 1))
    x = L ** 3 * (R + nu - 1) ** (R + 3)
    u = max(1, root_up(-(-x // D ** 3), R))
    ok = x < 2**128 and N + (D + 1 + u + R + 2 * first) * (j + 1) <= (j + 1) << gf and points_ok(a + (R - 1) * j, N, t, gq, 1)
    return (a, j, D, L, u) if ok else None


def last(R, N, k, t, gq, gf, r, A):
    return k + 3 * r < A <= N and points_ok(A, N, t, gq, 0) and 2 ** (R * (r + 1)) * comb(N, k + 2 * r + 1) << 128 <= comb(A - r - 1, k + r) << gf + 128 * (r + 1)


def advice(n, hb, lv, z):
    """The advice of formats.py where it passes at z positions; otherwise a search. None if a level cannot be certified."""
    out = []
    for l, ((R, nu, N, k), (_, _, t, gq, gf, _, rho, a, j, D)) in enumerate(zip(levels(n, hb, lv, z), lv)):
        lo, hi = 1, N                    # the largest agreement that the points allow
        while hi - lo > 1:
            m = lo + hi >> 1
            lo, hi = (m, hi) if points_ok(m, N, t, gq, not rho) else (lo, m)
        if rho:
            found = next(((A, 0, 0, 0, 0) for A in (a, lo) if k >= 2 and last(R, N, k, t, gq, gf, rho - 1, A)), None)
        else:
            tries = [(a, j, D)] + [(lo - (R - 1) * j, j, D) for j in ((N >> gf) * s // 16 for s in range(17, 64)) for D in (64, 128, 256, 448, 768, 1280, 2048)]
            found = next(filter(None, (sampled(l == 0, R, nu, N, k, t, gq, gf, *x) for x in tries)), None)
        if not found:
            return None
        out.append(found)
    return out


def image(V, S, extra, head):
    U = slot_program(Program(V), Program(S))
    z, (net, branch) = positions(U)[2], head[0][9:11]
    records, adv = b'', b''
    for n, hb, lv in FORMATS:
        a = advice(n, hb, lv, z)
        if a is None:
            print('format of %d slots left out: no advice passes at %d positions' % (n, z))
            continue
        u = [0x6c616573, 1, X, n, hb, len(lv), 130, z] + [net & NOL, net >> 32, branch & NOL, branch >> 32]
        for l, x in enumerate(lv):
            u += list(x[:7]) + [15 * (l == 0)]
        records += np.array(u + [0] * (60 - len(u)), '<u4').tobytes()
        adv += np.array(sum(map(list, a), []) + [0] * (30 - 5 * len(a)), '<u8').tobytes()
    blank = bytes(8 * (5 + 4 * 8193))
    sec = [b''] * 19
    sec[0], sec[4], sec[5], sec[9], sec[15], sec[16] = records, U.bytes(), schedule(U), adv, S, V
    for i, name, default in (6, 'V.circuit', b''), (7, 'V.expanded', blank), (8, 'text', b''), (10, 'source', b''), (17, 'S.circuit', b''), (18, 'S.expanded', blank):
        sec[i] = extra.get(name, default)
    h = [0] * 128
    h[0], h[3], h[7], h[8], h[9], h[10], h[12], h[14], h[15] = 0x6567616d692d7170, 19, 1, net, branch, 1, len(records) // 240, LA, 2
    h[16:24], h[80:88], h[24:43] = head[0][:8], head[1][:8], map(len, sec)
    h[44], h[56], h[108], h[120] = 15, 2, 15, 1
    h[50], h[55], h[114], h[119] = head[0][13], head[0][11], head[1][13], head[1][11]
    return np.array(h, '<u8').tobytes() + b''.join(s + bytes(-len(s) % 64) for s in sec)


if __name__ == '__main__':
    extra = {k: open(v, 'rb').read() for k, v in (a.split('=') for a in sys.argv[4:])}
    shape = lambda k, id: list(map(int, extra.pop(k).split(b','))) if k in extra else [0] * 7 + [id, 15, 1, 1, 0, 0, 0]
    head = shape('V.shape', 8), shape('S.shape', 10)
    m = image(open(sys.argv[1], 'rb').read(), open(sys.argv[2], 'rb').read(), extra, head)
    open(sys.argv[3], 'wb').write(m)
    h, sec = sections(m)
    U, (_, order, st) = Program(sec[4]), read_schedule(sec[5])
    print('calls %d hints %d constraints %d positions %d wires %d weighted %d products %d factors %s formats %d bytes %d digest %s' % (
        U.ncall, U.nhint, len(U.az) + len(U.fx), positions(U)[2], len(U.w), len(order), len(U.P), [len(s[1]) for s in st[::-1]], h[12], len(m), circuit_digest(m).hex()))
