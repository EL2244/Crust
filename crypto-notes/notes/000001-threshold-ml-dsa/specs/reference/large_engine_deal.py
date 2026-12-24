"""Frames, pools, the dealing on pair keys and on keys of three, the mix, chosen wires and slices
(sections 2 and 6 of specs/large-engine.md)."""
from large_engine_keys import *
from large_engine_plan import *

def blocks(r, m, k): return r.take(np.kron(np.eye(k, dtype=r.dtype), m))
def columns(r, ranks): return [j * r.w + c for j in ranks for c in range(r.w)]
def project(r): return r.mm(r.IN, r.OUT)
def basis(t, r, shape):  # the unknowns of a shape, as columns on the coordinates of its slots
    k = 1 if single(shape) else t.k
    if shape in (EQUAL, LEVEL): return np.tile(r.eye[:, :1] if shape == EQUAL else r.eye, (k, 1))
    if LOW <= shape < PLAIN: return blocks(r, r.eye, k)[:, :shape - LOW]
    if shape == TRACE0: m = r.eye.copy(); m[5] = r.scale(-pow(int(r.trace[5]), -1, r.mod), r.trace); return m[:, [0, 1, 2, 3, 4, 6, 7]]
    return blocks(r, r.IN if shape in (LANES, S_LANES) else r.eye if shape in (WHOLE, S_WHOLE) else r.eye[:, :1], k)
def aim(t, r, ranks): return r.mm(blocks(r, project(r), t.k), t.weights(r)[:, columns(r, ranks)])  # in(out) of the slots of a cover

class Frame:
    def __init__(s, t, r, kind, shape, start):
        order, s.r = t.circle(start), r
        slots = 1 if single(shape) else t.k
        free = t.M - t.k if kind == "zero" else t.f
        if kind == "zero": s.B = r.zeros(t.k * r.w, 0) if shape == WHOLE or r.field else blocks(r, r.sub(r.eye, project(r))[:, [1, 2, 4, 5]], t.k)
        else: s.B = dict(fixed=lambda: r.zeros(slots * r.w, 0), gate=lambda: aim(t, r, order[-1:]), source=lambda: basis(t, r, shape))[kind]()
        s.L = r.lagrange(t.points(r, order[:free]) + t.slots(r, slots), t.points(r))
        s.free, rest, s.known = columns(r, order[:free]), columns(r, order[free:]), s.L.copy()
        rows = r.mm(s.L[:, len(s.free):], s.B)
        if kind == "gate": rows[rest[-r.w:]], s.known[rest[-r.w:]] = r.eye, 0
        s.extra = [rest[i] for i in r.independent(rows[rest])]
        s.left, s.solve = [c for c in rest if c not in s.extra], r.inverse(rows[s.extra])
    def meet(s, v, slots):  # the word that meets v, its slots and its unknowns
        r = s.r; u = r.mm(s.solve, r.sub(v[s.extra], r.mm(s.known[s.extra], np.concatenate([v[s.free], slots]))))
        slots = r.add(slots, r.mm(s.B, u))
        return r.mm(s.L, np.concatenate([v[s.free], slots])), slots, u
@lru_cache(None)
def frame(*args): return Frame(*args)
def listed_columns(fr, p): return [c for c in fr.left if c // fr.r.w != p]

def lay_out(p, rid):
    """Groups, rows, dealers, parts (ring, kind of frame, shape) and the wedge of each pool."""
    t, before, out = p.t, {}, []
    for pool in p.pools:
        kind, r, shape = pool.code
        G = up(pool.count, (t.M - t.f) * r.w); R = up(pool.count, G * r.w)
        dealers = t.circle(rid[0] + before.get(r, 0), R + t.f); before[r] = before.get(r, 0) + R + t.f
        parts = dict(source=[(r, "source", shape)], gate=[(r, "gate", shape), (r, None, 0)], zero=[(r, "zero", shape)],
                     lift=[(r, "source", shape), (BITS, "zero", shape)])[kind]
        e = t.f if single(shape) else t.f1; s = t.M - e - 2
        wedge = p.groups and kind != "zero" and r != Z104 and shape < PLAIN and s >= 2 and 2 * r.w * G >= s
        out.append(Record(kind=kind, r=r, G=G, R=R, n=r.w * G, dealers=dealers, parts=parts, e=e, s=s, wedge=wedge, deals=up(r.w * G, s) if wedge else 0))
    return out
def draw_words(r, stream, G): return r.planes(stream, r.w, r.w * G).reshape(r.w, r.w, G).transpose(1, 0, 2).reshape(r.w, -1)
def mix(t, x, r, words):  # words[i] are the columns of the words of the dealer with rank i
    F = ZQ if r.field else BITS; w, rows = r.w, len(words[0])
    V = [[F.times(F.invert(F.sub(F.element(i), F.element(t.M - t.f + J)))) for J in range(t.f)] for i in range(x.R)]
    a = np.array(words, r.dtype).reshape(-1, rows, w, x.G).transpose(0, 2, 1, 3).reshape(-1, rows, x.G)
    return r.add(a[:x.R * w], r.mm(r.take(np.block(V)), a[x.R * w:])).transpose(1, 0, 2).reshape(rows, -1)

def wedge_places(t, x, p):  # the nodes and the holders u of a dealer
    nodes = [j for j in range(x.e + 1) if j != p] + [x.e + 1] * (p <= x.e)
    return nodes, [j for j in range(x.e + 1, t.M) if j != p and j not in nodes]
def wedge_draft(t, x, p, W):  # the draft of a holder a from W[b] = W_ab
    r, (nodes, u) = x.r, wedge_places(t, x, p)
    d = r.sub(W[columns(r, u)], r.mm(r.lagrange(t.points(r, nodes), t.points(r, u)), W[columns(r, nodes)]))
    return d.reshape(x.s, r.w, x.deals).transpose(1, 2, 0).reshape(r.w, -1)[:, :x.n]
@lru_cache(None)
def wedge_second(t, r, kind, shape, p):  # the unknowns, the coordinates that fix them, and the others
    B = aim(t, r, [p]) if kind == "gate" else basis(t, r, shape)
    rows = np.concatenate([B, r.eye]) if kind == "gate" else B
    taken = r.independent(rows)
    return B, taken, r.inverse(rows[taken]), [c for c in range(len(B)) if c not in taken]
def wedge_deal(t, x, p, W, slots, own):
    r, (nodes, u) = x.r, wedge_places(t, x, p)
    drafts = np.concatenate([wedge_draft(t, x, p, W[a]) for a in range(t.M)])
    B, taken, solve, rest = wedge_second(t, *x.parts[0], p)
    word = r.mm(r.lagrange(t.points(r, nodes), t.points(r) + t.slots(r, len(B) // r.w)), drafts[columns(r, nodes)])
    D, at = r.sub(drafts, word[:len(drafts)]), word[len(drafts):]
    first = [D[u[i] * r.w + c][np.arange(x.n) % x.s < i] for i in range(1, x.s) for c in range(r.w)]
    unknowns = r.mm(solve, np.concatenate([r.sub(at, slots), own])[taken]); slots = r.add(slots, r.mm(B, unknowns))
    return word[columns(r, [p])], slots, unknowns, first + list(r.sub(at, slots)[rest])
def wedge_read(t, x, p, reader):
    r, (_, u), q = x.r, wedge_places(t, x, p), np.arange(x.deals * x.s)
    D = r.zeros(x.s, r.w, len(q))
    for i in range(1, x.s):
        for c in range(r.w): D[i, c, at] = reader.values(r, len(at := np.flatnonzero((q % x.s < i) & (q < x.n))))
    D = D.reshape(x.s, r.w, x.deals, x.s); D = r.sub(D, D.transpose(3, 1, 2, 0))
    B, _, _, rest = wedge_second(t, *x.parts[0], p)
    delta = r.zeros(len(B), x.n); delta[rest] = reader.values(r, (len(rest), x.n))
    out = r.mm(r.lagrange(t.slots(r, len(B) // r.w) + t.points(r, range(t.f)), t.points(r))[:, :len(B)], delta)
    out[columns(r, u)] = r.add(out[columns(r, u)], D.reshape(x.s * r.w, -1)[:, :x.n])
    return out

def chosen_lanes(t, v, j): return np.flatnonzero((j - np.arange(v.count) // v.how[1] * (t.f + 1)) % t.M <= t.f)
def deal(p, k, rid, kd, own, chosen):
    """The lists of a holder, its drafts of each part of each pool, and its drafts of chosen wires."""
    t, items, drafts, wires = p.t, [], [], {}
    j, number = t.members.index(k.j), t.members
    stream = lambda key, a, b: F(key, "deal", rid + bytes([number[a], number[b]]), 0)
    out = [stream(k.pair[number[l]] if l != j else F(own, "own", rid + le(k.j, 1) + kd), j, l) for l in range(t.M)]
    into = [stream(k.pair[number[l]], l, j) for l in range(t.M)]
    three = {G: F(k.three[n], "wedge", rid + bytes(n), 0) for G in groups_of(t.M, j) for n in [tuple(number[a] for a in G)]} if p.groups else {}
    for x in lay_out(p, rid):
        r, words, W = x.r, {}, {d: x.r.zeros(t.M, t.M, x.r.w, x.deals) for d in x.dealers}
        for G, s in three.items() if x.wedge else ():
            for d in (d for d in G if d in W):
                a, b = (y for y in G if y != d); W[d][a, b] = r.draw(s, r.w * x.deals).reshape(r.w, -1); W[d][b, a] = r.neg(W[d][a, b])
        W = {d: y.reshape(t.M, t.M * r.w, -1) for d, y in W.items()}
        draw = lambda s: [None if x.wedge and i == 0 else draw_words(ring, s, x.G) for i, (ring, _, _) in enumerate(x.parts)]
        for d in x.dealers:
            if d != j: words[d] = draw(into[d]); words[d][0] = wedge_draft(t, x, d, W[d][j]) if x.wedge else words[d][0]; continue
            v = [None if y[0] is None else np.concatenate(y) for y in zip(*map(draw, out))]
            mine, fr = columns(r, [j]), frame(t, *x.parts[0], (j + 1) % t.M)
            slots, cover = r.zeros(len(fr.B), x.n), r.zeros(0, x.n)
            if x.kind == "gate": cover = v[1][mine]; slots = r.mm(aim(t, r, others(t.M, j)), v[1][columns(r, others(t.M, j))])
            if x.wedge: point, slots, u, lists = wedge_deal(t, x, j, W[j], slots, cover)
            else:
                if x.kind == "gate": v[0][mine] = cover
                word, slots, u = fr.meet(v[0], slots); point, lists = word[mine], r.sub(v[0], word)[listed_columns(fr, j)]
            items += [(y, r.n) for y in lists]; words[j] = [point, u][:len(x.parts)]
            if x.kind == "lift":
                fr = frame(t, *x.parts[1], (j + 1) % t.M)
                word = fr.meet(v[1], BITS.mm(blocks(BITS, project(BITS), t.k), BITS.red(slots)))[0]
                items.append((BITS.sub(v[1], word)[listed_columns(fr, j)], 1)); words[j][1] = word[mine]
        drafts.append([mix(t, x, ring, [words[d][i] for d in x.dealers]) for i, (ring, _, _) in enumerate(x.parts)])
    for v in (v for v in p.vectors if v.how[0] == 2):
        r = v.r; wires[v.no] = sums = r.zeros(r.w, v.count)
        for d in range(t.M):
            lanes = chosen_lanes(t, v, d)
            if d != j: point = r.planes(into[d], r.w, len(lanes))
            else:
                streams = np.concatenate([r.planes(s, r.w, len(lanes)) if l != j else r.zeros(r.w, len(lanes)) for l, s in enumerate(out)])
                fr = frame(t, r, "fixed", v.shape, (j + 1) % t.M); word = fr.meet(streams, r.mm(basis(t, r, v.shape), chosen[v.no][:, lanes]))[0]
                items.append((r.sub(streams, word)[listed_columns(fr, j)], r.n)); point = word[columns(r, [j])]
            sums[:, lanes] = r.add(sums[:, lanes], point)
    return items, drafts, wires
def corrections(p, rid, readers):
    """The coordinator's side: corrections on all columns, for each part of each pool and for chosen wires."""
    t, pools, wires = p.t, [], {}
    def read(fr, d, count):
        out = fr.r.zeros(t.M * fr.r.w, count); at = listed_columns(fr, d); out[at] = readers[d].values(fr.r, (len(at), count))
        return out
    for x in lay_out(p, rid):
        words = [[wedge_read(t, x, d, readers[d]) if x.wedge and i == 0 else read(frame(t, r, kind, shape, (d + 1) % t.M), d, x.n) if kind else r.zeros(t.M * r.w, x.n)
                  for i, (r, kind, shape) in enumerate(x.parts)] for d in x.dealers]
        pools.append([mix(t, x, r, [y[i] for y in words]) for i, (r, _, _) in enumerate(x.parts)])
    for v in (v for v in p.vectors if v.how[0] == 2):
        wires[v.no] = sums = v.r.zeros(t.M * v.r.w, v.count)
        for d in range(t.M):
            lanes = chosen_lanes(t, v, d); sums[:, lanes] = v.r.add(sums[:, lanes], read(frame(t, v.r, "fixed", v.shape, (d + 1) % t.M), d, len(lanes)))
    return pools, wires

def pieces(t, r, kind, shape, c, shift):  # the pieces of the slices of c wires, with their frames
    l = t.f + frame(t, r, kind, shape, 0).B.shape[1] // r.w
    tau = max(range(1, min(16, t.M) + 1), key=lambda tau: (l * tau // t.M / tau, -tau))
    u = min(tau, max(1, c // 32))
    return [(slice(c * k // u, c * (k + 1) // u), frame(t, r, kind, shape, t.M * ((k * tau // u + shift) % tau) // tau)) for k in range(u)]
def give_slices(t, r, kind, shape, shift, correction, slots, items):  # it gives the slots of the words
    slots = slots.copy()
    for at, fr in pieces(t, r, kind, shape, correction.shape[1], shift):
        word, slots[:, at], _ = fr.meet(correction[:, at], slots[:, at]); less = r.sub(word, correction[:, at])
        for c in fr.left: items[c // r.w].append((less[c], r.n))
    return slots
def take_slices(t, r, kind, shape, shift, draft, j, reader):
    points = draft.copy()
    for at, fr in pieces(t, r, kind, shape, draft.shape[1], shift):
        for c in (c % r.w for c in fr.left if c // r.w == j): points[c, at] = r.add(points[c, at], reader.values(r, at.stop - at.start))
    return points
