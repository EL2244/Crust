"""The rounds of a batch, at a holder and at the coordinator (sections 1, 3, 4, 5, 7 and 8 of specs/large-engine.md)."""
from large_engine_check import *
from large_engine_deal import *

def salt(k, kid, new): return H("salt", new + kid + k.setup + le(k.j, 1))
def chain(at, g, public): return H("chain", le(at, 2) + g + public)
def drawn(pool): return np.concatenate([v.words.at for v in pool.drawn])
def list_parts(p, last): return [(c.r, c.mu.count, p.t.f) for c in p.checks if not c.bytes] if last else [(c.r, c.by.count, p.t.f1) for c in p.checks]
def sent_shapes(p, y):  # ring, planes and bits of what a place sends, each with y.count lanes
    by_values = len(values(p.t, y)) if p.by_values or y.kind not in ("gate", "lift") else 0
    if y.kind != "lift": return [(y.r, by_values or y.r.w, y.r.n)]
    return [(BITS, by_values or 8, 1)] * y.has + [(y.r, by_values or 8, y.m)]
class Points(dict):
    def __init__(x, p, given): super().__init__(given); x.p = p
    def __missing__(x, no): x[no] = x.p.vectors[no].points(x); return x[no]
def evaluate(f, x):  # the point of a form
    r = f.r; out = x[f.linear.no] if f.linear else r.zeros(r.w, f.count)
    for a, b in f.products: out = r.add(out, r.mul(x[a.no], x[b.no]))
    if f.star:
        p, runs, a, b = f.star; a, b = (x[v.no].reshape(r.w, -1, runs, p).transpose(1, 2, 0, 3) for v in (a, b))
        full = [r.mm(r.zz, r.cross(y, b[k % len(b)][..., ::-1]).reshape(r.w ** 2, -1)) for k, y in enumerate(a)]
        out = np.concatenate([r.sub(y[:, p - 1:], np.pad(y[:, :p - 1], ((0, 0), (1, 0)))) for y in full], 1)
    return out

def stored_digest(t, k): return H("stored", t.bytes() + le(t.members.index(k.j), 1) + k.setup + b"".join(k.pair[l] for l in t.members))
def holder(p, k, kid, new, request, own, note, inputs, later):
    t = p.t; j, M, number = k.admit(t), t.M, t.members
    reader = Reader(request); names = reader.bytes(128); reader.bytes(int.from_bytes(reader.bytes(4), "little"))
    salts = [reader.bytes(64) for _ in range(M)]; reader.end()
    need(names == kid + k.setup and salts[j] == salt(k, kid, fresh(new)) and (k.three or not p.groups)); fresh(own)
    for v in (v for v in p.vectors if v.how[0] in (1, 2)):  # given points and chosen values
        need(inputs[v.no].shape == (v.r.w if v.how[0] == 1 else basis(t, v.r, v.shape).shape[1], v.count) and (inputs[v.no] == v.r.red(inputs[v.no])).all())
    g = rid = H("name", p.digest + request)
    kd, rounds = stored_digest(t, k), iter(range(1, p.rounds + 1))
    mac = lambda use, a, b: F(k.pair[number[a + b - j]], "mac", bytes([use, number[a], number[b]]) + g)
    macs = lambda use: b"".join(mac(use, j, l) for l in others(M, j))
    def summed(reader, use): need(reader.bytes(32) == xor(*(mac(use, l, j) for l in others(M, j))), "Test")
    def pads(at):
        streams = [(l, F(k.pair[number[l]], "pad", le(at, 2) + g + ends(k.j, number[l]), 0)) for l in others(M, j)]
        def add(r, v):
            for l, s in streams: v = (r.add if j < l else r.sub)(v, r.draw(s, v.size).reshape(v.shape))
            return v
        return add
    def step(message): reply = yield message; need(stored_digest(t, later(next(rounds))) == kd); fresh(note); return Reader(reply)
    read = lambda r, point, s, rows: r.mm(rows, r.mm(t.weight(r, j, s), point))  # maps on L_{j,s} times a point

    items, drafts, chosen = deal(p, k, rid, kd, own, inputs)
    draft = lambda words, part=0: drafts[words.pool.no][part][:, words.at]
    x = Points(p, {no: y for no, y in inputs.items() if no not in chosen})
    reader = yield from step(macs(0) + text(items)); summed(reader, 0)
    for pool in (pool for pool in p.pools if pool.drawn):
        points, at = take_slices(t, pool.code[1], "source", pool.code[2], pool.no, drafts[pool.no][0][:, drawn(pool)], j, reader), 0
        for v in pool.drawn: x[v.no] = points[:, at:at + v.count]; at += v.count
    for no, y in chosen.items(): v = p.vectors[no]; x[no] = take_slices(t, v.r, "fixed", v.shape, no, y, j, reader)
    reader.end(); g = chain(1, g, b"")

    for at in range(2, p.r0 + 1):
        items, pad = [], pads(at)
        for y in (y for c in p.classes(at) for y in c):
            r, phi = y.r, evaluate(y.form, x)
            all_values = lambda r, point: np.array([read(r, point, s, r.OUT)[b] for _, s, b in values(t, y, r)], U)
            if y.kind == "lift":
                rho = x[y.rho.no]; square = r.add(r.mul(rho, rho), rho)
                if p.by_values: out = ([pad(BITS, all_values(BITS, BITS.add(phi, rho)))] if y.has else []) + [pad(r, all_values(r, square))]
                else: out = ([BITS.add(phi, draft(y.rho.words, 1))] if y.has else []) + [r.sub(square, draft(y.zero))]
            elif y.kind == "gate" and not p.by_values: out = [r.sub(phi, draft(y.words, 1))]
            else:
                mask, out = r.take(draft(y.words)), all_values(r, phi)
                for v, s, b in values(t, y):
                    wire, slot, row = target(y, v, s, b); out[v] = r.sub(out[v], read(r, mask, slot, maps(y))[row, wire])
                out = [pad(r, out)]
            items += [(v, n) for v, (_, _, n) in zip(out, sent_shapes(p, y))]
        reader = yield from step((macs(1) if at == 2 else b"") + text(items))
        if at == 2: summed(reader, 1)
        for no, c in enumerate(p.classes(at)):
            vs = [y.root for y in c] + [y.iota for y in c] if c[0].kind == "lift" else [y.new for y in c]; r = vs[0].r
            start = r.zeros(r.w, sum(v.count for v in vs)) if c[0].kind == "lift" else np.concatenate([draft(y.words) for y in c], 1)
            points, first = take_slices(t, r, "fixed", vs[0].shape, at + no, start, j, reader), 0
            for v in vs: x[v.no] = points[:, first:first + v.count]; first += v.count
        reader.end(); g = chain(at, g, b"")

    at, mine = p.r0 + 1, F(note, "note", g + le(k.j, 1) + kd)
    reader = yield from step(mine); need(cut(reader.data, 32, M)[j] == mine, "Test"); g = chain(at, g, reader.data)
    checks = [Check(t, c, j, x, g) for c in p.checks if not c.bytes]
    for level in range(p.depth):
        at += 1; pad, busy = pads(at), [c for c in checks if level < len(c.c.levels)]
        reader = yield from step(text([(pad(c.r, c.level(level)), c.r.n) for c in busy]))
        sums = [reader.values(c.r, c.masks.shape) for c in busy]; reader.end(); g = chain(at, g, reader.data)
        for c, y in zip(busy, sums): c.take(level, y, g)
    reader = yield from step(macs(2)); summed(reader, 2); reader.end(); g = chain(at + 1, g, b"")
    parts, name, points = list_parts(p, False), H("list-name", le(0, 1) + g), [form(p, c, j, x, g) for c in p.checks]
    reader = yield from step(list_send(t, k, name, parts, points) + text([(c.r.sub(c.Y.whole[:, 0], draft(c.c.zero)), c.r.n) for c in checks]))
    shown, total = list_shown(t, parts, reader); end = reader.at // 8
    list_test(t, k, name, parts, points, shown, total)
    slots = [reader.values(c.r, (t.k, c.r.w, c.L.n)) for c in checks]; reader.end()
    g = chain(at + 2, g, reader.data[:end - 32] + reader.data[end:]); pad = pads(at + 3)
    reader = yield from step(text([(pad(c.r, c.blind(y)), c.r.n) for c, y in zip(checks, slots)]))
    sums = [reader.values(c.r, c.L.n) for c in checks]; reader.end(); g = chain(at + 3, g, reader.data)
    parts, name, points = list_parts(p, True), H("list-name", le(1, 1) + g), [x[c.c.mu.no] for c in checks]
    reader = yield from step(list_send(t, k, name, parts, points))
    shown, total = list_shown(t, parts, reader); reader.end()
    list_test(t, k, name, parts, points, shown, total)
    need(not any(c.r.add(c.L.whole(list_slots(t, c.r, t.f, y, 1))[0], e).any() for c, y, e in zip(checks, shown, sums)), "Test")
    return g, {v.no: x[v.no] for v in p.vectors[:p.own] if not v.hidden}

def root_of(r, m, square, parity):  # the root of y^2 + y = square modulo 2^m with this parity, and 1/(-1 - 2y)
    y = parity.copy()
    for k in range(1, m): y |= (y * y + y - square) & U(1 << k)
    unit = r.neg(r.add(r.add(y, y), U(1))); inverse = unit
    for _ in range(6): inverse = r.red(inverse * (U(2) - unit * inverse))
    return y, inverse
def new_slots(t, y, sums, kept):  # the slots of the word of a place by values, from its sums and the slots of the corrections
    r, wide = y.new.r, y.kind in ("coordinates", "level")
    lanes = y.new.shape in (LANES, S_LANES); k = len(kept) // r.w
    out = kept.reshape(k, r.w, -1).copy()
    if not wide: out = np.stack([r.mm(project(r) if lanes else r.one[:, None] * r.OUT[0], a) for a in out])
    elements = r.dual if wide else r.IN if lanes else r.eye
    for v, s, b in values(t, y):
        wire, slot, row = target(y, v, s, b)
        np.add.at(out[slot], (slice(None), wire), r.red(elements[:, row] * r.take(sums[v])))
    if single(y.new.shape): out = out[:1]
    if y.new.shape in (EQUAL, LEVEL): out[:] = out[0]
    return r.red(out).reshape(-1, y.new.count)

def coordinator(p, request, state):
    t = p.t; M = t.M; state.g = rid = H("name", p.digest + request)
    def sums_of(readers): return [xor(*m) for m in toward([[x.bytes(32) for _ in range(M - 1)] for x in readers], M)]
    def close(at, readers, public):
        for x in readers: x.end()
        state.g = chain(at, state.g, public)
    def added(readers, r, shape): return r.red(sum(x.values(r, shape) for x in readers))
    slots_of = lambda r, columns: r.mm(t.weights(r), columns)
    readers = [Reader(m) for m in (yield)]
    sums, items, moved = sums_of(readers), [[] for _ in range(M)], {}
    pools, chosen = corrections(p, rid, readers); close(1, readers, b"")
    fix = lambda words, part=0: pools[words.pool.no][part][:, words.at]
    for pool in (pool for pool in p.pools if pool.drawn):
        _, r, shape = pool.code; at = drawn(pool)
        slots = give_slices(t, r, "source", shape, pool.no, pools[pool.no][0][:, at], r.zeros((1 if single(shape) else t.k) * r.w, len(at)), items)
        moved |= {v.no: slots[:, np.isin(at, v.words.at)] for v in pool.drawn}
    for no, y in chosen.items(): v = p.vectors[no]; give_slices(t, v.r, "fixed", v.shape, no, y, v.r.zeros(t.k * v.r.w, v.count), items)
    readers = [Reader(m) for m in (yield [a + text(b) for a, b in zip(sums, items)])]

    for at in range(2, p.r0 + 1):
        sums, items = sums_of(readers) if at == 2 else [b""] * M, [[] for _ in range(M)]
        sent = {y.no: [np.stack([x.values(r, (n, y.count), bits) for x in readers]) for r, n, bits in sent_shapes(p, y)] for c in p.classes(at) for y in c}
        for no, c in enumerate(p.classes(at)):
            r, slots, more = c[0].r, [], []
            out = lambda r, y: r.mm(blocks(r, r.OUT, t.k), y)
            for y in c:
                got = [a.sum(0) if p.by_values or y.kind not in ("gate", "lift") else a.reshape(-1, y.count) for a in sent[y.no]]
                if y.kind == "lift":
                    square, parity = got[-1], BITS.red(got[0]) if y.has else r.zeros(t.k * 4, y.count)
                    if not p.by_values:
                        square = out(r, slots_of(r, r.add(square, fix(y.zero))))
                        if y.has: parity = out(BITS, BITS.add(slots_of(BITS, BITS.add(parity, fix(y.rho.words, 1))), BITS.red(moved[y.rho.no])))
                    root, inverse = (r.mm(blocks(r, r.IN, t.k), a) for a in root_of(r, y.m, square, parity))
                    slots.append(root); more.append(inverse)
                elif y.kind == "gate" and not p.by_values: slots.append(r.mm(blocks(r, project(r), t.k), slots_of(r, got[0])))
                else: slots.append(new_slots(t, y, r.red(got[0]), slots_of(y.new.r, fix(y.words))))
            slots, v = np.concatenate(slots + more, 1), c[0].root if more else c[0].new
            correction = v.r.zeros(M * r.w, slots.shape[1]) if more else np.concatenate([fix(y.words) for y in c], 1)
            give_slices(t, v.r, "fixed", v.shape, at + no, correction, slots, items)
        close(at, readers, b"")
        readers = [Reader(m) for m in (yield [a + text(b) for a, b in zip(sums, items)])]

    at, checks = p.r0 + 1, [c for c in p.checks if not c.bytes]
    public = b"".join(x.bytes(32) for x in readers); close(at, readers, public)
    for level in range(p.depth):
        readers = [Reader(m) for m in (yield [public] * M)]; at += 1
        public = text([(added(readers, c.r, (2 * c.levels[level] - 2, degree(c.r))), c.r.n) for c in checks if level < len(c.levels)])
        close(at, readers, public)
    readers = [Reader(m) for m in (yield [public] * M)]
    sums = sums_of(readers); close(at + 1, readers, b"")
    readers = [Reader(m) for m in (yield sums)]
    public, sums, _ = list_read(t, list_parts(p, False), readers)
    opened = [c.r.add(np.concatenate([x.values(c.r, (c.r.w, degree(c.r))) for x in readers]), fix(c.zero)) for c in checks]
    slots = text([(slots_of(c.r, y), c.r.n) for c, y in zip(checks, opened)]); close(at + 2, readers, public + slots)
    readers = [Reader(m) for m in (yield [public + s + slots for s in sums])]
    public = text([(added(readers, c.r, degree(c.r)), c.r.n) for c in checks]); close(at + 3, readers, public)
    readers = [Reader(m) for m in (yield [public] * M)]
    public, sums, _ = list_read(t, list_parts(p, True), readers)
    for x in readers: x.end()
    yield [public + s for s in sums]
