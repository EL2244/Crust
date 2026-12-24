"""Programs: calls, refusals, pools, the supply of the check, rows, levels and the digest of the plan
(sections 1, 3, 5, 7 and 8 of specs/large-engine.md)."""
from math import prod
from types import SimpleNamespace as Record
from large_engine_base import *

LANES, WHOLE, EQUAL, S_LANES, S_WHOLE, S_PLAIN, TRACE0, LOW, PLAIN, LEVEL = 0, 1, 2, 3, 4, 5, 6, 7, 300, 301
KINDS = dict(rows=0, plain=1, slots=2, equal=3, same=4, load=5, packed=6, level=7, coordinates=8)
WIDER = {Z17: Z64, Z64: Z104}
def single(shape): return S_LANES <= shape <= TRACE0
def up(a, b): return -(-a // b)
def degree(r): return 11 if r.field else 256  # of the check ring

class Plan:
    def __init__(p, t, groups=False, by_values=False):
        p.t, p.groups, p.by_values, p.vectors, p.places, p.pools = t.check(), groups, by_values, [], [], []
    def new(p, r, count, shape, how, at=1, sliced=False, **more):
        need(count > 0)
        p.vectors.append(v := Record(no=len(p.vectors), r=r, count=count, shape=shape, how=how, at=at, sliced=sliced, hidden=False, **more))
        return v
    def words(p, kind, r, shape, count):  # the next words of the pool of a code
        pool = next((x for x in p.pools if x.code == (kind, r, shape)), None)
        if not pool: p.pools.append(pool := Record(no=len(p.pools), code=(kind, r, shape), count=0, drawn=[]))
        pool.count += count
        return Record(pool=pool, at=np.arange(pool.count - count, pool.count))
    def read(p, vs, shapes=(LANES, EQUAL), count=True):
        need(vs and all(v and not v.hidden and v.r == vs[0].r and (not shapes or v.shape in shapes) for v in vs))
        need(not count or all(v.count == vs[0].count for v in vs))
        return vs[0].r
    def shape(p, r, shape):
        need(shape != LEVEL and not (r.field and shape in (TRACE0, PLAIN)))
        need(not LOW <= shape < PLAIN or r.field and 1 <= shape - LOW <= p.t.k)

    def source(p, r, shape, count, kind="source"):
        p.shape(r, shape); need(r != Z104 or shape == WHOLE)
        w = p.words(kind, r, shape, count)
        w.pool.drawn.append(v := p.new(r, count, shape, (0, w.pool.no), sliced=True, words=w))
        return v
    def given(p, r, shape, count): p.shape(r, shape); need(r != Z104); return p.new(r, count, shape, (1,))
    def chosen(p, r, shape, count, run):
        need(shape in (LANES, EQUAL) and r != Z104 and run > 0 and p.t.k > 1)
        return p.new(r, count, shape, (2, run), sliced=True)
    def derived(p, vs, r, count, shape, how, points): return p.new(r, count, shape, how, max(v.at for v in vs), points=points)
    def sum(p, constant, pairs, inner=False):
        vs = [v for v, _ in pairs]; r = vs[0].r if inner else p.read(vs)
        need(not r.field or max(constant, *(k for _, k in pairs)) < Q)
        def points(x):
            out = r.scale(constant, r.one)[:, None]
            for v, k in pairs: out = r.add(out, r.scale(k, x[v.no]))
            return out
        how = (8, len(pairs), constant, *(n for v, k in pairs for n in (v.no, k)))
        return p.derived(vs, r, vs[0].count, EQUAL if all(v.shape == EQUAL for v in vs) else LANES, how, points)
    def part(p, v, first, count):
        p.read([v], None); need(first + count <= v.count)
        return p.derived([v], v.r, count, v.shape, (7, v.no, first), lambda x: x[v.no][:, first:first + count])
    def join(p, vs):
        r = p.read(vs, None, False); need(all(v.shape == vs[0].shape for v in vs))
        how = (9, len(vs), *(v.no for v in vs))
        return p.derived(vs, r, sum(v.count for v in vs), vs[0].shape, how, lambda x: np.concatenate([x[v.no] for v in vs], 1))
    def pick(p, v, lanes, signs):
        r = p.read([v]); need(all(i < v.count for i in lanes))
        how = (10, v.no, *(2 * i + s for i, s in zip(lanes, signs)))
        return p.derived([v], r, len(lanes), v.shape, how, lambda x: np.where(signs, r.neg(x[v.no][:, lanes]), x[v.no][:, lanes]))
    def cast(p, v):
        p.read([v], (WHOLE, LEVEL)); need(v.r in (Z64, Z104)); r = Z17 if v.r == Z64 else Z64
        return p.derived([v], r, v.count, v.shape, (11, v.no), lambda x: r.take(x[v.no]))

    def form(p, products, linear, star, shapes=(LANES, EQUAL)):
        vs = [v for ab in products for v in ab] + ([linear] if linear else [])
        if not star: return Record(r=p.read(vs, shapes), count=vs[0].count, products=products, linear=linear, star=None, vs=vs)
        period, runs, x, s = star; r = p.read([x, s], count=False)
        need(not vs and period in (128, 256) and runs > 0 and not r.field)
        need(x.count % (period * runs) == 0 and s.count in (period * runs, x.count))
        return Record(r=r, count=x.count // runs, products=[], linear=None, star=star, vs=[x, s])
    def place(p, how, r, form, count, **more):
        at = max([1] + [v.at for v in form.vs]) + 1
        p.places.append(x := Record(no=len(p.places), how=how, r=r, form=form, count=count, at=at, **more))
        return x
    def gate(p, products, linear, star):
        need(not star); form = p.form(products, linear, None); r, c = form.r, form.count
        x = p.place((0, 0), r, form, c, kind="gate", words=p.words("source" if p.by_values else "gate", r, LANES, c))
        x.new = x.kept = p.new(r, c, LANES, (3, x.no), x.at, True)
        return x.new
    def values(p, kind, more, products, linear, star):
        alone = kind in ("load", "level")
        need(not alone or linear and not products and not star)
        form = p.form(products, linear, star, None if alone else (LANES, EQUAL)); r, c, k = form.r, form.count, p.t.k
        need(kind != "load" or linear.shape == (S_PLAIN if r.field else S_LANES))
        need(kind != "level" or linear.shape == S_PLAIN and c % 8 == 0)
        need(kind != "same" or more in (S_PLAIN, EQUAL) and all(v.shape == EQUAL for v in form.vs))
        need(kind not in ("rows", "slots", "packed") or not r.field)
        need(kind != "rows" or c % 4 == 0)
        need(kind != "coordinates" or more in (1, 8) and c % more == 0)
        wide = kind in ("coordinates", "level"); need(not wide or r in WIDER)
        shape, count = dict(rows=(S_LANES, k * c), plain=(S_PLAIN, k * r.lanes * c), slots=(S_LANES, k * c), equal=(EQUAL, k * r.lanes * c),
                            same=(more, c), load=(EQUAL, r.lanes * c), packed=(PLAIN, 4 * c), level=(LEVEL, c // 8),
                            coordinates=(WHOLE, 4 * c // (more or 1)))[kind]
        ring = WIDER[r] if wide else r
        x = p.place((3, KINDS[kind] + (more if kind == "coordinates" else 0)), r, form, c, kind=kind, more=more, words=p.words("source", ring, shape, count))
        x.new = x.kept = p.new(ring, count, shape, (3, x.no), x.at, True)
        if wide: x.kept = p.cast(x.new)
        return x.new
    def lift(p, r, m, count, products, linear, star):
        need(r in WIDER and 1 <= m <= r.n and not star)
        has = bool(products or linear)
        form = p.form(products, linear, None) if has else Record(r=BITS, count=count, products=[], linear=None, star=None, vs=[])
        need(form.r == BITS and form.count == count)
        rho = p.source(r, LANES, count, "lift" if has and not p.by_values else "source")
        x = p.place((1 + has, m), r, form, count, kind="lift", m=m, has=has, rho=rho)
        if not p.by_values: x.zero = p.words("zero", r, LANES, count)
        x.root, x.iota = (p.new(r, count, LANES, (how, x.no), x.at, True) for how in (4, 5))
        x.less = p.sum(0, [(rho, 1), (x.root, 2**64 - 1)], True)
        x.parity = p.derived([x.less], BITS, count, LANES, (6, x.less.no), lambda y: BITS.red(y[x.less.no]))
        rho.hidden = x.root.hidden = True
        return x
    def weigh(p, x, factor): need(factor % 2 ** (x.r.n - x.m) == 0); return x.iota, p.sum(0, [(x.less, factor)])
    def factors(p, x): need(x.m == x.r.n); return x.iota, x.less

    def finish(p):
        need(p.places)
        p.r0, p.checks, own, p.own = max(x.at for x in p.places), [], list(p.vectors), len(p.vectors)
        for r in RINGS:
            mine = [v for v in own if v.r == r]
            if not mine: continue
            masks = r != Z104 and any(x.words.pool.code[1] == r != x.r for x in p.places if x.kind != "lift")
            if r == Z104 or masks and all(x.r != r for x in p.places) and all(v.shape == WHOLE or v.shape == LEVEL and v.sliced for v in mine):
                p.checks.append(Record(r=r, levels=[], bytes=True, by=p.source(r, WHOLE, 32))); continue
            n = degree(r); c = Record(r=r, bytes=False); p.checks.append(c)
            c.x0, c.y0 = p.source(r, WHOLE, n), p.source(r, WHOLE, n)
            levels(c, families(p, r))
            c.masks = [p.source(r, WHOLE, up(2 * b - 2, p.t.k) * n // r.w) for b in c.levels]
            c.beta, c.mu = p.source(r, EQUAL, n), p.source(r, S_WHOLE, n // r.w)
            c.zero, c.by = p.words("zero", r, WHOLE, n), p.source(r, WHOLE, n // r.w)
            c.families = families(p, r)
        p.depth = max(len(c.levels) for c in p.checks)
        p.rounds = p.r0 + p.depth + 5
        out = [p.groups + 2 * p.by_values, len(p.vectors)]
        for v in p.vectors: out += [v.r.no, v.count, v.shape, *v.how]
        for x in p.places:
            f = x.form
            out += [*x.how, len(f.products), *(v.no for ab in f.products for v in ab), f.linear.no + 1 if f.linear else 0]
            out += [*f.star[:2], f.star[2].no, f.star[3].no] if f.star else [0]
        p.digest = H("plan", p.t.bytes() + b"".join(le(n, 8) for n in out))
        return p
    def classes(p, at):  # the classes of a round, each a list of places
        xs = [x for r in RINGS for x in p.places if x.at == at and x.r == r]
        out = [[x for x in xs if x.kind == kind and x.r == r] for kind in ("gate", "lift") for r in RINGS]
        return [c for c in out if c] + [[x] for x in xs if x.kind not in ("gate", "lift")]

def values(t, x, r=None, rows=False):  # the values (v, slot, lane) that a place sends, or that have rows
    r = r or x.r
    slots, lanes = (1, 1) if x.kind == "level" or x.kind == "same" and not rows else (1 if x.kind == "load" else t.k, r.lanes)
    return [(r.lanes * s + b, s, b) for s in range(slots) for b in range(lanes)]
def target(x, v, s, b):  # wire, slot and number of the map, for each lane t of value v
    t, c = np.arange(x.count), x.count; zero = 0 * t
    return dict(gate=(t, s, zero + b), rows=((v * c + t) // 4, 0, t % 4), plain=(v * c + t, 0, zero), slots=(s * c + t, 0, zero + b),
                equal=(v * c + t, 0, zero), same=(t, 0, zero), load=(b * c + t, 0, zero), packed=(b * c + t, s, zero),
                level=(t // 8, 0, t % 8), coordinates=((b * c + t) // (x.how[1] - 8 or 1), s, t % (x.how[1] - 8 or 1)))[x.kind]
def maps(x): return x.r.traces if x.kind in ("coordinates", "level") else x.r.OUT  # the maps that read a mask or a new value

def domain(t, v):  # the rows (value, slot, map) of the domain of a vector, or None
    r, w, k = v.r, v.r.w, 1 if single(v.shape) else t.k
    less = lambda cs: [x for s in range(1, k) for c in cs for x in ((w * s + c, s, r.eye[c]), (w * s + c, 0, r.neg(r.eye[c])))]
    if v.shape == LEVEL: return None if v.sliced or v.how[0] != 11 else less(range(w))
    if not v.sliced or v.shape in (WHOLE, S_WHOLE) or r.field and (v.shape == LANES or single(v.shape)): return None
    if v.shape in (LANES, S_LANES): return [(w * s + c, s, row) for s in range(k) for c, row in enumerate(r.sub(r.eye, r.mm(r.IN, r.OUT)))]
    if v.shape == TRACE0: return [(0, 0, r.trace)]
    if LOW <= v.shape < PLAIN: return [(s, s, r.one) for s in range(v.shape - LOW, k)]
    return [(w * s + c, s, r.eye[c]) for s in range(k) for c in range(1, w)] + (less([0]) if v.shape == EQUAL else [])

def families(p, r):
    """Each family has a count of lanes, products (left, right), linear terms (points, rows) and perhaps a star. Points are maps on x, the points of a holder."""
    out, n, t = [], degree(r), p.t
    def family(count, rows, products=(), linear=(), star=None):
        out.append(Record(count=count, chunk=star[0] if star else n, rows=rows, products=list(products), linear=list(linear), star=star))
    get = lambda v: lambda x: r.take(x[v.no])
    for y in p.places:
        f, rows = y.form, [(v, s, r.OUT[b]) for v, s, b in values(t, y, r, True)]
        products, linear = [(get(a), get(b)) for a, b in f.products], [(get(f.linear), rows)] if f.linear else []
        if y.kind == "lift" and r == y.r:
            k, one = 2 ** (r.n - y.m), r.one[:, None]
            family(y.count, rows, [(lambda x, y=y, k=k: r.scale(-k, x[y.less.no]), lambda x, y=y: r.add(r.add(x[y.root.no], x[y.rho.no]), one))])
            family(y.count, rows, [(lambda x, y=y, k=k: r.scale(k, x[y.iota.no]), lambda x, y=y: r.add(r.scale(2, x[y.root.no]), one))],
                   [(lambda x, y=y, k=k: np.repeat(r.scale(k, one), y.count, 1), rows)])
        elif y.kind == "lift" and r == BITS: family(y.count, rows, products, linear + [(get(y.parity if y.has else y.root), rows)])
        elif y.kind != "lift" and r == y.r:
            if y.kind == "level": rows[0] = linear[0][1][0] = (None, *rows[0][1:])
            theta = r.neg(r.mm(r.dual, maps(y).T.copy()))
            for v, s, b in values(t, y, r, True):
                wire, slot, k = target(y, v, s, b)
                linear.append((lambda x, y=y, wire=wire, k=k, theta=theta: r.mul(theta[:, k], x[y.kept.no][:, wire]), [(rows[v][0], slot, r.trace)]))
            family(y.count, rows, products, linear, f.star)
    for v in p.vectors:
        if v.r == r and (rows := domain(t, v)) is not None: family(v.count, rows, linear=[(get(v), rows)])
    return out

def levels(c, families):
    """Groups, entries of stars, and the blocks of all levels."""
    N = sum(len(f.products) * up(f.count, f.chunk) for f in families)
    stars = sum(f.star[2].count for f in families if f.star)
    c.width = max([0] + [min(f.count, f.chunk) for f in families if f.products])
    b1 = min(8, max(3, N + 1, stars + 1)); length = 1 + up(stars, b1)
    c.stay = 2 if up(N, 8) * c.width > 1024 else 1
    c.R = up(N, b1 if c.stay == 1 else 64)
    c.levels = [b1] if c.stay == 1 else [b1, max(2, up(N, 8 * c.R))]
    length = up(length, prod(c.levels[1:])) + c.R * c.width
    rest = [8] * next(k for k in range(99) if 8 ** k >= length)
    while lower := [i for i, b in enumerate(rest) if b > 2 and prod(rest) // b * (b - 1) >= length]:
        for i in lower:
            if prod(rest) // rest[i] * (rest[i] - 1) >= length: rest[i] -= 1
    c.levels += rest
