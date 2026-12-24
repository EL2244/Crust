"""A refresh of Nunatak on cores (proofs/nunatak-cores-refresh.md): plays with each rule kept and dropped, plays on two other forms of the move, and the terms for quantum queries.

Run:  python3 nunatak_cores_refresh_plays.py   (a few seconds)

Points lie in one prime field, which stands for both fields of the check. The key has two values s1 and three values s2 in [-4, 4], with t = A s1 + s2, and a tag key has one value.
Seeds, pair keys, pads, the sum place, kept places, one level of the check, Open and Verdict run as on the engine. Set-ups, Join and links are ideal.
The adversary's code reads the messages, the keys of the lines that it plays, and what it has read. Each line of output lists one result for each size.
The last part gives base-2 logarithms of the oracle terms of Theorem 1 (c), rounded up, by the functions of falls_quantum_terms.py.
"""
import hashlib
import random
from functools import lru_cache
from itertools import combinations
from math import comb, log2
from pathlib import Path

P = 2 ** 61 - 1


def H(*a): return hashlib.sha256(repr(a).encode()).digest()
def F(*a): return int.from_bytes(H(*a), "little") % P
def inv(a): return pow(a % P, P - 2, P)
@lru_cache(None)
def lags(xs, at):
    out = []
    for i in xs:
        num = den = 1
        for k in xs:
            if k != i: num, den = num * (at - k) % P, den * (i - k) % P
        out.append(num * inv(den) % P)
    return out
def weight(j, panel): return lags(tuple(l + 1 for l in panel), 0)[list(panel).index(j)]
def through(points, at=0): return sum(a * v for a, v in zip(lags(tuple(j + 1 for j in points), at), points.values())) % P
@lru_cache(None)
def phi(U, x):
    out = 1
    for u in U: out = out * (x - u - 1) % P * inv(-u - 1) % P
    return out
def add(lists): return [sum(c) % P for c in zip(*lists)]


class Keys:
    """What one line holds of a set-up or of a run for pair keys."""
    def __init__(s, j, seeds, pairs): s.j, s.seeds, s.pairs = j, seeds, pairs
    def point(s, *label, owner=None): return sum(F(k, label) * phi(U, s.j + 1) for U, k in s.seeds.items() if owner not in U) % P
    def value(s, *label): return sum(F(k, label) for k in s.seeds.values()) % P      # of a source known to this line
    def pad(s, senders, *label): return sum(F(s.pairs[l], label) * (1 if s.j < l else -1) for l in senders if l != s.j) % P
def setup(rng, N, f):
    seeds = {U: rng.randbytes(32) for U in combinations(range(N), f)}; pairs = {p: rng.randbytes(32) for p in combinations(range(N), 2)}
    return [Keys(j, {U: k for U, k in seeds.items() if j not in U}, {l: pairs[min(j, l), max(j, l)] for l in range(N) if l != j}) for j in range(N)]


class Batch:
    """Kept places and the check. A wire is the list of the points of all lines. A row is a triple of wires (a, b, c) with a b = c."""
    def __init__(s, keys, f, wide=None): s.k, s.N, s.f, s.rows, s.g = keys, len(keys), f, [], b""; s.wide = wide or list(range(s.N))
    def terms(s, pairs): return {j: [(weight(j, s.wide) * (a[j] * b[j] - s.k[j].point("mu", s.g, n)) + s.k[j].pad(s.wide, s.g, n)) % P for n, (a, b) in enumerate(pairs)] for j in s.wide}
    def keep(s, pairs, sent=None, rows=True):
        e = add((sent or s.terms(pairs)).values()); out = [[(k.point("mu", s.g, n) + x) % P for k in s.k] for n, x in enumerate(e)]
        s.g = H(s.g, e); s.rows += [(a, b, c) for (a, b), c in zip(pairs, out)] * rows; return out
    def check(s):
        w = [F(s.g, "w", n) for n in range(len(s.rows))]; b = len(w) + 1; lines = range(s.N)
        X = [[u * r[0][j] % P for u, r in zip(w, s.rows)] + [s.k[j].point("x0")] for j in lines]; Y = [[r[1][j] for r in s.rows] + [0] for j in lines]
        Z = [sum(u * r[2][j] for u, r in zip(w, s.rows)) % P for j in lines]
        at = lambda V, z: [sum(a * v for a, v in zip(lags(tuple(range(b)), z), V[j])) % P for j in lines]
        G = s.keep([(at(X, n), at(Y, n)) for n in range(1, 2 * b - 1)], rows=False); G = [[(Z[j] - sum(g[j] for g in G[:b - 1])) % P for j in lines]] + G
        z = F(s.g, "z"); Gz = [sum(a * g[j] for a, g in zip(lags(tuple(range(2 * b - 1)), z), G)) % P for j in lines]; Xz, Yz = at(X, z), at(Y, z)
        narrow = list(range(s.f + 1)); x = sum(weight(j, narrow) * Xz[j] + s.k[j].pad(narrow, "open", s.g) for j in narrow) % P; s.g = H(s.g, x)
        s.d = [[(Xz[j] - x) % P, (x * Yz[j] - Gz[j]) % P] for j in lines]
    def toward(s, j, v): return (weight(j, range(s.N)) * sum(s.k[j].point("b", v, i) * s.d[j][i] for i in range(2)) + s.k[j].pad(range(s.N), "verdict", s.g, v)) % P
    def passes(s, good): return all(sum(s.toward(j, v) for j in range(s.N)) % P == 0 for v in good)


class World:
    def __init__(w, N, f, first=None):
        w.N, w.f, w.rng = N, f, random.Random(10 * N + f); r = w.rng
        w.s1, w.s2 = [r.randint(-4, 3) for _ in range(2)], [r.randint(-4, 4) for _ in range(3)]
        if first is not None: w.s1[0] = first
        w.A = [[r.randrange(P) for _ in range(2)] for _ in range(3)]; w.t = [(x + y) % P for x, y in zip(w.times(w.s1), w.s2)]
        w.old = [list(p) for p in zip(*[w.share(x) for x in w.s1])]; w.new, w.run = setup(r, N, f), setup(r, N, f)
    def times(w, x): return [sum(a * b for a, b in zip(row, x)) % P for row in w.A]
    def share(w, x): c = [w.rng.randrange(P) for _ in range(w.f)]; return [(x + sum(a * pow(j + 1, i + 1, P) for i, a in enumerate(c))) % P for j in range(w.N)]
    def key(w, x): return [v % P for v in x] == [v % P for v in w.s1]
    def give(w, j, O, point, inner=True):
        return [(weight(j, O) * (point[i] - w.new[j].point("r", i)) + inner * w.run[j].pad(O, "inner", i) + w.new[j].pad(O, "sum", i)) % P for i in range(2)]
    def finish(w, D, good, zero=5):
        """Steps 3 to 5 of the program on the reply D, with zero rows on the first lanes."""
        x1 = [[(k.point("r", i) + D[i]) % P for k in w.new] for i in range(2)]
        x = x1 + [list(c) for c in zip(*[[(a - b) % P for a, b in zip(w.t, w.times([x1[0][j], x1[1][j]]))] for j in range(w.N)])]
        b = Batch(w.new, w.f); b.g = H(D); form = [sum(F("slot", i) * x[i][j] for i in range(5)) % P for j in range(w.N)]
        y = b.keep([(a, a) for a in x] + [([k.point("K", v, owner=v) for k in w.new], form) for v in range(w.N)])[:5]; z = b.keep([(a, a) for a in y])
        lin = lambda i, m, c: [(u - m * v + c) % P for u, v in zip(z[i], y[i])]
        p = b.keep([(x[i], lin(i, 5, 4)) for i in range(5)]); b.rows += [(p[i], lin(i, 25, 144), [0] * w.N) for i in range(zero)]; b.check()
        if not b.passes(good): return "refused"
        return "same" if w.key([through({j: x1[i][j] for j in good[:w.f + 1]}) for i in range(2)]) else "shifted"


def honest(N, f, lost=False):
    w = World(N, f); O = list(range(f + 1)) if lost else list(range(N))      # a holder outside O needs no record
    return w.finish(add([w.give(j, O, w.old[j]) for j in O]), list(range(N)))
def no_point(N, f, zero=5):
    """The last f lines hold no old point and give. The first f lines were read before. The adversary takes off all that it knows."""
    w = World(N, f); X, Y = list(range(f)), list(range(N - f, N)); O = [f] + Y
    known = [weight(f, O) * through({**{j: w.old[j][i] for j in X}, -1: 0}, f + 1) % P for i in range(2)]      # line -1 stands at the point 0
    D = add([w.give(j, O, w.old[j] if j == f else [0, 0]) for j in O] + [[-x % P for x in known]])
    return w.finish(D, list(range(N - f)), zero)
def false_points(N, f, mend):
    w = World(N, f); O = list(range(f + 1)); sent = [w.give(j, O, [(x + (99 + j) * (j < f)) % P for x in w.old[j]]) for j in O]
    return w.finish(add(sent + [[-mend * sum((99 + j) * weight(j, O) for j in range(f)) % P] * 2]), list(range(N)))
def shift(N, f, zero, first):
    w = World(N, f, first); O = list(range(f + 1)); return w.finish(add([w.give(j, O, w.old[j]) for j in O] + [[1, 0]]), list(range(N)), zero)
def later_read(N, f, inner, kept):
    """f lines are read before the refresh, and f others after their erasure, one of them a giver."""
    w = World(N, f); O, y = list(range(f - 1, 2 * f)), f; m = w.give(y, O, w.old[y], inner); k = w.new[y]
    got = [((m[i] - k.pad(O, "sum", i) - kept * w.run[y].pad(O, "inner", i)) * inv(weight(y, O)) + k.point("r", i)) % P for i in range(2)]
    return "key" if w.key([through({**{j: w.old[j][i] for j in range(f)}, y: got[i]}) for i in range(2)]) else "nothing"
def old_kem(N, f, new):
    """The reader of f old ML-KEM keys plays these lines in the new set-up, and reads one more holder after the refresh."""
    w = World(N, f); O = list(range(f, 2 * f + 1)); D = add([w.give(j, O, w.old[j]) for j in O]); mine = setup(w.rng, N, f) if new else w.new
    return "key" if w.key([through({j: ((mine if j < f else w.new)[j].point("r", i) + D[i]) % P for j in range(f + 1)}) for i in range(2)]) else "nothing"
def second_list(N, f, one):
    """f lines are read. Then all draw a second list, with a set-up for another key. The line refreshes, record and first list go, and a signer is read."""
    w = World(N, f); first, second = setup(w.rng, N, f), setup(w.rng, N, f); y = f; S = sorted({y} | set(range(N - f, N))); c = [F("c", i) for i in range(2)]
    layer = lambda k: Keys(k.j, k.seeds, {l: H(p, "layer") for l, p in k.pairs.items()})
    k = (first if one else second)[y]; sent = [(weight(y, S) * (k.point("xi", i) + 8 * c[i] * w.old[y][i]) + layer(k).pad(S, "nonce", i)) % P for i in range(2)]
    O = list(range(f + 1)); assert w.finish(add([w.give(j, O, w.old[j]) for j in O]), list(range(N))) == "same"
    k = second[y]; got = [((sent[i] - layer(k).pad(S, "nonce", i)) * inv(weight(y, S)) - k.point("xi", i)) * inv(8 * c[i]) % P for i in range(2)]
    return "key" if w.key([through({**{j: w.old[j][i] for j in range(f)}, y: got[i]}) for i in range(2)]) else "nothing"
def planted(N, f, above_all, empty=False):
    """Each period the adversary controls f other holders, files a record under a high number with its own keys for reports, and lets them go. Reports under these keys are forged at the end."""
    held = [{0: "own"} for _ in range(N)]
    for num, start in enumerate(range(0, N, f), 1):
        for j in range(start, min(start + f, N)): held[j] = {} if empty else {**held[j], 1000: "planted"}
        if above_all and any(h and num <= max(h) for h in held) or sum("own" in h.values() for h in held) <= f: return "stalls"
        held = [{**{m: v for m, v in h.items() if m >= num}, num: "own"} for h in held]
    return "kept" if any("own" in {m: v for m, v in h.items() if m >= max(h)}.values() for h in held) else "lost"


# Two other forms of the move.
def zero_sharing(w):
    r = [[k.point("r", i) for i in range(2)] for k in w.run]; val = [through({j: r[j][i] for j in range(w.f + 1)}) for i in range(2)]
    return [[(a - b) % P for a, b in zip(row, val)] for row in r]
def tag_rows(w, pts): return [([k.point("K", v, i, owner=v) for k in w.new], [p[i] for p in pts]) for v in range(w.N) for i in range(2)]
def outside_panel(N, f):
    """New point = old point + a sharing of zero. Line y has no old point and lies outside the panel that keeps the products of tag keys."""
    w = World(N, f); y = N - 1; z = zero_sharing(w); new = [add([w.old[j], z[j]]) for j in range(y)] + [[0, 0]]
    b = Batch(w.new, f, list(range(2 * f + 1))); sig = b.keep(tag_rows(w, new))[2 * y:]; b.check(); b.d[y][1] = 0
    b.d[y][1] = -sum(b.toward(j, y) for j in range(N)) * inv(weight(y, range(N)) * w.new[y].point("b", y, 1)) % P      # from the honest sum toward y
    if not b.passes(range(y)): return "refused"
    S, K, rows = list(range(y - f, N)), [w.new[y].value("K", y, i) for i in range(2)], []
    for t in range(2):      # attempts with no release: a nonce opens, and the tags toward y leave
        c = [F("c", t, i) for i in range(2)]; val = lambda *l: through({j: w.new[j].point(*l) for j in range(f + 1)})
        theta = sum(K[i] * val("xi", t, i) for i in range(2)) - val("zeta", t)      # the reply of the batch to y
        opened = [sum(weight(j, S) * (w.new[j].point("xi", t, i) + c[i] * new[j][i]) for j in S) for i in range(2)]
        tag = sum(weight(j, S) * (w.new[j].point("zeta", t) + sum(c[i] * sig[i][j] for i in range(2))) for j in S)
        rows.append([K[i] * c[i] * weight(y, S) % P for i in range(2)] + [(tag + theta - sum(a * o for a, o in zip(K, opened))) % P])
    (a, b_, e), (c_, d, g) = rows; det = inv(a * d - b_ * c_); got = [(e * d - b_ * g) * det % P, (a * g - e * c_) * det % P]
    return "key" if w.key([through({**{j: w.old[j][i] for j in range(f)}, y: (got[i] - z[y][i]) % P}) for i in range(2)]) else "stored"
def spoiled(N, f, nz, ne):
    """The same form. nz lines keep false points. ne others send their products, leave the old record, keep the new set-up and are then controlled."""
    w = World(N, f); Z, E = list(range(nz)), list(range(N - ne, N)); rest = list(range(nz, N - ne)); z = zero_sharing(w)
    D = lambda j: 12345 * phi(tuple(rest[:f]), j + 1) % P
    new = [[(a + b + D(j) * (j in Z)) % P for a, b in zip(w.old[j], z[j])] for j in range(N)]
    b = Batch(w.new, f); rows = tag_rows(w, new); sent, bare = b.terms(rows), b.terms(tag_rows(w, [[0, 0]] * N))
    for y in E: new[y] = [((sent[y][i] - bare[y][i]) * inv(weight(y, range(N)) * rows[i][0][y]) + D(y)) % P for i in range(2)]      # from its recorded term
    b.keep(tag_rows(w, new)); b.check()
    if not b.passes(Z + rest): return "refused"
    return "same" if w.key([through({j: new[j][i] for j in (Z + rest)[:f + 1]}) for i in range(2)]) else "shifted"
def old_tags(N, f):
    """The opening is tested by the old tag key of an honest v. The last f lines hold no old point, and the first f were read before."""
    w = World(N, f); X, O = list(range(f)), [f] + list(range(N - f, N)); K = [w.rng.randrange(P) for _ in range(2)]; sig = [w.share(k * s % P) for k, s in zip(K, w.s1)]
    left = lambda pts: weight(f, O) * (pts[f] - through({**{j: pts[j] for j in X}, -1: 0}, f + 1)) % P      # the honest term, less what the reads fix
    x = [left([p[i] for p in w.old]) for i in range(2)]
    if sum(k * a for k, a in zip(K, x)) % P != sum(left(s) for s in sig) % P: return "refused"
    return "same" if w.key(x) else "scaled"


def terms(N, f, tries, exact, named=False, priced=False, Q=128, D=64):
    """Static and adaptive oracle terms after some tries on one line, one set-up in each class, labels of the specification."""
    g = {"__file__": str(Path(__file__).resolve().parent / "falls_quantum_terms.py")}
    exec(Path(g["__file__"]).read_text().split('\nprint("1. Controls')[0], g)
    plus, root, n, DEL = g["add"], g["root"], g["n"], g["DEL"]
    cells, recs = (2 * tries + 1) * N * (N - 1), tries + 1      # each holder may draw a one-time key, and N - 1 others may encapsulate to it
    nct, s, th, u, cl = log2(cells), plus(Q, n), g["theta"](Q, D, n), (D + Q) / 2 - 128, g["col"](Q, D, n)
    x0, e0 = plus(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2), plus(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    rest = plus(log2((5 + N * recs if exact else 5) + 2 * named) + th - 256, cl, plus(log2(5) + n, 2 * nct) - 256)
    xk = -1e9 if named else plus(2 + u, 1.5 + nct + s / 2 - 128)
    static = plus(g["luck"]([g["QT"].CALL["cores"], g["QT"].TREE], g["W"], g["NU"], Q, D, n, g["NS"]), root(x0, plus(e0, nct + 2 + 2 * u if priced else -1e9, root(xk, rest))))
    return static, g["signer"]("plain" if exact else "Nunatak", N, f, Q, D, priced=priced, named=named, R=nct - log2(N * (N - 1)), keys=log2(recs), spec=True)[2], g["up"]


def line(name, want, runs): print("%-5s %s: %s" % ("ok" if runs == [want] * len(runs) else "FAIL", name, ", ".join(runs)))


if __name__ == "__main__":
    sizes = ((3, 1), (5, 2), (7, 2))
    each = lambda fn, *a, **k: [fn(N, f, *a, **k) for N, f in sizes]
    print("sizes (N, f):", *sizes)
    line("an honest refresh, all give", "same", each(honest))
    line("f + 1 give, and the others hold no record", "same", each(honest, True))
    line("f givers hold no old point, beside f earlier reads", "refused", each(no_point))
    line("the same with no zero row", "shifted", each(no_point, 0))
    line("f givers keep false points", "refused", each(false_points, 0))
    line("the same, and the coordinator takes the error off", "same", each(false_points, 1))
    line("the reply is off by one", "refused", each(shift, 5, 0))
    line("the same with zero rows on x1 only, if the value is under 4", "shifted", each(shift, 2, 0))
    line("the same, if the value is 4, so the verdict shows it", "refused", each(shift, 2, 4))
    line("a giver is read after its erasure", "nothing", each(later_read, True, False))
    line("the same with no inner pad", "key", each(later_read, False, False))
    line("the same, if the givers' run stays after the send", "key", each(later_read, True, True))
    line("f old ML-KEM keys, and one read after the refresh", "nothing", each(old_kem, True))
    line("the same, if the new set-up runs on these keys", "key", each(old_kem, False))
    line("a record signs on its one set-up, and a second list stays after the refresh", "nothing", each(second_list, True))
    line("the same, if it signs on the set-up of the second list", "key", each(second_list, False))
    line("a planted record under a high number", "stalls", each(planted, True))
    line("the same, if callers empty the line at each released machine", "kept", each(planted, True, True))
    line("the same, if they do not and a new number need not lie above it", "lost", each(planted, False))
    line("a sharing of zero: a line with no old point outside the panel, at (4, 1), (6, 2), (7, 2)", "key", [outside_panel(N, f) for N, f in ((4, 1), (6, 2), (7, 2))])
    line("a sharing of zero: false points beside holders that left, at (3, 1), (5, 2), (6, 2)", "shifted", [spoiled(*c) for c in ((3, 1, 1, 1), (5, 2, 1, 2), (6, 2, 2, 2))])
    line("an opening under old tags: f givers hold no old point", "scaled", each(old_tags))
    print("sets of f + 1 givers among 2f + 1, at f = 2 and 8:", comb(5, 3), comb(17, 9))
    print("quantum queries, 2^128 in depth 2^64, 8 among 25 | tries | coarse: static, adaptive; with option 1 | exact: the same")
    for tries in (0, 120, 3650, 36525):
        cell = lambda e: "; ".join("%s %s" % (up(a), up(b)) for a, b, up in (terms(25, 8, tries, e), terms(25, 8, tries, e, True)))
        print("   %d | %s | %s" % (tries, cell(False), cell(True)))
    print("   the adaptive terms reach -33 at 2^%.1f tries" % next(k / 10 for k in range(100, 300) if terms(25, 8, 2 ** (k / 10), False)[1] >= -33))
    print("the same with each advantage against ML-KEM priced as a search for 32 bytes | tries | cells, failures | coarse | exact")
    for tries in (0, 120, 3650):
        cell = lambda e: "; ".join("%s %s" % (up(a), up(b)) for a, b, up in (terms(25, 8, tries, e, False, True), terms(25, 8, tries, e, True, True)))
        print("   %d | %.1f %.1f | %s | %s" % (tries, log2((2 * tries + 1) * 600), log2((2 * tries + 1) * 600) - 174.8, cell(False), cell(True)))
    first = lambda e, named, i, step: next(k for k in range(step, 2 ** 20, step) if terms(25, 8, k, e, named, True)[i] >= -33)
    print("   tries at which they reach -33, coarse and exact: adaptive %d, %d; with option 1 %d, %d; static 2^%.1f, 2^%.1f" % (*[first(e, nm, 1, 10) for nm in (False, True) for e in (False, True)], *[log2(first(e, False, 0, 5000)) for e in (False, True)]))
    a, b, _ = terms(25, 8, 0, False); line("control: with no try, within 0.15 of -54.7 and -49.3 in Table 1 of seed-engine-falls-quantum.md", "near", ["near" if abs(a + 54.7) < 0.15 and abs(b + 49.3) < 0.15 else "far"])
