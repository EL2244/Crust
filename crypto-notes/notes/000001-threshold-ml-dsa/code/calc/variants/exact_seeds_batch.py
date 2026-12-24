"""A batch of the exact signer on seeds (proofs/yedoma.md, section 3) on real points, at full size, among three holders with one corrupt.

Run: python3 exact_seeds_batch.py        (a few minutes)
Name, Join, inputs, all gates, ties modulo q and p in one link, folds and Verdict run on the engine. The key is dealt. Its outputs then sign on real points.
"""
import sys

from _exact_group import *
from _seed_engine import TABLES

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


class Node:
    def __init__(s, i, c): s.i, s.c = i, c
    def __invert__(s): return ("not", s)
    def __and__(s, o): return s if o is None else s.c.node("public", s.i, o[1].i)      # a wire times one less a reply


class Tape(X.Circuit):
    """Records a circuit: sums, places with their rounds, and inputs."""
    def __init__(s): super().__init__(1); s.all, s.ops, s.n = None, [], 0
    def node(s, *op): s.ops.append(op); s.n += 1; return Node(s.n - 1, s)
    def inputs(s, k): return [(s.node("in"), 0) for _ in range(k)]
    def xor(s, *ws):
        live, flip = [w for w in ws if w[0] not in ("0", "1")], sum(w[0] == "1" for w in ws) & 1
        if not live: return X.ONE if flip else X.ZERO
        return live[0] if len(live) == 1 and not flip else (s.node("sum", [w[0].i for w in live], flip), max(w[1] for w in live))
    def place(s, pairs, lin=(), kind="kept"):
        lin, keep = list(lin), []
        for a, b in pairs:
            if a[0] == "0" or b[0] == "0": continue
            if a[0] == "1" or b[0] == "1": lin.append(b if a[0] == "1" else a)
            else: keep.append((a, b))
        w = s.xor(*lin)
        if not keep and kind == "kept": return w
        r = max([w[1]] + [x[1] for t in keep for x in t]) + 1
        return s.node("place", kind, r, [a[0].i for a, _ in keep], [b[0].i for _, b in keep], w[0]), r

    def play(t, s, name, ins, outs, first=None):
        """Runs the tape at one party. Row i of ins holds its points of input i, one column for each case.
        A case is dropped as soon as all wires of 'first' have opened as zero, and a last output then lists the cases that are left."""
        val, reply, ready, todo = np.zeros((t.n, ins.shape[1]), np.uint8), {}, np.zeros(t.n, bool), {}
        cases, due = np.arange(ins.shape[1]), [w[0].i for w in first or ()]
        at = [i for i, o in enumerate(t.ops) if o[0] == "in"]; val[at], ready[at] = ins, True
        for i, o in enumerate(t.ops):
            if o[0] == "place": todo.setdefault(o[2], {}).setdefault((o[1], len(o[3])), []).append(i)
        wait = [i for i, o in enumerate(t.ops) if o[0] in ("sum", "public")]
        def sums():
            left = []
            for i in wait:
                o = t.ops[i]
                if o[0] == "sum" and ready[o[1]].all(): val[i], ready[i] = np.bitwise_xor.reduce(val[o[1]]) ^ o[2], True
                elif o[0] == "public" and ready[o[1]] and o[2] in reply: val[i], ready[i] = val[o[1]] * (1 ^ reply[o[2]]), True
                else: left.append(i)
            wait[:] = left
        get = lambda w: val[w.i] if isinstance(w, Node) else np.full(len(cases), int(w), np.uint8)
        for r in range(1, max(todo) + 1):
            sums(); box = []
            for (kind, k), ids in todo.get(r, {}).items():
                L, R = (np.array([t.ops[i][c] for i in ids], int).reshape(len(ids), k) for c in (3, 4))
                box.append((ids, kind, s.gate(kind, B, (name, r, kind, k), [(val[L[:, x]].ravel(), val[R[:, x]].ravel()) for x in range(k)], np.concatenate([get(t.ops[i][5]) for i in ids]))))
            yield
            for ids, kind, b in box:
                val[ids], ready[ids] = b.v.reshape(len(ids), -1), True
                if kind == "open": reply |= dict(zip(ids, b.e.reshape(len(ids), -1)))
            if due and all(i in reply for i in due):
                on = np.any([reply[i] for i in due], 0); val, reply, cases, due = val[:, on], {i: e[on] for i, e in reply.items()}, cases[on], []
        sums()
        return [np.array([reply.get(w[0].i, val[w[0].i]) if isinstance(w[0], Node) else get(w[0]) for w in o]) for o in outs] + [cases] * (first is not None)


def tape(widths, make):
    c = Tape(); return c, make(c, *[c.inputs(w) for w in widths])
two = lambda c, a, b, top, extra=None, raw=False: (lambda x: x if raw else x[0])(X.lines(c, X.leaders(1), [a, b], top, extra and [extra], None, raw)[0])
NONCE = tape((23, 23), lambda c, a, b: (lambda U, h, near, k0: (U[:9] + [U[19]], h, [near], k0))(*X.nonce_first(c, two(c, a, b, 2**23 - 1, raw=True))))
ROUND = tape((23, 23), lambda c, a, b: (lambda w1, near, pay: (w1, [near], pay))(*X.rounding(c, two(c, a, b, 2**23 - 1), True)))
DIGIT = {k: tape((10, 10), lambda c, a, b: X.digit(c, two(c, a, b, 1023), k)) for k in (4, 5, 6)}
top_four = lambda s, k: () if "top four first" in s.drop else DIGIT[k][1][1][-4:]
def stray(opened, k):
    """From the replies to the openings of digits of k < 6 bits, in order of rounds: how many bits opened on lines whose top four digits are zero."""
    top = np.concatenate(opened[:-1]).reshape(4, -1)
    return len(opened[-1]) - (6 - k) * int(top.any(0).sum())
nobody = lambda out, honest: all(out[j] == "Verdict" for j in honest)      # each honest party has run to its own Verdict and failed it
def sorting(kind):
    n, J, b0, b1 = SLOTS[kind]; lay, w = X.sort_counts(n, J), 11 if kind == "w" else 10
    def make(c, near, pay):
        ok, sl = X.sort(c, near, [pay[w * i:w * i + w] for i in range(n)], J, lay["g"], list(lay["fan"]), lay["caps"], lay["late"])
        return [[ok]] + [[x[0], ok] + x[2] for x in sl] + [x[1] for x in sl]
    return tape((n, n * w), make)
def masking(kind):
    def make(c, a, b, x):
        low, side, b4 = x[2:11], x[-1], x[11] if kind == "w" else X.ZERO
        root, lone = X.trim(c, x[0], low, side, b4, x[1])
        return ([lone],) + X.tables(c, X.fold(c, two(c, a, b, 1023, [(low + [c.no(side)], 1023)] + [([c.no(b4)], 1)] * (kind == "w")), 10, 11), root)
    return tape((10, 10, 13 if kind == "w" else 12), make)
SORT, MASK = {k: sorting(k) for k in SLOTS}, {k: masking(k) for k in SLOTS}
MOD = ((P, Q, NR, GAMMA, larger, 43), (N_, p, 20, [1 << i for i in range(10)], lambda x: x, 31))


def link(s, d):
    """The engine's link for one dealer, with sums modulo q and sums modulo p in one tree. Ties are (ring, name, wire, number)."""
    part = []
    for ring, m, k, w, enc, _ in MOD:
        nu = s.know(ring, "src", ("nu", m), k, d); part.append(Box(nu=nu, point=s.draw(ring, "src", ("nu", m), k, d), N=s.number(("link", m, "N"), d, k, lambda nu=nu, enc=enc: enc(nu), w)))
    yield
    while not s.log.get("ties"): yield
    coin = s.opened(1)
    yield
    read = lambda x: sum(w * b.astype(np.int64) for w, b in zip(x.w, x.x.reshape(len(x.w), -1)))
    for D, (ring, m, k, w, enc, wide) in zip(part, MOD):
        D.total, D.sets = D.point, []
        for r, name, wire, num in s.ties:
            if r is ring:
                lam = values(ring, k * len(wire), None, "coin", s.rid, 1, coin.e, name).reshape(k, -1)
                D.total = (D.total - (lam * wire % m).sum(1)) % m; D.sets.append((num, lam))
        if s.j == d:
            Z_ = [sum(int((c[t] * (read(x) & 4095)).sum()) + (int((c[t] * (read(x) >> 12)).sum()) << 12) for x, c in D.sets) for t in range(k)]
            D.own = np.array([(z - int(n)) % m for z, n in zip(Z_, D.nu)]); D.gap = [z - int(e) - int(n) for z, e, n in zip(Z_, D.own, read(D.N))]
        D.e = s.note(ring, ("link", m, "e"), d, k, lambda D=D: D.own)
        D.k = s.number(("link", m, "k"), d, k, lambda D=D, m=m: np.array([g // m + 1 for g in D.gap]), [m << i for i in range(wide)])
    yield
    coin = s.opened(2)
    yield
    T, g, y = Box(sets=[]), s.g, 0
    for D, (ring, m, k, *_) in zip(part, MOD):
        chi = [int.from_bytes(H("coin", s.rid, 2, coin.e, m, t, size=40), "little") % ORDER for t in range(k)]
        T.sets += [(x, sum(a * c[t].astype(object) for t, a in enumerate(chi))) for x, c in D.sets] + [(x, np.array([-c for c in chi], object)) for x in (D.N, D.k)]
        y += sum(c * (int(e) - m) for c, e in zip(chi, D.e.e)); D.total = (D.total + D.e.e) % m
    T.coef, T.root = leaves(H(s.rid, g, d), T.sets, y, ORDER); T.d = (len(T.coef) - 1).bit_length()
    T.m = s.input(K, ("link", d, "m"), d, T.d * (T.d + 1), lambda mask: s.prove(T, s.tree_coins(g, d), mask))
    yield
    c, r, at, coins, rows = T.root, [], 0, s.tree_coins(g, d), []
    for k in range(T.d):
        point = []
        for i in range(k + 1):
            a, b, z = T.m.v[at:at + 1], T.m.v[at + 1:at + 2], coins(T.m.e[at:at + 2]); at += 2
            if i == k: rows.append((a, b, c))
            c = a ^ kmul(z, a ^ b) if i == k else c ^ kmul(r[i], a ^ b) ^ kmul(z, a ^ kmul(z, b)); point.append(z)
        r = point
    s.row("tree", K, ("link", "AB"), [tuple(np.concatenate([x[i] for x in rows]) for i in (0, 1))], np.concatenate([x[2] for x in rows]))
    s.row("last", K, ("link", "last"), [], c ^ ONE ^ K.total(ksc(np.concatenate([x.v for x, _ in T.sets]), weighted(H(s.rid, g, d, T.m.e), T.coef, r))))
    s.tie = np.concatenate([part[0].total, [0] * (11 - NR)])[None]
    if "ties modulo p" not in s.drop: s.row("tie", W_, "tie", [], np.concatenate([part[1].total, [0] * (DEG - 20)])[None])


def program(A, count):
    def prog(s):
        d = s.prep[-1]; V = (d,); J = {k: count * SLOTS[k][1] for k in SLOTS}
        def dealt(ring, name, n, sign=1):      # the leader's residue, its bits and its tie
            own, w = s.know(ring, "src", name, n, d), 23 if ring is P else 10
            num = s.number(name, d, n, lambda: s.do(name[0], sign * own % ring.mod), [1 << i for i in range(w)]); wire = s.draw(ring, "src", name, n, d)
            s.ties.append((ring, name, sign * wire % ring.mod, num))
            zero = lambda: s.piece(V, ring, "src", (name, 0), n)
            last = lambda add, plus=0: s.of_set(B, V, lambda: bits((sign * zero() + add) % ring.mod + plus, w).ravel(), w * n).reshape(w, n)
            return Box(sum=ring.add(wire, s.of_set(ring, V, zero, n)), both=lambda *a: np.concatenate([num.v.reshape(w, n), last(*a)]))
        n = int(count * 1280 / 0.876 * 1.04) + 100; need = {6: J["w"], 5: J["w"] + 2 * J["K"] + J["F"], 4: J["F"]}
        ny, nx, dig = dealt(P, ("y",), n), dealt(P, ("x",), count * 1536), {k: dealt(N_, ("digit", k), s.req["fix"].get(k, int(v * 1.12) + 20)) for k, v in need.items()}
        mask = {k: dealt(N_, ("mask", k), J[k], -1) for k in SLOTS}
        m1 = Box(w=[1 << i for i in range(BITS)], n=1536, p=d, x=s.know(B, "src", "m", BITS * 1536, d), v=s.draw(B, "src", "m", BITS * 1536, d)); mu = s.draw(P, "src", "mu", 1536)

        def digit(k):
            low, h, line = yield from DIGIT[k][0].play(s, ("digit", k), dig[k].both(0), DIGIT[k][1], top_four(s, k))
            h = word(h); keep = np.nonzero(h >> 6 - k)[0][:need[k]]; pw = [N_.zero(len(keep)) + 1, (dig[k].sum[line] + 3 - (h << k))[keep] % p]
            while len(pw) < 2**k:
                new = [s.gate("kept", N_, ("power", k, i), [(pw[len(pw) - 1], pw[i - len(pw) + 1])], N_.zero(len(keep))) for i in range(len(pw), min(2 * len(pw) - 1, 2**k))]
                yield
                pw += [x.v for x in new]
            short = (0, need[k] - len(keep))      # the last slots lack a digit if the pool is short
            return np.pad(low[:, keep], ((0, 0), short)), np.pad(np.array(pw).T @ LAGRANGE[k] % p, (short, (0, 0))), np.arange(need[k]) < len(keep)

        def gate():
            yield from [None] * 2
            S = s.sum("gate", 1536, s.prep[-2:], lambda j: word(m1.x.reshape(BITS, -1)) if j == d else 0, -mu % Q, Q, lambda x: x, Q, lambda msgs: sum(msgs) % Q)
            yield
            s.ties.append((P, "gate", (mu + S.e) % Q, m1)); s.log["ties"] = True
            return (mu + S.e + s.of_set(P, V, lambda: word(s.piece(V, B, "src", "m0", BITS * 1536).reshape(BITS, -1)), 1536)) % Q

        def part(kind, near, pay):      # near: places by attempts
            o = yield from SORT[kind][0].play(s, ("sort", kind), np.concatenate([near, pay]), SORT[kind][1]); k = SLOTS[kind][1]
            x, place = np.array(o[1:k + 1]).transpose(1, 2, 0).reshape(-1, J[kind]), np.array(o[k + 1:]).transpose(1, 2, 0).reshape(-1, J[kind])
            lam, lo, hi = yield from MASK[kind][0].play(s, ("mask", kind), np.concatenate([mask[kind].both(-516 if kind == "w" else -514), x]), MASK[kind][1])
            lam = lam[0].copy(); lam[::k] ^= 1 ^ o[0][0]
            return Box(lam=lam, A=hi.T, B=lo.T, zeta=mask[kind].sum, place=place)

        def main():
            pay, h, near = yield from NONCE[0].play(s, "nonce", ny.both(0), NONCE[1][:3])
            h = word(h); keep = np.nonzero(h)[0][:count * 1280].reshape(count, 1280); y = ((ny.sum + NONCE[1][3] - (h << 20) - G1 + 1) % Q)[keep].reshape(count, 5, 256)
            lay = lambda a, at: a[:, at].transpose(2, 0, 1).reshape(-1, count)
            def low():
                D = s.gate("open", P, "D", [], (((Q - 1) // 2 - 16 * intt(mat(A, ntt(y)))).ravel() - nx.sum) % Q)
                yield
                w1, nr, pw = yield from ROUND[0].play(s, "round", nx.both(D.e, 8191), ROUND[1]); at = np.arange(count * 1536).reshape(count, -1)
                return w1.reshape(4, count, -1), (yield from part("w", lay(nr, at), lay(pw, at)))
            (w1, w), K_, F_ = yield from par(low(), part("K", lay(near, keep[:, :768]), lay(pay, keep[:, :768])), part("F", lay(near, keep[:, 768:]), lay(pay, keep[:, 768:])))
            return y, w1, dict(w=w, K=K_, F=F_)

        def rest():
            yield
            (y, w1, S), m, *dg = yield from par(main(), gate(), digit(4), digit(5), digit(6))
            dg, used, link_, whole = dict(zip((4, 5, 6), dg)), dict.fromkeys(need, 0), [], np.ones(count, bool)
            for k, (n_, _, b0, b1) in SLOTS.items():
                have = dg[b0][2][used[b0]:][:J[k]] & dg[b1][2][used[b1] + J[k] * (b0 == b1):][:J[k]]; whole &= have.reshape(count, -1).all(1)      # both digits of a slot
                have = have | ("no digit, no opening" in s.drop)
                for name, b, rows in (("b", b0, slice(0, b0)), ("a", b1, slice(b0, b0 + b1))):
                    at = slice(used[b], used[b] + J[k]); used[b] += J[k]; pl = np.concatenate([S[k].place[rows], np.zeros((b - len(S[k].place[rows]), J[k]), np.uint8)])
                    link_.append((k, name, b, dg[b][1][at], s.gate("open", B, ("theta", k, name), [], ((pl ^ dg[b][0][:, at]) * have).ravel()), n_ >> b0 if name == "a" else 2**b))
            yield
            for k, name, b, hot, th, wide in link_: setattr(S[k], name, np.take_along_axis(hot, np.arange(2**b) ^ word(th.e.reshape(b, -1))[:, None], 1)[:, :wide])
            return dict(y=y, w1=w1, S=S, m=m, whole=whole)
        return (yield from par(rest(), link(s, d)))[0]
    return prog


def prepare(g, count, **more):
    out, party = run(g.keys, g.keys.request(g.all), program(g.pub.A, count), **more)
    if any(isinstance(o, str) for o in out.values()): return out, None, None
    rid, names = out[1].digest, []
    cut = lambda S, i, k: Box(**{a: getattr(S, a)[i * k:i * k + k] for a in ("a", "b", "zeta", "lam", "A", "B")})
    y = centre(value(P, {j: out[j].y.ravel() for j in g.all}, g.all[:2])).reshape(count, 5, 256)
    for i in map(int, np.nonzero(out[1].whole)[0]):      # an attempt with a slot that lacks a digit gives no output
        names.append((rid, "attempt", i)); g.true[names[-1]] = Box(y=y[i])
        for j, o in out.items():
            g.keys.mem[j] |= {(rid, "K", i): Box(y=o.y[i, :3], slots=cut(o.S["K"], i, 17), state="bound", att=names[-1]), (rid, "gate"): Box(m=o.m, state="free"),
                              names[-1]: Box(y=o.y[i, 3:], w=cut(o.S["w"], i, 26), F=cut(o.S["F"], i, 15), w1=o.w1[:, i].ravel(), K=(rid, "K", i), state="ready")}
    return names, (rid, "gate"), party[1]


g = Group(3, 1, 7); ends, END = [], {"mark w": "low", "mark KF": "z", "count": "hints"}
g.keys.request(g.all)      # the second name gives a nonce that can pass
def note(seen):
    def move(stage, sent, reply, party):
        for k, e in reply[1].items() if isinstance(stage, int) else ():
            if k[0] in (("digit", 4), ("digit", 5)) and k[2] == "open": seen.setdefault(k[0][1], []).append(e)
    return move
seen = {}; atts, gate, one = prepare(g, 3, move=note(seen)); last = next(a for a in atts if g.find(a, "sign"))
for a in [a for a in atts if a != last] + [last]:      # the batch has one gate, which the release spends
    m = g.find(a, "sign") if a == last else g.find(a, "z") or g.find(a, "low"); o, ref = g.run(a, gate, m)[0][2], g.stock(a, m)
    ends.append((ref.why, END.get(o, o) == ref.why if isinstance(o, str) else g.signature(o) == ref.sig and g.verify(ref.sig, m)))
say("a batch of three attempts and a gate", all(x[1] for x in ends), f"{one.r + 3} rounds with salt, Join and Verdict, {sum(len(r[3]) for r in one.rows)} rows; the runs end as the standard's passes, {[x[0] for x in ends]}, and OpenSSL accepts the signature")
def flip(prefix):
    def move(stage, sent, reply, party):
        for v in reply.values() if isinstance(stage, int) else ():
            for k in v:
                if k[:len(prefix)] == prefix: v[k][0] ^= 1
    return move
def outcome(**more):
    out, _, party = prepare(g, 1, **more)
    return out if party is None else dict.fromkeys(g.all, "pass")
every = lambda out: set(out.values()) == {"pass"}
carry = flip(("round", 9))
say("a false carry in the rounding", nobody(outcome(move=carry), g.all) and every(outcome(move=carry, drop=(("row", "kept", "B"),))), "each party fails its Verdict, and all pass if kept places are left out of the check (control)")
lie = {3: {"mask": lambda x: (x + 1) % p}}
say("a leader enters false bits modulo p", nobody(outcome(cheat=lie), (1, 2)) and every(outcome(cheat=lie, drop=("ties modulo p",))), "each honest party fails its Verdict, and all pass if the ties modulo p are left out (control)")
loose = {}
def spoil(stage, sent, reply, party):      # only party 2 gets a false reply at Verdict
    note(loose)(stage, sent, reply, party)
    if stage == "verdict": reply[2][K] = reply[2][K] ^ ONE
out = outcome(cheat=lie, drop=("ties modulo p", "top four first"), move=spoil)
say("  control", out[2] == "Verdict" and not isinstance(out[1], str) and not nobody(out, (1, 2)), "if the lie gets past one honest party and the other stops, the test above fails")
bare = [sum(stray(e, k) for k, e in x.items()) for x in (seen, loose)]
say("the top four digits first", len(seen) == len(loose) == 2 and bare[0] == 0 < bare[1], f"{bare[0]} lower digits open on dropped lines, and {bare[1]} in a batch of one attempt without the rule (control)")
def lacking(drop):
    """The pools of digits of six and of five bits are cut to 26 lines, in place of a run of drops, so that each slot of w of the second attempt lacks both.
    Gives the places that open there, the near places of this part, from the points of its nonce, and the number of attempts with output."""
    got = {}
    def look(stage, sent, reply, party): got.update((k[2], e) for k, e in (reply[1].items() if isinstance(stage, int) else ()) if k[:2] == ("theta", "w"))
    req = g.keys.request(g.all); req["fix"] |= {6: 26, 5: 26}; out, _ = run(g.keys, req, program(g.pub.A, 2), move=look, drop=drop)
    y = centre(value(P, {j: out[j].y.ravel() for j in g.all}, g.all[:2])).reshape(2, 5, 256)[1]; kappa = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q >> 4
    return (64 * word(got["a"].reshape(5, -1)) + word(got["b"].reshape(6, -1)))[26:], np.nonzero((kappa < 512) | (kappa >= G - 512))[0], out[1].whole.sum()
(kept, was, x), (shown, near, y) = lacking(()), lacking(("no digit, no opening",))
say("a slot that lacks a digit opens nothing", was.any() and not kept.any() and near.any() and list(shown) == list(near) + [0] * (26 - len(near)) and x == y == 0,
    f"on pools cut short, zeros open at such slots of a part with {len(was)} near places; without the rule all {len(near)} near places of the part open, in order; these attempts give no output")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
