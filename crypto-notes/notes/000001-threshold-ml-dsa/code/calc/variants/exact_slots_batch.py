"""A packed batch of Yedoma (proofs/exact-on-slots.md, section 3) on real points, at full size, among four holders on two slots.

Run: python3 exact_slots_batch.py        (about three minutes)
All kept and open places go in bundles. The bits of K lie in another slot than its residues, digits have their residues in the slot of their test slot,
the digits of w1 get a second form, and ties and the last claim of the link have parts. The key and the keys for covers are dealt. The outputs then sign on real points.
"""
import sys
from pathlib import Path

from _exact_slots_group import *

text = (Path(__file__).resolve().parent / "exact_seeds_batch.py").read_text().split("def link(")[0].replace("X.rounding", "rounding")
a, b = text.index("        wait = ["), text.index("        get = lambda")      # sums are taken by the round after which they stand
exec(text[:a] + '''        if not hasattr(t, "when"):
            t.when, at = {}, np.zeros(t.n, int)
            for i, o in enumerate(t.ops):
                at[i] = o[2] if o[0] == "place" else 0 if o[0] == "in" else at[o[1]].max() if o[0] == "sum" else max(at[o[1]], at[o[2]])
                if o[0] in ("sum", "public"): t.when.setdefault(at[i], []).append((i, o))
        rounds = iter(range(t.n))
        def sums():
            for i, o in t.when.get(next(rounds), ()): val[i] = np.bitwise_xor.reduce(val[o[1]]) ^ o[2] if o[0] == "sum" else val[o[1]] * (1 ^ reply[o[2]])
''' + text[b:])
turn = lambda n: np.arange(n) % 2


class At:
    """A party at work in one slot, or in one slot for each lane."""
    def __init__(a, s, slot, tag): a.s, a.slot, a.tag, a.digits = s, slot, tag, []
    def gate(a, kind, ring, name, prods, lin):
        parts = [piece(t, i, [(x[i], y[i]) for x, y in prods], lin[i]) for t, i in lanes(a.slot, len(lin))]
        box = a.s.put("open" if kind == "open" else "kept", ring, (name, a.tag), len(lin), parts, also=turn(len(lin)) if kind == "digit" else None)
        a.digits += [box] * (kind == "digit")
        return box


def link(s, d):
    """One tree for sums modulo q and modulo p. Ties are (ring, name, wire, slot, number)."""
    part, opened = [], lambda i: s.put("open", K, ("coin", i), 1, linear(0, s.draw(K, "src", ("coin", i), 1)), s.prep[:s.f + 1])
    def number(*a): s.cur = 0; return s.number(*a)
    for ring, m, k, w, enc, _ in MOD:
        nu = s.know(ring, "src", ("nu", m), k, d); part.append(Box(nu=nu, total={0: s.draw(ring, "src", ("nu", m), k, d)}, N=number(("link", m, "N"), d, k, lambda nu=nu, enc=enc: enc(nu), w)))
    yield
    while not s.log.get("ties"): yield
    coin = opened(1)
    yield
    read = lambda x: sum(w * b.astype(np.int64) for w, b in zip(x.w, x.x.reshape(len(x.w), -1)))
    for D, (ring, m, k, w, enc, wide) in zip(part, MOD):
        D.sets = []
        for r, name, wire, slot, num in s.ties:
            if r is ring:
                lam = values(ring, k * len(wire), None, "coin", s.rid, 1, coin.e, name).reshape(k, -1); D.sets.append((num, lam))
                for t, i in lanes(slot, len(wire)): D.total[t] = (D.total.get(t, 0) - (lam[:, i] * wire[i] % m).sum(1)) % m
        if s.j == d:
            Z_ = [sum(int((c[t] * (read(x) & 4095)).sum()) + (int((c[t] * (read(x) >> 12)).sum()) << 12) for x, c in D.sets) for t in range(k)]
            D.own = np.array([(z - int(n)) % m for z, n in zip(Z_, D.nu)]); D.gap = [z - int(e) - int(n) for z, e, n in zip(Z_, D.own, read(D.N))]
        D.e = s.note(ring, ("link", m, "e"), d, k, lambda D=D: D.own)
        D.k = number(("link", m, "k"), d, k, lambda D=D, m=m: np.array([g // m + 1 for g in D.gap]), [m << i for i in range(wide)])
    yield
    coin = opened(2)
    yield
    T, g, y = Box(sets=[]), s.g, 0
    for D, (ring, m, k, *_) in zip(part, MOD):
        chi = [int.from_bytes(H("coin", s.rid, 2, coin.e, m, t, size=40), "little") % ORDER for t in range(k)]
        T.sets += [(x, sum(a * c[t].astype(object) for t, a in enumerate(chi))) for x, c in D.sets] + [(x, np.array([-c for c in chi], object)) for x in (D.N, D.k)]
        y += sum(c * (int(e) - m) for c, e in zip(chi, D.e.e)); D.total[0] = (D.total[0] + D.e.e) % m
    T.coef, T.root = leaves(H(s.rid, g, d), T.sets, y, ORDER); T.d = (len(T.coef) - 1).bit_length(); s.cur = 0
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
    a, b, x = (np.concatenate(v) for v in zip(*rows)); terms = ksc(np.concatenate([x.v for x, _ in T.sets]), weighted(H(s.rid, g, d, T.m.e), T.coef, r))
    s.rows.append(Box(ring=K, name="tree", n=T.d, pieces=[piece(0, np.arange(T.d), [(a, b)], x)], pair=None))
    by = lanes(np.concatenate([np.full(len(x.v), x.s) for x, _ in T.sets]), len(terms))
    s.rows.append(Box(ring=K, name="last", n=1, pieces=linear(0, c ^ ONE) + [piece(t, np.arange(1), lin=K.total(terms[i])) for t, i in by], pair=None))
    s.gaps = {W: {t: np.concatenate([v, [0] * (n - len(v))])[None] for t, v in D.total.items()} for W, n, D in ((F, 11, part[0]), (W_, DEG, part[1])) if ("ties", W.name) not in s.drop}


def program(A):
    """Attempt i has its residues and the bits of w and F in slot i, and the bits of its K in the other slot."""
    def prog(s):
        d = s.prep[-1]; V = (d,)
        def dealt(ring, name, n, sb, sr, sign=1):      # the leader's residue in slot sr, its bits in slot sb, and its tie
            own, w = s.know(ring, "src", name, n, d), 23 if ring is P else 10; s.cur = sb
            num = s.number(name, d, n, lambda: s.do(name[0], sign * own % ring.mod, name), [1 << i for i in range(w)]); wire = s.draw(ring, "src", name, n, d, sr)
            s.ties.append((ring, name, sign * wire % ring.mod, sr, num))
            zero = lambda: s.piece(V, ring, "src", (name, 0), n)
            last = lambda add, plus=0: s.of_set(B, V, lambda: bits((sign * zero() + add) % ring.mod + plus, w).ravel(), w * n, sb).reshape(w, n)
            return Box(sum=ring.add(wire, s.of_set(ring, V, zero, n, sr)), both=lambda *a: np.concatenate([num.v.reshape(w, n), last(*a)]))
        sb = lambda x, i: 1 - i if x == "K" else i
        use = {(k, t): [(x, i, a) for i in (0, 1) for x, (_, _, b0, b1) in SLOTS.items() for a, b in (("b", b0), ("a", b1)) if b == k and sb(x, i) == t] for k in (4, 5, 6) for t in (0, 1)}
        size = {c: int(1.15 * sum(SLOTS[x][1] for x, _, _ in u)) + 24 for c, u in use.items()}
        ny = {(x, i): dealt(P, ("y", x, i), int(SLOTS[x][0] / 0.876) + 60, sb(x, i), i) for x in "KF" for i in (0, 1)}
        nx = [dealt(P, ("x", i), 1536, i, i) for i in (0, 1)]
        dig = {c: dealt(N_, ("digit",) + c, n, c[1], turn(n)) for c, n in size.items()}
        mask = {(x, i): dealt(N_, ("mask", x, i), SLOTS[x][1], sb(x, i), sb(x, i), -1) for x in SLOTS for i in (0, 1)}
        m1 = Box(w=[1 << i for i in range(BITS)], n=1536, p=d, s=0, x=s.know(B, "src", "m", BITS * 1536, d), v=s.draw(B, "src", "m", BITS * 1536, d)); mu = s.draw(P, "src", "mu", 1536, slot=1)

        def digit(c):      # each digit goes to a test slot that lies in the slot of its residue
            k = c[0]; low, h, line = yield from DIGIT[k][0].play(At(s, c[1], c), "digit", dig[c].both(0), DIGIT[k][1], top_four(s, k))
            h = word(h); want = np.concatenate([turn(SLOTS[x][1]) for x, _, _ in use[c]]); keep = np.zeros(len(want), int)
            for t, i in lanes(want, len(want)): keep[i] = np.nonzero((h >> 6 - k > 0) & (line % 2 == t))[0][:len(i)]
            pw, at = [N_.zero(len(want)) + 1, (dig[c].sum[line] + 3 - (h << k))[keep] % p], At(s, want, c)
            while len(pw) < 2**k:
                new = [at.gate("kept", N_, ("power", i), [(pw[len(pw) - 1], pw[i - len(pw) + 1])], N_.zero(len(want))) for i in range(len(pw), min(2 * len(pw) - 1, 2**k))]
                yield
                pw += [x.v for x in new]
            return low[:, keep], np.array(pw).T @ LAGRANGE[k] % p

        def gate():
            yield from [None] * 2
            by = s.prep[-2:]; own = lambda j: ((word(m1.x.reshape(BITS, -1)) if j == d else 0) - s.keys.lagrange(2, j, by)[1] * mu) % Q
            S = s.sum("gate", 1536, by, own, None, Q, lambda x: x, Q, lambda msgs: sum(msgs) % Q)
            yield
            s.ties.append((P, "gate", (mu + S.e) % Q, 1, m1)); s.log["ties"] = True
            return (mu + S.e + s.of_set(P, V, lambda: word(s.piece(V, B, "src", "m0", BITS * 1536).reshape(BITS, -1)), 1536, 1)) % Q

        def part(x, i, near, pay):
            at, J = At(s, sb(x, i), (x, i)), SLOTS[x][1]
            o = yield from SORT[x][0].play(at, "sort", np.concatenate([near.T, pay.T.reshape(-1, 1)]), SORT[x][1])
            got, place = np.array(o[1:J + 1])[:, :, 0].T, np.array(o[J + 1:])[:, :, 0].T
            lam, lo, hi = yield from MASK[x][0].play(at, "mask", np.concatenate([mask[x, i].both(-516 if x == "w" else -514), got]), MASK[x][1])
            lam = lam[0].copy(); lam[0] ^= 1 ^ o[0][0][0]
            return Box(lam=lam, A=hi.T, B=lo.T, zeta=mask[x, i].sum, place=place)

        def nonce(x, i):
            pay, h, near = yield from NONCE[0].play(At(s, sb(x, i), (x, i)), "nonce", ny[x, i].both(0), NONCE[1][:3])
            h = word(h); keep = np.nonzero(h)[0][:SLOTS[x][0]]
            return ((ny[x, i].sum + NONCE[1][3] - (h << 20) - G1 + 1) % Q)[keep].reshape(-1, 256), near[:, keep], pay[:, keep]

        def attempt(i):
            (yK, *K_), (yF, *F_) = yield from par(nonce("K", i), nonce("F", i))
            def low():
                at = At(s, i, i); D = at.gate("open", P, "D", [], (((Q - 1) // 2 - 16 * intt(mat(A, ntt(np.concatenate([yK, yF]))))).ravel() - nx[i].sum) % Q)
                yield
                _, nr, pw = yield from ROUND[0].play(at, "round", nx[i].both(D.e, 8191), ROUND[1])
                return np.concatenate([t.w for t in at.digits]), (yield from part("w", i, nr, pw))
            (w1, w), K_, F_ = yield from par(low(), part("K", i, *K_), part("F", i, *F_))
            return Box(yK=yK, yF=yF, w1=w1, w=w, K=K_, F=F_)

        def rest():
            yield
            a0, a1, m, *dg = yield from par(attempt(0), attempt(1), gate(), *map(digit, use)); todo = []
            for (c, u), (low, hot) in zip(use.items(), dg):
                at = 0
                for x, i, name in u:
                    n, J, b0, b1 = SLOTS[x]; S = getattr((a0, a1)[i], x); pl = S.place[:b0] if name == "b" else S.place[b0:b0 + b1]
                    pl = np.concatenate([pl, np.zeros((c[0] - len(pl), J), np.uint8)])
                    todo.append((S, name, c[0], hot[at:at + J], At(s, c[1], (x, i, name)).gate("open", B, "theta", [], (pl ^ low[:, at:at + J]).ravel()), n >> b0 if name == "a" else 2**b0)); at += J
            yield
            for S, name, b, hot, th, wide in todo: setattr(S, name, np.take_along_axis(hot, np.arange(2**b) ^ word(th.e.reshape(b, -1))[:, None], 1)[:, :wide])
            return dict(atts=(a0, a1), m=m)
        return (yield from par(rest(), link(s, d)))[0]
    return prog


def prepare(g, drop=(), cheat={}, move=None):
    req = g.keys.request(g.all, **{"no fold": True}); procs = {}
    for j in g.all: x = Slot(g.keys, j, req, drop, cheat.get(j)); procs[j] = Process(x, x.batch(program(g.pub.A)))
    out, log = drive(g.keys, procs, move)
    if any(isinstance(o, str) for o in out.values()): return out
    rid, names = out[1].digest, []
    for i in (0, 1):
        L = {j: g.keys.lagrange(2, j, g.all[:2])[i] for j in g.all[:2]}; names.append((rid, "attempt", i))
        g.true[names[-1]] = Box(y=centre(sum(L[j] * np.concatenate([out[j].atts[i].yK, out[j].atts[i].yF]) % Q for j in L)))
        for j, o in out.items():
            a = o.atts[i]; wires = lambda x, sb: {x + t: Box(v=getattr(getattr(a, x), t), s=turn(SLOTS[x][1]) if t in "ab" else np.full(SLOTS[x][1], sb)) for t in ("a", "b", "zeta", "lam", "A", "B")}
            g.keys.mem[j] |= {(rid, "K", i): Box(name=(rid, "K", i), y=Box(v=a.yK, s=i), state="bound", att=names[-1], **wires("K", 1 - i)), (rid, "gate"): Box(name=(rid, "gate"), m=Box(v=o.m, s=1), state="free"),
                              names[-1]: Box(name=names[-1], y=Box(v=a.yF, s=i), w1=Box(v=a.w1, s=turn(6144)), K=(rid, "K", i), state="ready", **wires("w", i), **wires("F", i))}
    sent = sum(5 * len(m[1].bundles.get(B, ())) for m in log["sent"][1:]); gates = sum(t.n for m in log["sent"][1:] for t in m[1].places if t.senders is None and t.ring is B)
    return names, (rid, "gate"), log["party"][1], sent / gates


g = Slots(4, 1, 2, 8); ends, END = [], {"mark w": "low", "mark KF": "z", "count": "hints"}
def note(seen):
    def move(told, log):
        for k, e in told.items():
            if isinstance(k[0], tuple) and k[0][0] == "digit" and k[0][2] == "open" and k[1][0] < 6: seen.setdefault(k[1], []).append(e)
    return move
seen = {}; atts, gate, one, rate = prepare(g, move=note(seen)); last = next(a for a in atts if g.find(a, "sign"))
for a in [a for a in atts if a != last] + [last]:
    m = g.find(a, "sign") if a == last else g.find(a, "z") or g.find(a, "low"); o, ref = g.run([a], [gate], m)[0][2], g.stock(a, m)
    ends.append((ref.why, END.get(o, o) == ref.why if isinstance(o, str) else g.signature(o) == ref.sig and g.verify(ref.sig, m)))
say("a packed batch of two attempts and a gate", all(x[1] for x in ends), f"{one.r + 2} rounds with salt and Join, {sum(r.n for r in one.rows)} rows, {rate:.3f} bit from a party for a place on bits; the runs end as the standard's passes, {[x[0] for x in ends]}, and OpenSSL accepts the signature")
def flip(told, log):
    for k in told:
        if k == (("round", 9, "kept", 1), 1): told[k][0] ^= 1
def outcome(*a, **more):
    out = prepare(g, *a, **more)
    return out if isinstance(out, dict) else dict.fromkeys(g.all, "pass")
out = outcome(move=flip), outcome((("row", ("round", 9, "kept", 1)),), move=flip)
say("a false carry in the second slot", nobody(out[0], g.all) and set(out[1].values()) == {"pass"}, "each party fails its Verdict, and all pass if the rows of this place are left out (control)")
lie, loose = {4: {"mask": lambda x, name: (x + (name == ("mask", "K", 0))) % p}}, {}
out = outcome(cheat=lie), outcome((("ties", "P"),), lie)
say("a leader enters false bits modulo p in the second slot", nobody(out[0], (1, 2, 3)) and set(out[1].values()) == {"pass"}, "each honest party fails its Verdict, and all pass if the ties modulo p are left out (control)")
outcome(("top four first",), move=note(loose)); bare = [sum(stray(e, c[0]) for c, e in x.items()) for x in (seen, loose)]
say("the top four digits first", len(seen) == len(loose) > 0 and bare[0] == 0 < bare[1], f"{bare[0]} lower digits open on dropped lines, and {bare[1]} without the rule (control)")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
