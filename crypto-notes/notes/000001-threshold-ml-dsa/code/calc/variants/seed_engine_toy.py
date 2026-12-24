"""The engine on seeds on real points: honest runs, and cheating moves under all rules, most of them beside a twin with one rule dropped.

Run: python3 seed_engine_toy.py
Check rings have full size (GF(2^320), GR(16, 260), F_(q^11)), and programs have few places. Pair keys are given, SHAKE256 stands for F, and all
parties get one program. A move reads only messages, replies and the state of the corrupt parties, and a judge reads true values.
Two parts test the order of rule (W2) and the reason for a spoil.
"""
import sys
from graphlib import CycleError, TopologicalSorter

from _seed_programs import *

done, n, count = [], 24, [0]
rng = np.random.default_rng(5)
good = lambda out, who: sum(not isinstance(out[j], str) for j in who)
div = lambda W, a, b: W.mul(a, W.inv(b))


def say(name, ok, text):
    done.append(bool(ok))
    print("ok  " if ok else "FAIL", name + ":", text, flush=True)


def go(N, f, prog, M=None, entry=None, fix={}, **more):
    count[0] += 1
    keys, seen = Keys(N, f, count[0]), {}
    req = keys.request(keys.all[:M or N], keys.all[M or N:], **fix)
    entry = {j: rng.integers(0, Q, 2 * n) for j in keys.all} if entry is None else entry
    out, party = run(keys, req, prog, entry=entry, seen=seen, **more)
    return Box(keys=keys, req=req, out=out, party=party, seen=seen, entry=entry, prog=prog, honest=[j for j in keys.all if j not in more.get("cheat", {})])


def read(a, ring, get, of=None):
    of = tuple(of or [j for j in a.out if not isinstance(a.out[j], str)][:a.keys.f + 1])
    return value(ring, {j: get(a.out[j]) for j in of}, of)


def crt(x, u, k): return x + Q * ((u - x) % k)  # x modulo q and u modulo k, as q = 1 modulo 16


def wrong_round(a, b=16):
    """Places of the secret rounding where x lies in the inner range and w1 is not its arc."""
    s, V, f = Party(a.keys, 0, a.req), a.req["prep"][-a.keys.f:], a.keys.f
    s.rid = H("name", a.req)
    D = next(r[1][1]["D"] for r in a.seen.values() if "D" in r[1][1])
    X = Q * s.piece(V, Z, "src", "X0", 2 * n).astype(np.int64) + s.piece(V, P, "src", "R0", 2 * n) + 16 * D + 8 * G
    X = (X + sum(Q * word(s.know(B, "src", ("a", J), 8 * n, J).reshape(4, -1)) + s.know(P, "src", ("R", J), 2 * n, J) for J in V)) % (16 * Q)
    x, w = read(a, P, lambda o: o.x.ravel()), word(read(a, B, lambda o: o.w.ravel()).reshape(4, -1))
    assert (x == X % Q).all()
    return int(((x >= f * -(-Q >> b) + f + 1) & (x < Q - f - 1) & (w != X // Q)).sum())


def wrong_core(a, out=None):
    """Lifts outside the range of Lemma 3 on cores, for the attempt and for the nonce."""
    a, f = Box(keys=a.keys, out=out or a.out), a.keys.f
    o = next(x for x in a.out.values() if not isinstance(x, str))
    x, w = (read(a, P, lambda o: o.core) + 16 * ((Q - 1) >> 11) * 4 * o.J) % Q, read(a, Z, lambda o: o.W)[:, 0] + (o.J >> 5)
    off = lambda X, arc, k, b, more: (lambda t: int(((t < -f - 1 - more) | (t >= Q + (f + 1) * 2**(23 - b) - (Q >> b))).sum()))((X - Q * arc + Q) % (k * Q) - Q)
    bad = off(crt(x, read(a, P, lambda o: o.U), 16), w, 16, 18, 16)
    if o.g is not None:
        U_ = sum(word(read(a, B, lambda o: o.u[i].ravel()).reshape(3, -1)) for i in range(len(o.u)))
        bad += off(crt(read(a, P, lambda o: o.xi), U_, 8), o.g, 8, 20, 0)
    return bad


def wrong_sum(a, S):
    """Places where the reply at the exact sum is not the sum of its terms, and the largest mask."""
    m, o, s = sum(a.entry[j] for j in S) + 9 * (3 * read(a, P, lambda o: o.bit) + read(a, P, lambda o: o.trit) + 1) % Q, a.out[1], Party(a.keys, 0, a.req)
    s.rid = H("name", a.req)
    return int(((o.D + (o.A * m % Q).sum(1) + s.draw(P, "src", "core", n)) % Q != 0).sum()), m.max()


def shift(name, by=1, at=slice(None), to=None):
    def move(stage, sent, reply, party):
        for v, e in reply.items():
            if stage not in ("join", "verdict") and name in e and to in (None, v):
                e[name][at] = by(e[name][at]) if callable(by) else e[name][at] ^ by
    return move


def both(*moves): return lambda *a: [m(*a) for m in moves]


def pair(name, rule, N, f, prog, harm=None, M=None, runs=1, want=None, **more):
    """The same move under all rules and with one rule dropped."""
    res, why = [], None
    for drop in ((), (rule,)):
        runs_ = [go(N, f, prog, M, drop=drop, **more) for _ in range(runs)]
        res.append([a for a in runs_ if good(a.out, want or a.honest)])
        why = why if drop else ", ".join(sorted({a.out[j] for a in runs_ for j in want or a.honest if isinstance(a.out[j], str)}))
    a = res[1][0] if res[1] else None
    text = harm(a) if a and harm else (True, "")
    rule = " ".join(rule) if isinstance(rule, tuple) else rule
    say(name, not res[0] and res[1] and text[0], f"{len(res[0])} of {runs} runs pass under all rules (stop at {why}), {len(res[1])} without '{rule}'" + (f" at {good(a.out, want or a.honest)} honest parties" if a else "") + (", " + text[1]) * bool(text[1]))


S2, S3, C = (1, 2), (1, 2, 3), {4: {}, 5: {}}
first = lambda: {j: rng.integers(0, Q, n) for j in range(1, 8)}
nine = lambda: {j: rng.integers(0, 9, n) for j in range(1, 8)}
say("the fields", all(irreducible(x, d) for x, d in ((0b100101, 5), (2**64 + 27, 64), (2**52 + 9, 52))) and not irreducible(2**52 + 3, 52) and pow(2, (Q - 1) // 11, Q) != 1, "the moduli of degrees 5, 64, 52 and 11 are irreducible, and x^52 + x + 1 (control) is not")
print("Honest runs: rounding, coarse form, new block and nonce, carried block, exact form, key generation, covered places")
for N, f, M in ((3, 1, 3), (4, 1, 4), (5, 1, 4), (5, 2, 5), (6, 2, 6), (7, 2, 6)):
    S = tuple(range(1, f + 2))
    a, c, e = go(N, f, rounding(n, 2, S, tags={}), M), go(N, f, cores(n, S, tuple(range(M - f, M + 1))), M, first()), go(N, f, exact(n, S), M, nine())
    req = c.keys.request(c.req["prep"], c.req["outs"], ((c.out[1].digest, 0),))
    again, later = run(c.keys, req, cores(n, S, (), nonce=False), entry=first())
    k, d = go(N, f, keygen(S, 4), M, {j: rng.integers(-9, 9, 20) for j in range(1, 8)}), go(N, f, opening(n), M)
    false, most = wrong_sum(e, S)
    w, ok = top(a.party, a.out, S, 0, dict.fromkeys(S, b"m"))
    tags = all((R.add(read(c, R, lambda o: o.tag[v].mu), c.out[v].tag[v].e) == R.mul(read(c, R, lambda o: o.key[v]), pack16(read(c, Z, lambda o: o.W)))).all() for v in S)
    h = go(N, f, coarse(n), M, first())
    tags &= (word(read(h, B, lambda o: o.w.ravel()).reshape(4, n)) == (sum(h.entry[j][:n] for j in range(1, M + 1)) + 64) % 2**11 >> 7).all()
    z = clear(d.keys, d.req, d.prog, entry=d.entry)[2]
    four = lambda *x: word(z.draw(B, "src", x[0], 4 * n, *x[1:]).reshape(4, n) & 1)
    tags &= (d.out[1].d == (four("E") + sum(four(("rho", j), j) for j in S)) % 16).all()
    s1, s2 = read(k, P, lambda o: o.s1), read(k, P, lambda o: o.s2)
    tags &= (k.out[1].t == (np.resize(s1, 24) + s2) % Q).all() and (s1 == sum(k.entry[j] for j in k.req["prep"]) % Q).all()
    tags &= all((read(k, F, lambda o: o.sigma[v].v) == F.mul(read(k, F, lambda o: o.K[v]), slots(s2))).all() for v in S)
    fine = tags and all(good(x, x) == N for x in (a.out, c.out, again, e.out, k.out, d.out, h.out)) and all(ok.values()) and most < 46 + 8 * len(S) and not false
    say(f"N = {N}, f = {f}, M = {M}", fine and wrong_round(a) == wrong_core(c) == wrong_core(c, again) == 0 and ((read(k, P, lambda o: o.s2) + 4) % Q).max() < 9,
        f"seven programs pass at all {N} targets in {[x[1].r for x in (a.party, h.party, c.party, later, e.party, k.party, d.party)]} rounds, and all outputs are true")

print("False replies")
lifts, arcs = lambda a: (wrong_round(a) > 3, f"{wrong_round(a)} false lifts"), lambda a: (wrong_core(a) > 3, f"{wrong_core(a)} false lifts")
for N, f, M in ((3, 1, 3), (5, 2, 5), (7, 2, 6)):
    pair(f"false carries, N = {N}, f = {f}, M = {M}", ("row", "kept", "B"), N, f, rounding(n, 2, S2), lifts, M, move=shift(("add", 14, 0)))
core = cores(n, S3, (3, 4, 5))
pair("a false g", ("row", "open", "B"), 5, 2, core, arcs, entry=first(), move=shift(("g", 1)))
pair("false lifted squares", ("row", "open", "Z"), 5, 2, core, arcs, entry=first(), move=shift("carry", lambda e: e + 2 & 15))
pair("one lifted square off by 8", "whole weights", 3, 1, cores(4, S2, (2, 3), nonce=False), lambda a: (wrong_core(a) == 1, "one false lift"), entry={j: x[:4] for j, x in first().items()}, runs=8, move=shift("carry", 8, 0))
res = [go(5, 2, core, entry=first(), drop=drop).out for drop in ((), ("points modulo 16",))]
say("points of values modulo 4 and 8", good(res[0], res[0]) == 5 and set(res[1].values()) == {"Verdict"}, "an honest run passes, and fails at Verdict at all parties if each reduces its points")
pair("a dealer's false arc", ("row", "own", "B"), 5, 2, core, arcs, entry=first(), cheat={5: {"a": lambda x: x ^ 1}})
out = lambda a: (lambda t: (t > 3, f"{t} values out of range"))(int(((read(a, P, lambda o: o.trit) + 1) % Q > 2).sum()))
pair("false cubes", ("row", "open", "Q"), 5, 2, exact(n, S3), out, entry=nine(), move=shift(("trit", 3), lambda e: 8 * e % Q))
pair("a false exact difference", "sums of the link", 5, 2, exact(n, S3), lambda a: (wrong_sum(a, S3)[0] == n, f"{n} false sums"), entry=nine(), move=shift("D", lambda e: (e + 1) % Q))
small_key = dict(entry={j: rng.integers(-9, 9, 20) for j in range(1, 8)})
false_t = lambda a: ((a.out[1].t != (np.resize(read(a, P, lambda o: o.s1), 24) + read(a, P, lambda o: o.s2)) % Q).all(), "24 false values of t")
pair("a false t in key generation", ("row", "open", "Q"), 5, 2, keygen(S3, 4), false_t, move=shift("t", lambda e: (e + 5) % Q), **small_key)
apart = lambda a: (lambda x, y: ((x != y).any(), "points of sigma fit no polynomial"))(*[read(a, F, lambda o: o.sigma[1].v, of) for of in ((1, 2, 3), (3, 4, 5))])
pair("a reply of the last round is split", "digest in Verdict", 5, 2, keygen(S3, 4, loose=True), apart, move=shift(("sigma", 1), lambda e: (e + 1) % Q, to=1), **small_key)
pair("an honest void is dropped", "own lists", 5, 2, core, lambda a: (a.out[2].void == [0, 0, 0], "no void stands"), entry=first(), fix={"void": 1}, move=shift(("void", 1)))
for to in (1, 6):
    a = go(6, 2, rounding(n, 2, S2), 5, move=shift(("add", 14, 0), to=to))
    say(f"a false carry shown to party {to} of five preparers and an outsider", good(a.out, a.out) == 5 * (to == 6), f"{good(a.out, a.out)} pass, and party {to} fails")

old = go(5, 2, small(40, 40))
out, _ = run(old.keys, old.keys.request(old.keys.all), old.prog, move=lambda stage, sent, reply, party: stage not in ("join", "verdict") and reply.update(old.seen[stage][1]))
say("the replies of an earlier batch", good(out, out) == 0, f"all stop at {set(out.values())}")
for N, f in ((4, 1), (7, 2)):
    a = go(N, f, rounding(n, 2, S2, tags={}), fix={"no fold": 1})
    say(f"no fold, M = {N}, f = {f}", good(a.out, a.out) == N and wrong_round(a) == 0, f"all pass in {a.party[1].r} rounds")
    pair("false carries with no fold", ("row", "kept", "B"), N, f, rounding(n, 2, S2), lifts, fix={"no fold": 1}, move=shift(("add", 14, 0)))
res = [set(go(6, 2, small(40, 40), fix={"no fold": 1}, drop=drop).out.values()) for drop in ((), ("3f + 1",))]
say("no fold among 3f preparers", res == [{"request"}, {"Verdict"}], "all refuse the request, and without this test an honest run fails")

print("False ties")
gap = np.where(np.arange(2 * n) % 2, 2**21, 0)
F_ = lambda sign=1: lambda enc, own, s: larger((own + sign * gap) % Q)
e_ = lambda e, D: (e - (D.sets[0][1] * gap % Q).sum(1)) % Q
k_ = lambda k, D: k % 2**43
down = lambda part, x: [part[0] ^ div(K, x.off, part[1]), part[1]] if x.i == x.k else part
late = rounding(n, 2, S2, late=True)
pair("a false tie with true lists", "sums of the link", 5, 2, rounding(n, 2, S2), lifts, cheat={5: {"F": F_()}})
pair("notes that fit the residues", ("row", "tree", "K"), 5, 2, rounding(n, 2, S2), lifts, cheat={5: {"F": F_(), "e": e_, "k": k_}})
pair("the lie carried down the tree", ("row", "last", "K"), 5, 2, rounding(n, 2, S2), lifts, cheat={5: {"F": F_(), "e": e_, "k": k_, "tree": down}})


def ahead(part, x):
    if x.i == x.k or not x.off.any():
        return down(part, x)
    s = x.s
    probe = Party(s.keys, s.j, s.req, ("parts in the tree's coins",)).tree_coins(s.g, s.j)
    z = [probe(0) for _ in range(x.at + 1)][-1]
    return [part[0] ^ div(K, x.off, x.r[x.i] ^ z), part[1]]
pair("a message of the tree fitted to its coin", "parts in the tree's coins", 3, 1, rounding(n, 2, S2), lifts, cheat={3: {"F": F_(), "e": e_, "k": k_, "tree": ahead}})
order = 2**32 + 1
pair("quotients fitted to a small group", "generator", 3, 1, rounding(n, 2, S2), lifts, cheat={3: {"F": F_(), "e": e_, "k": lambda k, D: np.array([g * pow(Q, -1, order) % order + 1 for g in D.gap])}})
pair("ties of two dealers that cancel", "weights for each tie", 5, 2, rounding(n, 2, S2), lifts, cheat={4: {"F": F_()}, 5: {"F": F_(-1)}})


def kernel(enc, own, s):
    """Gaps on which all weights of a coin that is known ahead sum to zero."""
    lam = values(P, NR * 2 * n, None, "coin", s.rid, 1, ONE, ("tie", s.j)).reshape(NR, -1).astype(object)
    for i in range(NR):
        lam[i] = lam[i] * pow(int(lam[i, i]), -1, Q) % Q
        for t in range(NR):
            lam[t] = lam[t] if t == i else (lam[t] - lam[t, i] * lam[i]) % Q
    d = np.concatenate([-(lam[:, NR:] * 2**21).sum(1) % Q, np.full(2 * n - NR, 2**21)]).astype(np.int64)
    return larger((own + d) % Q)


def first_coin(prog):
    """The second coin keeps its row."""
    def run_(s):
        drop, opened = s.drop, s.opened

        def one(i):
            s.drop = drop if i == 1 else ()
            box = opened(i)
            s.drop = drop
            return box
        s.opened = one
        return prog(s)
    return run_
pair("a first coin that the coordinator names", "row of the coin", 3, 1, first_coin(rounding(n, 2, S2)), lifts, cheat={3: {"F": kernel}}, move=shift(("coin", 1), lambda e: ONE))


def solve(rows, want, width):
    """A solution over GF(2) of sum x_i rows_i = want, for rows given as integers, or None."""
    base = {}
    for i, r in enumerate(list(rows) + [want]):
        t = 1 << i
        while r and r.bit_length() in base:
            r, t = r ^ base[r.bit_length()][0], t ^ base[r.bit_length()][1]
        if r and i == len(rows):
            return None
        if r:
            base[r.bit_length()] = (r, t)
    return np.array([t >> i & 1 for i in range(width)], np.uint8)


num = lambda x: int.from_bytes(x.tobytes(), "little")
UNIT = np.frombuffer(b"".join((1 << i).to_bytes(40, "little") for i in range(320)), U).reshape(320, 5)


def cancel(part, x, false=("add", 14, 0)):
    """The last pair of the tree of the last dealer moves by a value that cancels flipped replies, under weights that are known ahead."""
    if (x.k, x.i) != (x.d - 1, x.d - 1):
        return part
    s = x.s
    before = sum(len(r[3]) for r in s.rows if r[0].fam == 0) + (x.d + 1) * (len(s.dealers) - 1)
    probe = Party(s.keys, s.j, s.req, ("link in the weights",))
    probe.other, at, err = H("chain", s.r + 1, s.other, size=96)[:64], 0, K.zero(1)
    w = probe.weights(K, before + x.d + 1)
    for ring, name, prods, lin, mod in s.rows:
        err, at = err ^ K.total(w[at:at + len(lin)]) if name == false else err, at + len(lin) * (ring.fam == 0)
    assert err.any()
    a, b = w[before + x.d - 1:before + x.d], kmul(w[before + x.d - 1:before + x.d], part[0] ^ part[1]) ^ w[-1:]
    t = solve([num(r) for r in kmul(kmul(UNIT, UNIT), a) ^ kmul(UNIT, b)], num(err), 320)  # a t^2 + b t = err is linear over GF(2)
    t = K.zero(1) if t is None else K.total(UNIT[t == 1])
    return [part[0] ^ t, part[1] ^ t]
pair("false carries cancelled by the last pair of a link that ends after the adder", "link in the weights", 3, 1, late, lifts, runs=6, cheat={3: {"tree": cancel}}, move=shift(("add", 14, 0)))

print("Folds and Verdict")
tiny, flips = small(40, 40), shift("z")
wrong = lambda a: (lambda t: (t == 40, f"{t} false products"))(int((read(a, B, lambda o: o.z) != read(a, B, lambda o: o.x) & np.resize(read(a, B, lambda o: o.y), 40)).sum()))


def error(s):
    """The error after the levels so far, if all replies at z were flipped and no other reply was false."""
    D = s.log.setdefault("D", K.total(s.weights(K, 40)))
    for b, z in s.log["K"].coins:
        D = kmul(D, basis(K, 2 * b - 1, z.tobytes())[0])
    return D


def keep(stage, sent, reply, party):
    if stage == 2:
        error(party[5])


def level(stage, sent, reply, party):
    if stage == 2:
        s, e = party[5], reply[5]["level", "K", 0]
        L = basis(K, len(e) + 1, s.coin(K, 1, "K", "level", key=H("chain", s.r, s.g, size=96)[64:]).tobytes())
        for r in reply.values():
            r["level", "K", 0][-1:] ^= div(K, kmul(error(s), L[0]), L[-1])
pair("a value of a level fitted to its coin", "replies in the coins of levels", 5, 2, tiny, wrong, cheat=C, move=both(flips, level))


def verdict(mend):
    def move(stage, sent, reply, party):
        if stage == "verdict":
            for v in (1, 2, 3):
                reply[v][K] = mend(v, sent, dict(reply[5]), reply[v][K], party)
    return both(flips, keep, move)
pair("the error is added to each reply", "blinds", 5, 2, tiny, wrong, cheat=C, move=verdict(lambda v, sent, own, e, party: e ^ error(party[5])))
pair("a cheater reads its own test", "target in blinds", 5, 2, tiny, wrong, cheat=C, move=verdict(lambda v, sent, own, e, party: e ^ own[K] ^ party[5].log["own"][K]))


def turn(v, sent, own, e, party):
    """Two messages of one party differ by known multiples of two hidden pieces. They turn the message of v toward party 5 into its own."""
    at = lambda j, zero, f: K.sc(weight(0, j, 0, (0, 4, 5)), zero) ^ K.sc(weight(0, j, 4, (0, 4, 5)), f(4)) ^ K.sc(weight(0, j, 5, (0, 4, 5)), f(5))
    D = lambda j, i: at(j, error(party[5]) if i else K.zero(1), lambda c: party[c].log["tested"][K][i])
    eta = lambda j, i: at(j, K.zero(1), lambda c: party[c].draw(K, "blind", (v, i), 1) ^ party[c].draw(K, "blind", (5, i), 1))
    L = lambda j, x: K.sc(weight(0, 0, j, (1, 2, 3, 4, 5)), x)
    known = lambda j: L(j, kmul(eta(j, 0), D(j, 0)) ^ kmul(eta(j, 1), D(j, 1)))
    co = lambda j, i: L(j, K.sc(weight(0, j, 0, (0, 4, 5)), D(j, i)))
    a, b = [j for j in (1, 2, 3) if j != v]
    ya, yb = (sent[j][v][K] ^ sent[j][5][K] ^ known(j) for j in (a, b))
    det = kmul(co(a, 0), co(b, 1)) ^ kmul(co(a, 1), co(b, 0))
    h0, h1 = div(K, kmul(ya, co(b, 1)) ^ kmul(yb, co(a, 1)), det), div(K, kmul(co(a, 0), yb) ^ kmul(co(b, 0), ya), det)
    return sent[v][5][K] ^ known(v) ^ kmul(co(v, 0), h0) ^ kmul(co(v, 1), h1)
pair("a message toward a cheater is turned", "target in pads", 5, 2, tiny, wrong, cheat=C, move=verdict(turn))


def folded(s, v):
    for b, z in s.log["K"].coins:
        size = -(-len(v) // b)
        v = K.total(np.stack([kmul(c, x) for c, x in zip(basis(K, b, z.tobytes()), fill(v, b * 8**(len(bin(size - 1)) // 3 if size > 1 else 0)).reshape(b, -1, 5))]))[0]
    return v


def guess(stage, sent, reply, party):
    if stage == 4:
        Y = folded(party[5], K.up(np.append(np.resize(np.array([1, 0], np.uint8), 40), 0).astype(np.uint8)))
        for r in reply.values():
            r["open", "K"] ^= div(K, error(party[5]), ONE ^ Y)
pair("a false x cancels the error on a guess of two bits", "a blind for each wire", 5, 2, small(40, 2), wrong, runs=24, cheat=C, move=both(flips, keep, guess))
told = lambda a: (lambda t: (t == 40, f"{t} false products"))(int((a.seen[1][1][6]["z"] != np.bitwise_xor.reduce(list(a.seen[1][0]["z"].values()))).sum()))
pair("an outsider is told zero", "pads of an outsider", 6, 2, tiny, told, 5, want=[6], move=both(flips, lambda stage, sent, reply, party: stage == "verdict" and reply[6][K].fill(0)))
a = go(6, 2, tiny, 5, move=lambda stage, sent, reply, party: stage == "verdict" and reply.update({v: {K: e[K] ^ sent[2][v][K]} for v, e in reply.items() if v != 2}))
say("one honest preparer's Verdict is withheld", good(a.out, a.out) == 1, f"{good(a.out, a.out)} of 6 pass (the one that is withheld from others)")
res = []
for drop in ((), ("last mask",)):
    a = go(5, 2, tiny, drop=drop, move=keep, cheat=C)
    s = a.party[5]
    w = np.concatenate([o for _, o in s.log["K"].left])
    x = solve([num(folded(s, np.concatenate([w * (np.arange(40) == i)[:, None].astype(U), K.zero(1)]))) for i in range(40)], num(a.seen[4][1][1]["open", "K"]), 40)
    res.append(x is not None and (x == read(a, B, lambda o: o.x)).all())
say("x shows the left factors", res == [False, True], "no solution under all rules, all 40 bits without 'last mask'")

print("Names, copies and restarts")


def chain(s):
    x, y, w = (s.draw(B, "src", t, 400) for t in "xyw")
    z = s.gate("kept", B, "z", [(x, y)], 0 * x)
    yield
    s.gate("kept", B, "u", [(z.v, w)], 0 * x)
    yield
    return dict(w=w)


res = []
for drop in ((), ("digest in pads",)):  # a copy of one honest party is given the old replies, with one of them changed
    a = go(5, 2, chain, drop=drop, cheat=C)
    j = next(j for j in (1, 2, 3) if B.mul(weight(0, 0, j, a.req["prep"]), weight(0, j, 0, (0, 4, 5)))[0] & 1)
    a.keys.mem[j]["salt"], seen = a.req["salts"][j], {}
    old = lambda stage, sent, reply, party: reply.update({j: a.seen[stage][1][j] if stage == "join" else {k: e ^ (k == "z") for k, e in a.seen[stage][1][j].items()}} if stage in ("join", 1) else {j: None})
    run(a.keys, a.req, chain, drop, move=old, absent=set(a.keys.all) - {j}, seen=seen)
    pads = lambda g: np.bitwise_xor.reduce([values(B, 400, None, a.keys.pairs[j, c], (j, c), "pad", 2, g, "u") for c in C])
    g1 = H("chain", 1, a.party[5].rid, a.seen[1][1][j]["z"] ^ 1, size=96)[:64]
    known = B.mul(weight(0, 0, j, a.req["prep"]), B.mul(weight(0, j, 4, (0, 4, 5)), a.out[4].w) ^ B.mul(weight(0, j, 5, (0, 4, 5)), a.out[5].w)) & 1
    both_runs = seen[2][0]["u"][j] ^ a.seen[2][0]["u"][j] ^ known  # the cheaters' pads cancel, or are stripped under the two digests
    res.append(max((both_runs ^ strip == read(a, B, lambda o: o.w)).mean() for strip in (0, pads(g1) ^ pads(a.party[5].log[2][0]))))
say("a copy of one party", abs(res[0] - 0.5) < 0.08 and res[1] == 1, f"{res[0]:.2f} of a hidden wire is read under all rules, {res[1]:.2f} without 'digest in pads'")
res = []
for drop in ((), ("salt",)):
    a, seen = go(5, 2, chain, drop=drop), {}
    kept = kept if drop else a
    out, _ = run(a.keys, a.req, chain, drop, move=shift("z"), seen=seen)
    res.append(set(out.values()) if not seen else (seen[2][1][1]["u"] ^ a.seen[2][1][1]["u"] == read(a, B, lambda o: o.w)).mean())
say("a replayed request", res == [{"salt"}, 1], f"all refuse it, and {res[1]:.2f} of a hidden wire is read without 'salt'")
a, seen = kept, {}
for j in a.keys.all:  # copies still hold the salts of the request
    a.keys.mem[j]["salt"] = a.req["salts"][j]
run(a.keys, a.req, chain, move=shift("z"), seen=seen)
got = (seen[2][1][1]["u"] ^ a.seen[2][1][1]["u"] == read(a, B, lambda o: o.w)).mean()
say("limit: the same request to copies of all parties", got == 1, f"{got:.2f} of the wire is read under all rules")
res = [go(3, 1, tiny, drop=drop, absent=(2, 3), move=lambda stage, sent, reply, party: stage == "join" and reply.update({1: sent[1][2] ^ sent[1][3]})) for drop in ((), ("ends in Join",))]
say("Join is reflected", res[0].out[1] == "Join" and res[1].party[1].log.get("joined"), "the lone party stops at Join, and goes on without 'ends in Join'")
res = []
for drop in ((), ("distinct parties",)):
    keys = Keys(4, 1, "twice")
    res.append(run(keys, keys.request((1, 2, 2, 3)), tiny, drop, absent=(2,), move=lambda stage, sent, reply, party: stage != "join" and reply.clear())[1][1].log.get("joined"))
say("an honest party is listed twice and never asked", res == [None, True], "the request is refused, and without 'distinct parties' its two MACs cancel and Join passes")
keys = Keys(5, 2, "salts")
req = keys.request(keys.all)
keys.request(keys.all)
say("an older salt", set(run(keys, req, tiny)[0].values()) == {"salt"}, "all refuse it")
res = []
for echo in (True, False):
    keys = Keys(4, 1, "set-up")
    stored = keys.set_up(lambda V, maker, j, sent: sent ^ (maker == 4), echo)
    ps = {j: Party(keys, j, dict(prep=keys.all, outs=())) for j in (1, 2, 3)}
    for p in ps.values():
        p.rid = b"x"
    x = {j: p.draw(P, "src", "x", 9) for j, p in ps.items()}
    res.append(([j for j in stored if j < 4], (value(P, x, (1, 2)) == value(P, x, (2, 3))).all()))
say("a maker hands out two copies of a seed", len(res[0][0]) < 3 and res[1] == ([1, 2, 3], False), f"honest parties {res[0][0]} store, and with no echo all three store points that fit no line")
res = []
for drop in ((), ("f of the set-up",)):
    keys = Keys(5, 1, "smaller")
    keys.f = 2  # the key bears two cheaters, and the coordinator names a set-up for one
    out = run(keys, keys.request(keys.all), core, drop, entry=first())[0]
    res.append((good(out, out), set(keys.seeds[4]) | set(keys.seeds[5]) == set(keys.sets)))
say("a set-up for a smaller f", res == [(0, True), (5, True)], "all refuse it, and without 'f of the set-up' all pass on seeds that two cheaters hold")
knows = lambda a: ((a.party[4].log["block", 0] + a.party[5].log["block", 1] + a.party[5].log["block", 2]) % Q == read(a, P, lambda o: o.core)).mean()
pair("a dealer in two columns", "distinct dealers", 5, 2, cores(n, S3, (4, 5, 5)), lambda a: (knows(a) == 1, "the cheaters know the core"), entry=first(), cheat=C)
a = go(5, 2, core, entry=first())
name, res = (a.out[1].digest, 0), []
for carried, lost in (((name, name), 0), (((a.party[1].rid, 0),), 0), ((name,), 2)):
    a.keys.mem[lost].pop(name, None)
    out, _ = run(a.keys, a.keys.request(a.keys.all, carried=carried), cores(n, S3, (), nonce=False), entry=first())
    res.append(sorted(set(out.values())))
say("carried wires", res == [["request"], ["carried"], ["Join", "carried"]], f"named twice {res[0]}, under another name {res[1]}, after a restart of one party {res[2]}")

print("Tags")
for rule in ("a mask for each tag", "whole masks"):
    res = []
    for drop in ((), (rule,)):
        keys = Keys(5, 2, rule)
        ps = {j: Party(keys, j, dict(prep=keys.all, outs=())) for j in keys.all}
        for p in ps.values():
            p.rid = b"key"
        last = {j: {v: p.draw(K, "src", v, 1, v)[None] for v in S3} for j, p in ps.items()} | {"own": {v: ps[v].know(K, "src", v, 1, v) for v in S3}}
        batch = lambda: run(keys, keys.request(keys.all), rounding(n, 2, S3, tags={"kappa": last}), drop, entry={j: rng.integers(0, Q, 2 * n) for j in keys.all})
        out, party = batch()
        W = [pack(top(party, out, S3, k, dict.fromkeys(S3, b"m"))[0]) for k in (0, 1)]
        tau = out[1].top[1].e  # the coordinator added these sums
        got = div(K, tau[:1] ^ tau[1:], W[0] ^ W[1])
        if rule == "whole masks":
            got = next((x for x in (div(K, tau[:1] ^ t, W[0]) for t in (K.zero(1), ONE)) if num(kmul(x, W[1]) ^ tau[1:]) < 2), got)
        out, party = batch()
        bit = (np.arange(4 * n) == 3).astype(np.uint8)
        res.append(top(party, out, S3, 0, dict.fromkeys(S3, b"m"), lambda w, tags: (w ^ bit, tags | {1: tags[1] ^ kmul(got, pack(bit))}))[1][1])
    say("a lasting tag key of one element is read from two tags", res == [False, True], f"a false w1 is refused under all rules and passes without '{rule}'")
a, S5 = go(5, 2, cores(n, (1, 2, 3, 4, 5), (3, 4, 5), nonce=False), entry=first(), cheat=C), (1, 2, 3, 4, 5)
W = read(a, Z, lambda o: o.W)[:, 0]
mend = lambda reply, m: reply.update({v: R.sub(e, R.add(reply[5], m[5][5])) for v, e in reply.items()})
res = [by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W)), by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W) | {1: W ^ 8})]
res += [[v for v in by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W ^ 8), mend, drop) if v < 4] for drop in ((), ("target in blinds",))]
say("step 8 of cores by blinds", res == [list(S5), [], [], [1, 2, 3]], "true at all on a true top, at none on a split or false one, and at all honest signers on a false one without 'target in blinds'")

print("The order of rule (W2)")


def order(prog, N, f, extra, entry=None, sets=3, hidden=None):
    """Moves each matched piece on false replies. Gives whether each moves its own place by a unit, and whether the places that it moves have an order."""
    a = go(N, f, prog, entry=entry)
    hidden, graph, own = hidden or a.keys.all[-f:], {}, True
    kinds = {}
    spy = Party.place
    Party.place = lambda s, kind, ring, name, *x, **y: (kinds.setdefault(name, (kind, ring, s.r + 1, x[1], y.get("mod") or (x[4] if len(x) > 4 else None))), spy(s, kind, ring, name, *x, **y))[1]
    clear(a.keys, a.req, prog, a.seen, entry=a.entry)
    Party.place = spy
    match = {name: ("mask", (r, name), None) for name, (kind, ring, r, who, mod) in kinds.items() if kind in ("kept", "loose") or kind == "input" and who[0] not in hidden}
    match |= extra(kinds, hidden)
    for t in range(sets):
        seen = {r: (0, {1: {k: values(kinds[k][1], len(e), kinds[k][4] if k != "J" else 512, "false", t, k) if kinds[k][0] != "note" else e for k, e in x[1][1].items()}}) for r, x in a.seen.items() if r not in ("join", "verdict")}
        for x in seen.values():
            for k, e in x[1][1].items():
                e &= 254 if kinds[k][1] is Z else -1 if e.dtype == np.int64 else np.iinfo(e.dtype).max
                if k == ("trit", 3):
                    e[:] = e * e % Q * e % Q
        base = clear(a.keys, a.req, prog, seen, entry=a.entry)[0]
        for name, (use, label, move) in match.items():
            step = lambda x, V, u, l: x if (V, u, l) != (hidden, use, label) else move(x, a) if move else x ^ x.dtype.type(1) if x.dtype == U or x.max() < 2 else x + 1
            new = clear(a.keys, a.req, prog, seen, step, a.entry)[0]
            moved = {k for k in base if (base[k] != new[k]).any()}
            own &= name in moved and (move is not None or kinds[name][0] == "input" and kinds[name][1].whole or bool((base[name] != new[name]).reshape(len(base[name]), -1).any(1).all()))
            for k in moved - {name}:
                graph.setdefault(k, set()).add(name)
    fixed = sorted(map(str, set(graph) - set(match)))
    try:
        tuple(TopologicalSorter(graph).static_order())
    except CycleError:
        return own, False, len(match), fixed
    return own, True, len(match), fixed


def engine(kinds, hidden):
    out = {k: ("last", k[1], None) for k in kinds if k[0] == "open"} | {k: ("src", k, None) for k in kinds if k[0] == "coin"}
    return out | {k: ("src", ("nu", k[1]), lambda x, a: (x + 1) % Q) for k in kinds if k[0] == "link" and k[2] == "e" and k[1] not in hidden}


def column(l): return lambda x, a: x ^ (np.arange(len(x)) // 6 == l)


def other_root(name, mod):
    def move(x, a):
        s = Party(a.keys, 0, a.req)
        s.rid = H("name", a.req)
        return (x - 1 - 2 * s.draw(Z, "src", name, len(x), mod=mod)[:, 0]) & mod - 1
    return move


cover = lambda k, h: engine(k, h) | {("d", l): ("src", ("rho", 1), column(l)) for l in range(4)}
ring = lambda k, h: engine(k, h) | {"carry in": ("src", "carry", other_root("carry", 16))} | {("ring", i): ("src", ("lift", i), other_root(("lift", i), 16 >> i)) for i in range(3)}
six = lambda: {j: rng.integers(0, Q, 6) for j in range(1, 6)}
for name, res in (("covered places", order(opening(6), 5, 2, cover)), ("the secret rounding, hidden last summand", order(rounding(3, 2, S2, tags={}), 4, 1, engine, six())), ("the secret rounding, hidden dealer", order(rounding(3, 2, S2, tags={}), 4, 1, engine, six(), hidden=(2,))), ("a block in ring form", order(cores(6, S2, (1, 2), nonce=False), 3, 1, ring, six()))):
    say(name, res[0] and res[1] and not res[3], f"{res[2]} matched places, each moved by its piece, an order exists on three sets of false replies, and no other place moves")
def lead(p):
    digit = lambda k: ("src", ("u", p), column(k))
    return lambda k, h: engine(k, h) | {("g", 0): digit(0)} | {("g", i): ("mask", (1, ("alpha", p, i)), None) for i in (1, 2)} | {("alpha", p, i): digit(i) for i in (1, 2)}
arc = lambda k, h: engine(k, h) | {("g", i): ("src", "arc", lambda x, a, i=i: x ^ 1 << i) for i in range(3)}
for name, res in (("first leader", order(leaders(6), 5, 2, lead(4), hidden=(1, 5))), ("first of two honest leaders", order(leaders(6), 5, 2, lead(4), hidden=(1, 2))), ("second leader", order(leaders(6), 5, 2, lead(5), hidden=(2, 4))), ("summand 0", order(leaders(6), 5, 2, arc))):
    say("the digits of g with leaders, hidden " + name, res[0] and res[1] and not res[3], f"{res[2]} matched places, with an order, and no other place moves")
a = go(3, 1, rounding(3, 2, S2), entry=six())
base, place = clear(a.keys, a.req, a.prog, a.seen, entry=a.entry)[0], ("link", 3, "m")
ends = []
for i in (0, 7, 40, len(base[place]) - 1):
    new = clear(a.keys, a.req, a.prog, a.seen, lambda x, V, u, l: x ^ (np.arange(len(x)) == i)[:, None].astype(U) if (V, u) == ((1,), "mask") and l[1] == place else x, a.entry)[0]
    moved = np.flatnonzero((new[place] != base[place]).any(1))
    ends.append(moved[0] == i and (len(moved) == 1 or moved[1] >= i + 2 - i % 2))
say("inside the list of the tree", all(ends), "a mask moves its own message and those of later parts only")


def cube(s):
    yield from trits(s, "trit", 6)
    return {}
res = order(cube, 3, 1, lambda k, h: engine(k, h) | {("trit", 3): ("src", "trit", lambda x, a: (x + 1) % Q)})
say("control: an opened cube is not covered", not res[1], "its piece and the mask of the square move each other's places")

print("Leaders: a whole batch, and a second one on the reused nonce")


def judge(a, out, g):
    """Lifts out of the range of Lemma A1, and places where x is not the formula on the true nonce."""
    a, V, f = Box(keys=a.keys, out=out), a.req["prep"][-a.keys.f:], a.keys.f
    nb, one = lambda get, w: num_of(read(a, B, get), w), next(o for o in out.values() if not isinstance(o, str))
    u = sum(nb(lambda o: o.u[p].v, [1, 2, 4]) for p in V) + read(a, P, lambda o: o.zero[3])
    up = sum(nb(lambda o: o.up[p].v, [1, 2, 4, 8]) for p in V) + read(a, P, lambda o: o.zero[0])
    m, mp = (sum(nb(lambda o: get(o)[p][0].v, MASK[:4]) + nb(lambda o: get(o)[p][1].v, MASK[4:]) for p in V) + read(a, P, lambda o: o.zero[i]) for get, i in ((lambda o: o.m, 1), (lambda o: o.mp, 2)))
    xi, x, w = read(a, P, lambda o: o.xi), read(a, P, lambda o: o.x), word(read(a, B, lambda o: o.w.ravel()).reshape(4, 6))
    y = ((xi - u) * pow(8, -1, Q) - 2 * G * g - (2 * G + 1 - G1) - m) % Q
    off = lambda res, dither, arc, k, b: (lambda t: int(((t < -f) | (t >= Q + f * -(-Q >> b) - 1)).sum()))((crt(res, dither, k) - Q * arc + Q) % (k * Q) - Q)
    return off(xi, u, g, 8, 19) + off(x, up, w, 16, 15), int((x != (16 * (times(one.A, y) + mp + G2) + up) % Q).sum())


for N, f, M in ((3, 1, 3), (6, 2, 5), (5, 2, 5)):
    key, more = rng.integers(-4, 5, 6) % Q, rng.integers(0, Q, (f, 6))
    last, S, ent = {j: (key + sum(more[i] * j**(i + 1) for i in range(f))) % Q for j in range(N + 1)}, tuple(range(1, f + 2)), lambda: {j: rng.integers(0, 9, (2, 6)) for j in range(1, 8)}
    a = go(N, f, whole_leaders(S, last), M, ent())
    g, name = a.out[1].g, (a.out[1].digest, 0)
    again = lambda S_, g_, **x: run(a.keys, a.keys.request(a.req["prep"], a.req["outs"], (name,), g=g_), whole_leaders(S_, last), entry=ent(), **x)[0]
    out = again(S, g)
    say(f"N = {N}, f = {f}, M = {M}", good(a.out, a.out) == good(out, out) == N and judge(a, a.out, g) == judge(a, out, g) == (0, 0), "both batches pass at all targets, with true lifts")
out = again(S, g, cheat={5: {"xi'": lambda v: (v + 16 * 4096) % Q}})
say("a leader's false value on the reused nonce", good(out, (1, 2, 3, 4)) == 0, "nobody passes")
res = []
for drop in ((), ("rules of use",)):
    false = again(S, (g + 1) % 8, drop=drop)
    res.append(judge(a, false, g)[1] if good(false, false) == 5 else set(false.values()))
say("a reused nonce is named with a false g", res == [{"rules of use"}, 6], "all refuse it, and without 'rules of use', where g comes from the request, all pass on 6 false values of x")


def marked(prog, T):
    """A nonce is free at the signers of its first batch until they open it. An honest signer joins on a free nonce only."""
    def run_(s):
        if s.j in T and s.j not in C2 and s.mem[s.req["carried"][0]].get("mark") != "free":
            raise Stop("not free")
        return prog(s)
    return run_


def opens(a, out, T, msg):
    """A signer marks the nonce spent and sends its term of xi + 8 c s under pads, for a number c. Cheaters keep no marks."""
    c, sent = int.from_bytes(H("c", out[3].digest, msg, size=3), "little") % Q, []
    for j in T:
        nonce = a.keys.mem[j][a.out[j].digest, 0]
        if j in C2 or nonce.get("mark") == "free":
            nonce["mark"] = "spent"
            sent.append(weight(2, 0, j, T) * ((out[j].xi + 8 * c * last[j]) % Q) + Party(a.keys, j, a.req).pads(P, 6, Q, T, "psi", out[j].digest, msg))
    return sum(sent) % Q, c, len(sent)


res, C2, rule = [], (3, 4), ("rules of use",)
for sets, drop in ((((1, 3, 4), (2, 3, 4)), ()), ((S, S), ()), ((S, S), rule), (((1, 3, 4), (3, 4, 5)), rule), (((1, 3, 4), (2, 3, 4)), rule)):
    a = go(5, 2, whole_leaders(S, last), 5, ent())
    g, name = a.out[1].g, (a.out[1].digest, 0)
    for j in S:
        a.keys.mem[j][name]["mark"] = "free"
    outs = [run(a.keys, a.keys.request(a.keys.all, (), (name,), g=g), marked(whole_leaders(T, last), T), drop, entry=ent())[0] for T in sets]
    if any(good(o, o) < 5 for o in outs):
        res.append({o[5] for o in outs if isinstance(o[5], str)})
        continue
    (x, c, _), (y, d, sent) = (opens(a, o, T, m) for o, T, m in zip(outs, sets, (b"m", b"n")))
    res.append((sent, int(((x - y) * pow(8 * (c - d), -1, Q) % Q == key).sum())))
say("a nonce of signers 1, 2, 3 is named for two other sets, beside cheaters 3 and 4", res == [{"rules of use"}, (1, 0), (1, 0), {"not free"}, (3, 6)],
    "all refuse it, one set opens a nonce once, party 5 does not sign on it, and without 'rules of use' the sets 1, 3, 4 and 2, 3, 4 open it, which gives all 6 coefficients of the key")

print("Replies of another form, and requests that lack a salt or preparers")
empty = lambda stage, sent, reply, party: stage == "verdict" and reply.update({v: {W: W.zero(0) for W in e} for v, e in reply.items()})
pair("an empty reply to Verdict on false products", "form", 5, 2, tiny, wrong, move=both(flips, empty))
res = [go(3, 1, tiny, drop=drop, absent=(2, 3), move=lambda stage, sent, reply, party: reply.update({1: np.zeros((0, 4), U)}) if stage == "join" else reply.clear()) for drop in ((), ("form",))]
say("an empty reply to Join", res[0].out[1] == "form" and [x.party[1].log.get("joined") for x in res] == [None, True], "the lone party stops, and goes on without 'form'")


def other_type(stage, sent, reply, party):
    if stage != "join" and ("sigma", 1) in reply.get(1, ()):
        reply[1]["sigma", 1] = reply[1]["sigma", 1].view(np.float64)
pair("the bytes of a reply are handed to one party as another type of number", "form", 5, 2, keygen(S3, 4, loose=True), apart, move=other_type, **small_key)
a, bit = go(5, 2, rounding(n, 2, S3, tags={})), (np.arange(4 * n) == 3).astype(np.uint8)
res = [list(top(a.party, a.out, S3, 0, dict.fromkeys(S3, b"m"), lambda w, tags: (w ^ bit, dict.fromkeys(S3, K.zero(0))), drop)[1].values()) for drop in ((), ("form",))]
say("empty sums for the tags on w1", res == [[False] * 3, [True] * 3], "all signers refuse a false w1, and take it without 'form'")
a = go(5, 2, cores(n, S5, (3, 4, 5), nonce=False), entry=first())
W = read(a, Z, lambda o: o.W)[:, 0]
res = [by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W ^ 8), lambda reply, m: reply.update(dict.fromkeys(S5, R.zero(0))), drop) for drop in ((), ("form",))]
res += [by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W + 16), None, drop) for drop in ((), ("form",))]
say("step 8 by blinds on an empty reply, and on a top that is not reduced", res == [[], list(S5)] * 2, "all signers refuse both, and take both without 'form'")
# An empty reply passes since an array test runs over the values that came. A party that fills it with zeros reads these replies.
zeros = lambda stage, sent, reply, party: stage == "verdict" and reply.update({v: {W: W.zero(1) for W in e} for v, e in reply.items()})
res, tops = [], go(5, 2, rounding(n, 2, S3, tags={}))
for drop in ((), ("form",)):
    res.append(by_blinds(a.party, a.out, S5, dict.fromkeys(S5, W ^ 8), lambda reply, m: reply.update(dict.fromkeys(S5, R.zero(1))), drop))
    res.append(set(go(5, 2, tiny, drop=drop, move=both(flips, zeros)).out.values()))
    res.append(go(3, 1, tiny, drop=drop, absent=(2, 3), move=lambda stage, sent, reply, party: reply.update({1: np.zeros(4, U)})).out[1])
    res.append(list(top(tops.party, tops.out, S3, 0, dict.fromkeys(S3, b"m"), lambda w, tags: (w ^ bit, dict.fromkeys(S3, K.zero(1))), drop)[1].values()))
say("control: the four empty replies filled with zeros", res == [[], {"Verdict"}, "Join", [False] * 3] * 2, "all refuse them, also without 'form'")
res = []
for drop in ((), ("salt",)):
    keys, seen = Keys(5, 2, "no salt"), ({}, {})
    req = keys.request(keys.all) | {"salts": {}}
    for j in keys.all:
        keys.mem[j].clear()  # as after a restart
    out, again = run(keys, req, chain, drop, seen=seen[0])[0], run(keys, req, chain, drop, move=shift("z"), seen=seen[1])[0]
    res.append(set(out.values()) | set(again.values()) if not seen[0] else (seen[0][2][1][1]["u"] ^ seen[1][2][1][1]["u"] == value(B, {j: out[j].w for j in S3}, S3)).mean())
say("a request with no salts for parties that hold none", res == [{"salt"}, 1], f"all refuse it, and without 'salt' it runs twice and {res[1]:.2f} of a hidden wire is read")


def square(s):
    yield from lifted(s, "r", 200, 16)
    return {}


res = []
for p, drop in ((5, ()), (3, ("2f + 1",)), (4, ("2f + 1",)), (5, ("2f + 1",))):  # parties 1 and 2 cheat: they strip their pads from the term of party p, and test each value of the piece that they lack
    keys, seen, few = Keys(5, 2, "few"), {}, (1, 2, p)
    out, party = run(keys, keys.request(few), square, drop, seen=seen)
    if 1 not in seen:
        res.append(out[p])
        continue
    term, rid, part = seen[1][0]["r"][p], party[1].rid, Z.zero(200)
    for c in (1, 2):
        term = plus(Z, term, values(Z, 200, 16, keys.pairs[c, p], (c, p), "pad", 1, rid, "r"), 16)
    for V in keys.sets:
        if p not in V and V != (1, 2):
            part = Z.add(part, Z.sc(weight(1, p, 0, (0,) + V), Z.const(party[2 if 1 in V else 1].piece(V, Z, "src", "r", 200, 16))))
    point = [Z.add(part, Z.sc(weight(1, p, 0, (0, 1, 2)), Z.const(np.full(200, h, np.uint8)))) for h in range(16)]
    fit = np.array([Z.pr(Z.sc(weight(1, 0, p, few), Z.add(x, Z.mul(x, x))), 16) == term for x in point])
    res.append(int(((fit.sum(0) == 1) & (fit.argmax(0) == party[p].piece((1, 2), Z, "src", "r", 200, 16))).sum()))
say("three preparers at f = 2", res == ["request", 0, 0, 200], f"the honest one refuses, and without '2f + 1', where the panel of the square shrinks to three, two cheaters read {res[3]} of 200 hidden pieces under a lifted square beside party 5, and {res[1]} beside party 3 or 4")

print("Which links let the last pair cancel false replies")


def beside(s):
    x, y = yield from par(exact(n, S2)(s), tiny(s))
    return x | y
pair("false products beside an exact sum, whose link comes last", "link in the weights", 3, 1, beside, wrong, runs=6, entry=nine(), cheat={2: {"tree": lambda part, x: cancel(part, x, "z")}}, move=flips)
res = [sum(good(go(3, 1, prog, drop=("link in the weights",), cheat={3: {"tree": lambda part, x: cancel(part, x, ("add", 1, 0))}}, move=shift(("add", 1, 0))).out, S2) == 2 for _ in range(8)) for prog in (late, rounding(n, 2, S2))]
say("control: false carries in round 3 of the rounding", res[0] > 0 and res[1] == 0, f"without 'link in the weights' {res[0]} of 8 runs pass if the link ends after the adder, and {res[1]} of 8 if it runs beside the adder, whose later replies enter the weights")

print("Why g needs a spoil")
b, xi, gaps = 20, np.arange(Q, dtype=np.int32), []
index = lambda x: (-x % 8 << b) + (larger(x) >> 23 - b)
for known in (np.array([x], np.int32) for x in (500000, 3000000, 4190000, 8000000)):
    total, carry = index(xi) + index(known), (index(xi) % 2**b + index(known) % 2**b) >> b
    table, seen, clash = np.zeros((8, 8), np.int64), np.full(Q, -1, np.int8), np.zeros(Q, bool)
    for u in range(8):  # the carry into the top digits is flipped, and t is what the sum of terms holds of the nonce
        g, lie, t = (total >> b) + u & 7, (total >> b) + u + 1 - 2 * carry & 7, (xi + known - u) % Q
        clash[t] |= (seen[t] >= 0) & (seen[t] != 8 * g + lie)
        seen[t] = 8 * g + lie
        table += np.bincount(8 * g + lie, minlength=64).reshape(8, 8)
    gaps.append((len(set(table.sum(0))) == 1, (table.sum(1) - table.max(1)).sum() / (8 * Q) - clash.mean(), min(carry.mean(), 1 - carry.mean())))
mean = np.mean([min(x, 1 - x) for x in index(xi[::4099]) % 2**b / 2**b])
say("a false carry under g", all(u and abs(x - y) < 0.001 for u, x, y in gaps) and abs(mean - 0.25) < 0.01,
    f"the false digit alone is exactly uniform; beside (xi - U) mod q a simulator that sees only the true digit is off by the chance of the rarer carry, {[round(float(x), 2) for _, x, _ in gaps]} at four known summands and {mean:.2f} on average")
print(f"{sum(done)} of {len(done)} checks hold")
sys.exit(0 if all(done) else 1)
