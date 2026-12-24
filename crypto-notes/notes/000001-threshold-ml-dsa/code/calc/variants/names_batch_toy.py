"""A toy of names for cheaters in a batch on seeds (proofs/exact-robust.md, sections 2 and 3, Table 3 and limit 1): keys as wires, tallies, the lock, the search and accounts.

Run:  python3 names_batch_toy.py              (about six minutes)
Seeds, points, pads, covers, words, ties, folds and tallies are real, on small fields and a small program with no nonce and no key. Accounts have rows of degree one, and cuts have four parts.
Signatures and links are ideal, and there is one set-up and one key. A setting is (N, f, M, slots, no fold).
"""
import copy
import sys
from collections import Counter

from _names_batch_play import *

SET, bad, rng = ((4, 1, 4, 2, True), (4, 1, 3, 1, False), (7, 2, 7, 3, True), (7, 2, 6, 2, False), (7, 2, 5, 1, False)), [], random.Random(7)
FLAT, WIDE = (7, 2, 7, 1, True), (7, 2, 6, 1, False)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def base(N, f, M, k, flat):
    keys = Keys(N, f, 1); prep = keys.all[N - M:] if M < N else keys.all
    out, J = run(keys, request(keys, prep, k, flat), program)
    return keys, prep, (("car", (J.pub.g, 0), F, J.pub.out["carry"][0].text()),), J.pub, set(out.values()) == {"ready"} and true_outputs(keys, J.pub)


def start(x):
    keys, prep, car = B[x][:3]
    for j in prep: keys.mem[j][car[0][1]].state = "free"      # the toy frees the carried wire for the next play
    return keys, request(keys, prep, x[3], x[4], car)


def ended(keys, out, J): return "stopped" if set(out.values()) != {"ready"} else "ready" if true_outputs(keys, J.pub) else "false"


def play(x, adv, drop=(), move=None):
    """Gives 'named', 'late', 'framed' or 'nobody' with the path of the dispute, or 'ready', 'false' (all are ready on false outputs) or 'stopped'."""
    keys, req = start(x)
    try: out, J = run(keys, req, program, adv, drop, move)
    except Out as o:
        who = o.named | o.late
        return ("nobody" if not who else "framed" if not who <= set(adv.C) else "named" if o.named else "late"), o.path
    return ended(keys, out, J), []


def on_fill(adv):
    """The lie was told in a bundle of bits, and moves no coordinate that holds a place."""
    if not adv.lie or adv.lie[1][0] != "pack" or adv.lie[1][2] is not K: return False
    (j, name, n, d), P = adv.lie, adv.party[adv.lie[0]]
    return not any(COORD[K.mul(K.L(j, t, P.prep), d)] >> b & 1 for t, b in P.packs[name[1], K].bundles[n])


told = Counter()      # plays with a lie under all rules, by kind, by whether the lie lay on fill, and by whether the batch ended ready
def fired(x, kind, mode, drop=(), make=Cheaters, want=lambda a: True):
    """Draws until the lie is told. A play that ends ready is drawn again only if its lie lay on fill or a rule is dropped."""
    for _ in range(300):
        C = tuple(rng.sample(B[x][1], x[1])); adv = make(B[x][0], C, {C[0]: kind}, mode, rng.random())
        out = play(x, adv, drop)
        if not adv.fired: continue
        if not drop: told[kind, on_fill(adv), out[0] == "ready"] += 1
        if not (out[0] == "ready" and (drop or on_fill(adv))) and want(adv): return out
    return "no play", []


def learn(keys, C, w, v, point):
    """The value of a wire from the points of C and one more."""
    P = lambda c: w.fam.add(w.const, w.fam.total(w.fam.mul(x, keys.know(c, ("point", w.fam, a, w.slot))) for a, x in w.terms.items()))
    return w.fam.at(w.fam.slot(w.slot), {w.fam.pt(v): point, **{w.fam.pt(c): P(c) for c in C}})


def fail(v):
    def move(stage, use, sent, reply, J):
        if (stage, use) == ("commit", "check"): reply[v] = b"another root"
    return move


check("the fields are fields", fields())
B = {x: base(*x) for x in SET + (FLAT, WIDE)}
check("honest batches end ready with true sums, ties, products and gates in %d settings, with a carried wire too" % len(B), all(b[4] and play(x, Quiet())[0] == "ready" for x, b in B.items()))

print("1. One lie, then true answers, answers that keep the gap alive, or answers that move it to true rows")
steps = Counter()
for kind in AT:
    res = Counter()
    for x in SET:
        for mode in ("true", "keep", "divert") if not (x[4] and ("level" in kind or kind == "Open")) else ():
            out, path = fired(x, kind, mode); res[out] += 1; steps.update(set(path))
    check("%s: %s" % (kind, dict(res)), set(res) == {"late" if kind == "silence" else "named"})
fill = {k[0]: n for k, n in told.items() if k[1]}
check("%d more plays ended ready with true outputs, since the lie lay on fill: %s; no other play of %d ended ready, and no lie on fill was named" % (sum(fill.values()), fill, sum(told.values())), all(k[1] == k[2] for k in told))

print("2. Several cheaters, outsiders among them, with random lies and random answers")
res = Counter()
for i in range(150):
    x = SET[i % 5]; C = tuple(rng.sample(B[x][0].all, x[1]))
    adv = Cheaters(B[x][0], C, {j: rng.choice(list(AT)) for j in C}, rng.choice(("mix", "mix", "mix", "noise", "silent", "divert", "reshape", "no account", "no signature")), i)
    out, path = play(x, adv); res[out] += 1; steps.update(set(path))
check("150 plays: %s" % dict(sorted(res.items())), set(res) <= {"named", "late", "ready"} and res["named"] > 60)
ASKED = {"word": "check", "split": "check", "points": "gate", "gamma": "gate", "terms": "gate", "parts": "product", "covers": "product", "pads": "first coin", "places": "exact sum"}      # a question, and a lie that leads to it
more = [fired(SET[3], *x) for x in (("product", "no true signature"), ("gate", "no signature"), ("Join", "no account"), ("Join", "no own statement"), ("product", "no own statement"), ("Join", "no form of values"), ("product", "no form of values"))]
more += [fired(SET[3], kind, how + q) for q, kind in ASKED.items() for how in ("no truth at ", "no form at ", "no gap at ")]
while len(more) < 80 and not all(steps[k] + sum(k in x[1] for x in more) for k in ("point of a set wire", "point of a car wire")): more.append(fired(SET[len(more) % 2], "check", "divert"))
check("%d more plays for rare steps: %s" % (len(more), dict(sorted(Counter(x[0] for x in more).items()))), {x[0] for x in more} <= {"named", "late"})
for x in more: steps.update(set(x[1]))
need = ("halve rows", "levels", "halve a form", "point of a src wire", "point of a set wire", "point of a car wire", "own claim", "tie of a dealer", "pads", "parts", "part against points", "covers", "key against claim", "decoded", "word of Join", "word of the check",
        *["identity at " + q for q in ASKED if q not in ("word", "parts")], *["form at " + q for q in ASKED], "false signature", "false signature on a summary", "no signature", "no account", "commitment", "lock", "form")
check("each step of a dispute ran: " + ", ".join("%s %d" % (k, steps[k]) for k in need), all(steps[k] for k in need))
res = Counter((spot, fired(x, "form", "true", make=type("At", (Cheaters,), {"spots": (spot,)}))[0]) for spot in SPOTS for x in SET[:2] * 2)
check("a malformed message at each of %d kinds of place, 4 plays each: %s" % (len(SPOTS), dict(Counter(k[1] for k in res.elements()))), res == {(spot, "named"): 4 for spot in SPOTS})


def turns(kinds, drop=(), make=Cheaters, cap=12):
    """Two cheaters among seven lie in turn, and a lie that is not told or lies on fill is drawn again.
    Gives the batches lost, and 'ready' if each batch that returned was ready and true and the last one ran among the five others."""
    C, out_, lost = tuple(rng.sample(SEVEN.all, 2)), set(), 0
    for _ in range(cap):
        prep = tuple(j for j in SEVEN.all if j not in out_); liar = next((j for j in C if j in prep), None)
        adv = make(SEVEN, C, {liar: rng.choice(kinds)}, "true", rng.random())
        try: out, J = run(SEVEN, request(SEVEN, prep, len(prep) - 4, len(prep) == 7), program, adv, drop)
        except Out as o:
            out_ |= o.named | o.late; lost += 1
            if not out_ <= set(C): return lost, "framed"
            continue
        if (end := ended(SEVEN, out, J)) != "ready": return lost, end
        if adv.fired and not on_fill(adv): return lost, "not found"
        if liar is None: return lost, "ready"
    return lost, "not out"


SEVEN = Keys(7, 2, 2); res = [turns(("gate", "check", "Join", "product", "lock", "silence")) for _ in range(12)]
check("two cheaters among seven lie in turn: at most %d batches are lost, and then one is ready among five on one slot (%d of 12)" % (max(x[0] for x in res), sum(x[1] == "ready" for x in res)), res == [(2, "ready")] * 12)

print("3. Controls: a move under all rules, and with one rule dropped")
C = (6, 7)
def lock(drop, preimage=lambda J: None):
    """Party 1 gets another root at the last tally and is opened. The others get the given bytes in place of its preimage."""
    def move(stage, use, sent, reply, J):
        fail(1)(stage, use, sent, reply, J)
        if stage == "lock": sent[1] = preimage(J)
    keys, req = start(FLAT); out, J = run(keys, req, program, Quiet(), drop, move)
    w = J.pub.out["carry"][1]; got = learn(keys, C, w, 1, J.party[1].answer(("points", [w]))[0]) == keys.value(w)
    return got, sum(out[j] == "ready" for j in (2, 3, 4, 5)), J.party[2].answer(("points", [w]))
a, b = lock(()), lock(("lock",))
check("lock: one party is failed and opens an output, while %d others hold it as ready (%d with no lock); a party that locked answers %s" % (a[1], b[1], a[2]), a[:2] == (True, 0) and a[2] is None and b[:2] == (True, 4))


def other_view(drop):
    """Cheaters 1 and 2. After round 1 the others hold a false note of party 7, which runs alone to its last commit and is opened. Its claims give all wires, so all true replies and its entry but for the word."""
    keys, req = start(FLAT); bad_, l, fake = (1, 2), 7, bytes(32)
    P = Party(keys, l, req, program, drop); g = P.run(); own = {"step": next(g)}; pts, vals = {}, {}
    ring = lambda a: a[3] if a[0] == "src" else K if a[0] == "set" else a[2]
    def val(w):
        for a in w.terms: vals[a] = vals[a] if a in vals else learn(keys, bad_, W(ring(a), 1, 0, {a: 1}), l, pts[a])
        return w.fam.add(w.const, w.fam.total(w.fam.mul(c, vals[a]) for a, c in w.terms.items()))
    def move(stage, more, sent, reply, J):
        V = J.pub
        if stage == "round" and reply is not None: return
        if stage == "round" and V.r > 1: return {pl.name: sent[pl.senders[0]][pl.name] if pl.kind in ("input", "note") else [pl.fam.add(pl.fam.total(pl.fam.mul(val(u), val(v)) for u, v in x[1][0]), val(x[1][1])) for x in pl.forms] for pl in more}
        if stage == "round":
            true = add_up(V, more, {**sent, l: own["step"][1]}); step = g.send(true)
            while step[0] == "round": step = g.send({pl.name: bytes(32) if pl.shape == 32 else [0] * len(pl.shape) for pl in step[2]})
            atoms = [*P.made, *req["carried"]]; pts.update(zip(atoms, P.answer(("points", [W(ring(a), 1, 0, {a: 1}) for a in atoms]))))
            return {**true, ("lock", l): H("lock", fake)}
        if (stage, more) == ("commit", "check"):
            ghost = copy.copy(V); ghost.j = l; ghost.point = lambda w: w.fam.add(w.const, w.fam.total(w.fam.mul(c, pts[a]) for a, c in w.terms.items()))
            own["entry"] = ([fam.add(fam.total(ghost.split(fam)), fam.mul(fam.L(l, 1, V.prep), P.answer(("word", fam, V.g))[0])) for fam in (K, F)], bytes(32))
        sent[l] = own["step"][1] if more == "join" else H("commit", V.g, l, *own["entry"]) if stage == "commit" else own["entry"] if stage == "reveal" else fake
        if stage == "commit": reply.update(dict.fromkeys(reply, H("root", [sent[j] for j in sorted(sent)])))
        if more == "join": own["step"] = g.send(reply[-1])
    out, J = run(keys, req, program, Quiet(), drop, move, absent=(l,)); w = J.pub.out["carry"][1]
    return sorted({out[j] for j in (3, 4, 5, 6)}), val(w) == keys.value(w) and true_outputs(keys, J.pub)
a, b = other_view(()), other_view(("own digest",))
check("the own digest of a word: an opened batch, whose outputs the cheaters know, ends at %s for the four others; if the opener claims its word under their digest, it ends %s" % (a[0], b[0]), (a, b) == ((["check"], True), (["ready"], True)))


def join(drop):
    keys, req = start(FLAT)
    a, v = Party(keys, 1, req, program, drop), Party(keys, 2, req, program, drop)      # parties 3 to 5 never get the request
    g = a.run(); next(g); m = g.send(b"another root")[1][0]
    try: g.send({})
    except Stop: pass
    word, r = a.word(K, "join"), lambda c, U: stream(keys.seeds[c][U], a.word(K, "join")[2], K, "whole", 4)
    seen = lambda U: next(c for c in C if c not in U)
    if pts := a.pieces():      # party 1 shows its points of the coefficients of the word
        rC = [K.mul(x ^ K.total(K.mul(r(seen(U), U)[t], K.phi(U, 1, 1)) for U in keys.sets if U != C and 1 not in U), K.inv(K.phi(C, 1, 1))) for t, x in enumerate(pts)]
    else:
        assert a.account(((word, K.mul(m[0], K.inv(K.L(1, 1, a.prep)))),)); rC = [0] * 4      # it gives an account only
    x = K.pt(2); part = K.prod(x, *[x ^ K.pt(c) for c in C], K.total(K.mul(c, K.power(x, t)) for t, c in enumerate(rC)))
    mv = K.mul(K.L(2, 1, a.prep), part ^ K.total(keys.part(seen(U), word, 2, U) for U in keys.sets if U != C and 2 not in U))
    g = v.run(); h = next(g)[1]; made = {j: ([mv * (j == 7)], bytes(32)) for j in a.prep if j != 2}
    g.send(H("root", [h if j == 2 else H("commit", v.g, j, *made[j]) for j in a.prep]))
    try:
        step = g.send(made)
        while True: step = g.send({pl.name: bytes(32) if pl.shape == 32 else [0] * len(pl.shape) for pl in step[2]} if step[0] == "round" else b"" if step[0] == "commit" else {})
    except Stop as end: why = str(end)
    w = W(F, 1, 0, {req["carried"][0]: 1}); x = v.answer(("points", [w]))
    return why, x is not None and learn(keys, C, w, 2, x[0]) == keys.value(w) and all(keys.mem[j][req["carried"][0][1]].state == "free" for j in (3, 4, 5))
a, b = join(()), join(("word of Join stays shut",))
check("word of Join: a forged Join ends at '%s' and nothing opens; with the word opened it ends at '%s' and a carried wire opens that 2f + 1 parties hold as free" % (a[0], b[0]), a == ("join", False) and b == ("check", True))


def split(drop):
    keys, req = start(FLAT); out, J = run(keys, req, program, Quiet(), drop, fail(5)); x = B[FLAT][3].out["xi"]
    y0 = J.party[5].answer(("points", [W(F, 1, 0, {req["carried"][0]: 1})])); a = J.party[5].answer(("points", x[2:4]))
    own, live = keys.know(2, ("value", F, *x[1].terms)), all(keys.mem[j][B[FLAT][3].g, 1].state == "free" for j in keys.all)      # cheater 2 is the dealer of x[1]
    return y0 is not None, a is not None and live and (own + learn(keys, (2, 7), x[2], 5, a[0]) + 2 * learn(keys, (2, 7), x[3], 5, a[1])) % p == keys.value(B[FLAT][3].out["carry"][1])
check("a carried residue opens whole only; split into its dealers' values it gives the neighbouring line, which is live", split(()) == (True, False) and split(("atomic carried",)) == (True, True))

x5 = SET[4]
def strip(pair_keys):
    """With the keys of the honest pairs, the messages for a kept product of a live batch leave few values of a hidden factor."""
    keys, req = start(x5); out, J = run(keys, req, program); pl, (a, b, _) = J.pub.places["product",], J.pub.out["prod"]
    mu = src(J.pub.rid, ("mask", ("product",)), F, "small", 1)[0]; seen = lambda U: next(c for c in C if c not in U)
    key = lambda j, l: pair_keys.get((min(j, l), max(j, l))) or keys.key(max(j, l), (min(j, l), max(j, l)))
    term = {j: (J.sent["round", 2][j]["product",][0] - sum((1 if j < l else -1) * stream(key(j, l), ("pad", 2, pl.g, pl.name), F, "small", 1)[0] for l in pl.senders if l != j)) * F.inv(F.L(j, 1, pl.senders)) % p for j in (3, 4, 5)}
    def pts(w):
        atom = next(iter(w.terms)); k = {U: keys.piece(seen(U), atom, U) for U in keys.sets if U != C}
        own = {j: sum(x * F.phi(U, 1, j) for U, x in k.items() if j not in U) for j in term}
        return lambda v: {j: (own[j] + (v - sum(k.values())) * F.phi(C, 1, j)) % p for j in term}
    A, Bs, M = pts(a[0]), pts(b[0]), pts(mu); M0, left = M(0), set()
    for a0 in (t for t in range(p) if t * t % p == J.pub.places["square",].e[0]):
        for b0 in range(p):
            u, v = A(a0), Bs(b0); m = {(u[j] * v[j] + v[j] * v[j] + u[j] - term[j] - M0[j]) * F.inv(F.phi(C, 1, j)) % p for j in term}
            if len(m) == 1: left.add(b0)
    return set(out.values()) == {"ready"} and keys.value(b[0]) in left, len(left)


def keys_of(drop, split, every=False):
    def move(stage, more, sent, reply, J):
        if stage == "round" and J.pub.r == 1 and split:
            for j in (3, 4, 5): reply[j] = {**reply[j], ("lock", 7): bytes([j]) * 32}
        if (stage, more) == ("commit", "check"): reply.update(dict.fromkeys((3, 4, 5), b"another root"))
    keys, req = start(x5); out, J = run(keys, req, program, Quiet(), drop, move); got = {}
    for j, l in combinations((3, 4, 5), 2):
        for pl in [J.pub.places["product",]] if not every else [pl for pl in J.pub.places.values() if pl.kind not in ("input", "note")]:
            q = ("pads", pl.name, pl.fam, 0)
            one, two = (J.party[x].sign((j, l), q, (J.party[x].answer(q) or {}).get(j + l - x)) for x in (j, l))
            x = key_points(keys, 1, (j, l), one, two, drop)      # one honest point and those of C fix the key
            got[j, l] = got.get((j, l)) or x and tuple(learn(keys, C, W(K, 1, 0, {w[2]: 1}), 1, v) for w, v in zip(keys.key_wires((j, l)), x))
    return {pair: k if k == keys.key(pair[0], pair) else None for pair, k in got.items()}      # only true keys count
for rule, how in (("two signatures", False), ("digest in claims", True)):
    a, b = keys_of((), how), keys_of((rule,), how); c = strip(b) if all(b.values()) else (False, 0)
    check("%s: %d keys of honest pairs open; with the rule dropped %d, which leave %d of 1021 values of a factor in a live batch" % (rule, sum(map(bool, a.values())), sum(map(bool, b.values())), c[1]), not any(a.values()) and c[0] and c[1] <= 4)
a = [keys_of(d, False, True) for d in ((), ("own places",), ("form of a signed claim",), ("own places", "form of a signed claim"))]; c = strip(a[3]) if all(a[3].values()) else (False, 0); a = [sum(map(bool, x.values())) for x in a]
check("claims on all places: %d keys of honest pairs open; %d if parties sign at places that they did not send, %d if holders take any value, %d with both, which leave %d of 1021 values" % (*a, c[1]), a == [0, 0, 0, 3] and c[0] and c[1] <= 4)


def twice(drop):
    keys, prep = B[x5][:2]; req = dict(request(keys, prep, 1, False), salts=dict.fromkeys(prep))
    for j in prep: del keys.mem[j]["salt"]
    try: out, first = run(keys, req, program, Quiet(), drop)
    except Out: return "refused"
    w, P = first.pub.out["carry"][1], run(keys, req, program, Quiet(), drop, fail(3))[1].party[3]
    return "shown" if ended(keys, out, first) == "ready" and learn(keys, C, w, 3, P.answer(("points", [w]))[0]) == keys.value(w) else "hidden"


def earlier(drop):
    """A failed party is asked for its point of a live wire of an earlier batch."""
    keys, req = start(x5); w = B[x5][3].out["carry"][1]
    x = run(keys, req, program, Quiet(), drop, fail(3))[1].party[3].answer(("points", [w]))
    return "refused" if x is None else "shown" if learn(keys, C, w, 3, x[0]) == keys.value(w) else "hidden"


def made_up(drop, false):
    """A failed party is asked for points and accounts on a wire under the name of its batch, or on a carried wire, with the terms of a live one."""
    keys, req = start(x5); w = B[x5][3].out["carry"][1]
    if false: req["carried"] = (req["carried"][0][:3] + (w.text(),),)
    try: P = run(keys, req, program, Quiet(), drop, None if false and not drop else fail(3))[1].party[3]
    except Out: return "refused"
    x = P.answer(("points", [W(F, 1, w.const, {("x", P.rid, F, (0, w.text()[1])): 1})])) or []
    y = [c for c in range(p) if P.account(((("point", F, req["carried"][0] if false else ("car", P.rid, F, w.text()), 1), c),))]
    return "%d shown" % sum(learn(keys, C, w, 3, v) == keys.value(w) for v in x + y)
a = [twice(()), twice(("own salt",))]
check("the own salt: a request with no salts is %s, and with no test the batch runs twice and a ready wire is %s" % tuple(a), a == ["refused", "shown"])
a = [earlier(()), earlier(("own wires",)), made_up((), False), made_up(("basic wires",), False), made_up((), True), made_up(("text of a carried wire",), True)]
check("wires of the own program: a claim on a live wire of an earlier batch is %s, and with no test the wire is %s; made-up wires: %s, with no test %s; a carried wire with other terms: %s, with no test %s" % tuple(a),
      a == ["refused", "shown", "0 shown", "2 shown", "refused", "1 shown"])


def foreign(drop):
    """A failed party is asked for points and accounts on two wires of its program, and on three under the name of its batch with another label, shift or count. Gives how many questions it serves."""
    keys = Keys(7, 2, 3); P = run(keys, request(keys, keys.all[2:], 1, False), program, Quiet(), drop, fail(3))[1].party[3]
    (bit,), (drawn,) = P.out["fixed"][0][0].terms, P.out["xi"][0].terms
    served = lambda fam, a: (P.answer(("points", [W(fam, 1, 0, {a: 1})])) is not None) + (P.account(((("point", fam, a, 1), keys.know(3, ("point", fam, a, 1))),)) is not None)
    other = ((F, drawn[:2] + ("x",) + drawn[3:]), (K, bit[:4] + (bit[4] + 1,) + bit[5:]), (F, drawn[:5] + (CAP + 1,) + drawn[6:]))
    huge = drop or P.answer(("points", [W(F, 1, 0, {drawn[:5] + (2**40,) + drawn[6:]: 1})]))      # not asked with no test, where it would draw 2^40 values
    return served(K, bit) + served(F, drawn), sum(served(*x) for x in other), huge
a, b = foreign(()), foreign(("own program",))
check("own program: a failed party serves %d of 4 questions on its wires, %d of 6 on wires that it did not make (%d with no test), and answers %s on a count of 2^40" % (*a[:2], b[1], a[2]), a == (4, 0, None) and b[:2] == (4, 6))


def through_account(j, drop, fam=F, atom=None):
    """An account of j on a wire, by default a live one. A cheater or an outsider j signs the summary, and for an honest j it is forged. Gives whether the answers show the wire."""
    keys = B[x5][0]; atom = atom or ("car", "live", F, B[x5][3].out["carry"][1].text()); st = ((("point", fam, atom, 1), 0),)
    sig = keys.sign(j, "account", summary(keys, j, st)) if j in C or j not in keys.all else (j, ("account", summary(keys, j, st)))
    got = {l: account_value(keys, l, j, st, sig, drop) for l in (1, 2, 3)}
    if None in got.values(): return "no answer"
    sm = summary(keys, j, st); c = fam.inv(stream(sm, "weights", fam, "whole", 1)[0])
    veil = lambda l: 0 if "veil" in drop else fam.total(fam.mul(stream(keys.seeds[next(c for c in C if c not in U)][U], ("veil", j, sm), fam, "whole", 1)[0], fam.phi(U, 1, l)) for U in keys.sets if j in U and l not in U and U != C)
    return "shown" if fam.mul(c, fam.at(0, {fam.pt(l): fam.sub(v, veil(l)) for l, v in got.items()})) == keys.value(W(fam, 1, 0, {atom: 1})) else "hidden"
a = [through_account(7, ()), through_account(7, ("veil",)), through_account(4, ()), through_account(4, ("signature of an account",))]
check("veil: a live wire under a cheater's account is %s, and %s with no veil; signature: a forged summary gets %s, and with no test the wire is %s" % tuple(a), a == ["hidden", "shown", "no answer", "shown"])
a, b = (Counter(through_account(j, d, *x) for j in (0, 8) for x in [(), *[(K, w[2]) for w in B[x5][0].key_wires((3, 4))]]) for d in ((), ("the prover is a holder",)))
check("the prover is a holder: accounts under the keys 0 and 8, outside the profile, on a live wire and the four parts of the key of an honest pair: %s; with no test %s" % (dict(a), dict(b)), a == {"no answer": 10} and b == {"shown": 10})


def past_veil(fam, atom, slot, drop):
    """Cheater 7 reads a wire in a slot that may fall on the place of cheater 6. Two answers then split the hidden piece from the veil."""
    keys = B[x5][0]; st = ((("point", fam, atom, slot), 0),); sm = summary(keys, 7, st); sig = keys.sign(7, "account", sm)
    c, seen, y = stream(sm, "weights", fam, "whole", 1)[0], lambda U: next(x for x in C if x not in U), {}
    known = [U for U in keys.sets if U != C]
    for l in (1, 2):
        if (v := account_value(keys, l, 7, st, sig, drop)) is None: return "no answer"
        veil = fam.total(fam.mul(stream(keys.seeds[seen(U)][U], ("veil", 7, sm), fam, "whole", 1)[0], fam.phi(U, 1, l)) for U in known if 7 in U and l not in U)
        y[l] = fam.sub(fam.sub(v, veil), fam.mul(c, fam.add(keys.const(st[0][0]), fam.total(keys.part(seen(U), st[0][0], l, U) for U in known if l not in U))))
    a, b = ({l: fam.phi(C, t, l) for l in y} for t in (slot, 1)); det = fam.mul(c, fam.sub(fam.mul(a[1], b[2]), fam.mul(a[2], b[1])))
    if not det: return "hidden"
    got = fam.total([keys.const(st[0][0]), fam.mul(fam.sub(fam.mul(y[1], b[2]), fam.mul(y[2], b[1])), fam.inv(det)), *[keys.piece(seen(U), atom, U) for U in known]])
    return "shown" if got == keys.value(W(fam, 1, 0, {atom: 1})) else "hidden"


def served(st, drop): keys = B[x5][0]; return account_value(keys, 1, 7, st, keys.sign(7, "account", summary(keys, 7, st)), drop) is not None
live, whole = ("car", "live", F, B[x5][3].out["carry"][1].text()), lambda d: " or ".join(sorted({past_veil(K, w[2], 0, d) for w in B[x5][0].key_wires((3, 4))}))
a = [[past_veil(F, live, 1, d), past_veil(F, live, -5, d), whole(d)] for d in ((), ("slots",))]
check("slots: a live wire in slot 1 is %s, on the place of a cheater it gets %s, and the four parts of the key of an honest pair %s; with no test: %s, %s, %s" % (*a[0], *a[1]), a == [["hidden", "no answer", "no answer"], ["hidden", "shown", "shown"]])
row = lambda fam, ring, n: (("point", fam, ("src", b"", "x", ring, "small", n, 0, ()), 1), 0)
odd = ((row(F, F, 1), row(K, K, 1)), (row(F, K, 1),), ((("point", F, ("car", "x", F, (0, ((row(K, K, 1)[0][2], 1),))), 1), 0),), (row(F, F, CAP + 1),), (row(F, F, 1),) * (CAP + 1))
a = [sum(served(st, d) for st in odd) for d in ((), ("rings",), ("caps",))]
check("rings and caps: %d of 5 summaries with two rings or over a cap are served (%d with no test of rings, %d with no caps); one within the rules is served" % tuple(a), a == [0, 3, 2] and served((row(F, F, CAP),) * CAP, ()))


def other_leaders(V, drop):
    """Both leaders of a line of a ready batch are corrupt, so the value of their set is its one hidden summand. Leader 3 describes its digits as a value of the set V. Gives how many of ten digits show."""
    keys, lead = B[x5][0], (3, 4); seen = lambda U: next(x for x in lead if x not in U); got = 0
    for w in B[x5][3].out["fixed"][0]:
        (atom,) = w.terms; st = ((("point", K, atom[:3] + (V,) + atom[4:] + (lead,), 1), 0),); sm = summary(keys, 3, st); sig, y = keys.sign(3, "account", sm), {}
        for l in (1, 5):
            if (v := account_value(keys, l, 3, st, sig, drop)) is None: return "no answer"
            y[l] = v ^ K.total(K.mul(stream(keys.seeds[seen(U)][U], ("veil", 3, sm), K, "whole", 1)[0], K.phi(U, 1, l)) for U in keys.sets if 3 in U and l not in U and U != lead)
        a, b = ({l: K.phi(U, 1, l) for l in y} for U in (V, lead)); det = K.mul(stream(sm, "weights", K, "whole", 1)[0], K.mul(a[1], b[5]) ^ K.mul(a[5], b[1]))
        got += bool(det) and K.mul(K.mul(y[1], b[5]) ^ K.mul(y[5], b[1]), K.inv(det)) == keys.value(w)
    return "%d of 10 shown" % got
a = [other_leaders((3, 4), ()), other_leaders((5, 6), ()), other_leaders((5, 6), ("leaders under a value of a set",))]
check("the leaders under a value of a set: digits of a hidden summand under their own set: %s; under another set: %s, and with no test %s" % tuple(a), a == ["0 of 10 shown", "no answer", "10 of 10 shown"])


class Framers(Cheaters):
    """They move a gap to the own claim of an honest dealer, and shift their points along a polynomial that is zero at two honest places."""
    asked = None      # the honest parties whose points the coordinator fits, if not all
    def hook(s, j, name, x):
        if name != "check": return x
        P = s.party[j]; s.row = next(i for i, r in enumerate(P.rows[K]) if r.origin == ("own", 1)); s.shift = {**getattr(s, "shift", {}), j: K.mul(K.pt(j) ^ K.pt(2), K.pt(j) ^ K.pt(3))}
        return [x[0] ^ K.prod(K.L(j, 1, P.prep), P.point(P.ck[K].blind[0]), P.ck[K].w[s.row], s.shift[j]), x[1]]

    def answer(s, q, ans, ctx):
        if s.asked: ctx.judge.from_ = s.asked + s.C
        for j in s.C:
            if ctx.gap and (g := ctx.gap(j, ans[j])):
                k, c = (next(i for i, r in enumerate(q[2]) if s.row in r), 1) if q[0] == "terms" else ctx.knobs(j, ans[j])[0]
                ans[j][k] ^= K.mul(g, K.inv(c))
        return ans
a, b, c = (play(FLAT, type("Fit", (Framers,), {"asked": x})(B[FLAT][0], C, {}, "keep", 1)) for x in (None, (2, 3, 4), (2, 3)))
check("fit tests on all preparers: %s; on 2f + 1 parties: %s; on 2f parties: %s at '%s'" % (a[0], b[0], c[0], c[1][-1]), (a[0], b[0], c[0]) == ("named", "named", "framed"))

apart = lambda adv: (lambda P: adv.C[0] not in P.places["level", K, 1].senders)(adv.party[adv.C[0]])
a, b = fired(WIDE, "first level", "keep"), fired(WIDE, "first level", "keep", ("one panel",), want=apart)
check("one panel for all levels: %s; with a panel for each level: %s" % (a[0], b[0]), (a[0], b[0], b[1][-1]) == ("named", "nobody", "stuck"))
end = lambda x: "%s at '%s'" % (x[0], x[1][-1])
a, b = (Counter(end(fired(x, kind, "neighbour", d)) for x in (SET[0], SET[2], SET[3]) for kind in ("gate", "open", "product", "square")) for d in ((), ("other places",)))
check("parts of other places at a packed place: the error goes into the part of a neighbour: %s; if only the wires of the false row are fitted: %s" % (dict(a), dict(b)), a == {"named at 'part against points'": 12} and b == {"nobody at 'stuck'": 12})
a, b = (Counter(end(fired(x, "Open", "true", d)) for x in (SET[1], SET[3], SET[4]) * 2) for d in ((), ("test after the fit",)))
check("X is tested after its fit: a lie at Open: %s; with no test after the fit: %s" % (dict(a), dict(b)), a == {"named at 'identity at pads'": 6} and b == {"nobody at 'stuck'": 6})


class Rush(Cheaters):
    def rush(s, use, sent):
        for i, fam in enumerate((K, F) if use == "check" else ()): m = sent[s.C[0]][0]; m[i] = fam.sub(m[i], fam.total(x[0][i] for x in sent.values()))
a, b = fired(SET[2], "gate", "true", make=Rush), fired(SET[2], "gate", "true", ("commit",), Rush)
check("commitments: a cheater that cancels the sum is %s; with none the batch ends %s" % (a[0], b[0]), (a[0], b[0]) == ("named", "false"))
a, b = turns(("gate",), ("commit",), Rush), turns((None,), cap=2)
check("lies in turn: with no commitments a play ends '%s', and with no lie '%s'; neither counts" % (a[1], b[1]), (a, b) == ((0, "false"), (0, "not out")))
a, b = (Counter(fired(SET[2], "Join", "keep", d)[0] for _ in range(6)) for d in ((), ("2f + 1 values",)))
check("2f + 1 values that fit: %s; any f + 1 values: %s" % (dict(a), dict(b)), set(a) == {"named"} and b["framed"] > 0)
void = lambda adv: any(P.void for P in adv.party.values())
a, b = fired(x5, "square", "true", want=void), fired(x5, "square", "true", ("run on",), want=void)
check("a failed public test voids the outputs and the batch runs on: %s; if parties stop there: %s" % (a[0], b[0]), (a[0], b[0]) == ("named", "framed"))


class Long(Cheaters):
    """A false tie, under a note of four integers outside the ring that fit both the residues and the link."""
    def hook(s, j, name, x):
        if name != ("e", j) or j not in s.fired: return super().hook(j, name, x)
        c = next(c for n, c in s.party[j].dealers[j].sets if n.name == s.delta[j][0]); e, carry = [], 0
        for t, a in enumerate(x):
            d = (a - (c >> 10 * t & 1023) * s.delta[j][1]) % p
            e.append(next(a - p * m for m in range(1024) if (a - p * m + carry - d) % 1024 == 0)); carry = (e[-1] + carry - d) // 1024
        return e + [-carry]


def relayed(drop):
    keys, req = start(SET[1]); out, J = run(keys, req, program, Long(keys, (2,), {2: "bits with a fitted note"}, "true", 1), drop, lambda *a: None)
    return out[3], out[3] == "ready" and not true_outputs(keys, J.pub)
a, b = ([fired(x, "bits with a fitted note", "true", d, Long)[0] for x in SET[:2]] + [relayed(d)] for d in ((), ("form of messages",)))
check("form of messages: a false tie under a note outside its ring is %s, and parties that get this note stop at '%s'; with no test the batch ends %s, also through a coordinator that does not judge" % (a[0], a[2][0], b[0]),
      a == ["named", "named", ("form", False)] and b == ["false", "false", ("ready", True)])
a, b = ([end(fired(SET[x], kind, "no gap at " + q, d)) for x, kind, q in ((1, "product", "pads"), (0, "product", "covers"), (1, "check", "split"))] for d in ((), ("form of claims",)))
check("form of claims: one entry more at pads, covers or split: %s; with no test: %s" % (a, b), a == ["named at 'form at %s'" % q for q in ("pads", "covers", "split")] and b == ["nobody at 'stuck'"] * 3)
a, b = ([fired(SET[1], kind, "no own statement", d)[0] for kind in ("Join", "product")] for d in ((), ("statement under a signature",)))
check("statement under a signature: a valid signature on another summary or value: %s; with no test: %s" % (a, b), a == ["late", "named"] and b == ["nobody"] * 2)


def short(drop):
    adv = type("Short", (Cheaters,), {"value": lambda s, l, x, fam: x[1:]})(B[x5][0], (2, 3), {3: "Join"}, "keep", 1)
    try: out, path = play(x5, adv, drop); return "%s at '%s'" % (out, path[-1])
    except IndexError: return "the coordinator breaks off"
a, b = short(()), short(("form of values",))
check("form of values: holders answer an account with no value: %s; with no test %s" % (a, b), (a, b) == ("named at 'decoded'", "the coordinator breaks off"))

print("4. Faults of limit 1, under all rules: a copied process, and bytes of a lock that are known or repeat")
def copied():
    """A copy of party 1 is taken before its pass. All lock and are ready, and the copy opens."""
    twin = []
    def move(stage, use, sent, reply, J):
        if (stage, use) == ("reveal", "check"): twin.append(copy.copy(J.party[1]))
    keys, req = start(FLAT); out, J = run(keys, req, program, Quiet(), (), move); w = J.pub.out["carry"][1]
    return ended(keys, out, J), J.party[1].answer(("points", [w])), learn(keys, C, w, 1, twin[0].answer(("points", [w]))[0]) == keys.value(w)
a = copied()
check("a copy locks and opens one batch: the batch ends %s, the process that locked answers %s, and its copy shows an output" % a[:2], a == ("ready", None, True))


def resumed(times):
    """Party 1 gets a false reply, and nobody gets the last root. A copy of party 1 takes up this tally once or twice. The first of two shows its entry, and made-up entries of all others cancel it."""
    twin, m = [], [0, 0]
    def move(stage, more, sent, reply, J):
        if stage == "round" and ("top",) in reply[1]: reply[1] = {**reply[1], ("top",): [1 - e for e in reply[1]["top",]]}
        if (stage, more) == ("commit", "check"): twin.append(J.party[1]); raise Out()
    keys, req = start(FLAT)
    try: run(keys, req, program, Quiet(), (), move)
    except Out: pass
    if times == 2: P = copy.copy(twin[0]); g = P.tally("check", P.entry("check")); next(g); m = g.send(bytes(32))[1][0]
    P = copy.copy(twin[0]); g = P.tally("check", P.entry("check")); h = next(g)[1]
    made = {j: ([K.sub(0, m[0]), F.sub(0, m[1])] if j == 7 else [0, 0], bytes(32)) for j in P.prep if j != 1}
    g.send(H("root", [h if j == 1 else H("commit", P.g, j, *made[j]) for j in P.prep]))
    try: g.send(made)
    except StopIteration as x: return "passes" if x.value else "fails"
a = resumed(1), resumed(2)
check("a tally on a false view, with no entry of another honest party: after one resumption the party %s, and after two it %s" % a, a == ("fails", "passes"))
def seen(drop): keys, req = start(FLAT); x = run(keys, req, program, Quiet(), drop)[1].sent["lock", None][1]; return lock(drop, lambda J: x)      # the preimage of an earlier batch
a = [lock((), lambda J: J.party[1].secret), seen(()), seen(("fresh bytes of the lock",))]
check("bytes of the lock: one party opens an output, while %d others hold it as ready if its bytes are read; on its preimage of an earlier batch %d, and %d if its bytes repeat" % tuple(x[1] for x in a), [x[:2] for x in a] == [(True, 4), (True, 0), (True, 4)])
sys.exit(1 if bad else 0)
