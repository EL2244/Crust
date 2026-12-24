"""The eight moves of the first table of section 8 of proofs/seed-engine-adaptive.md, played against the protocol, each beside a control in which the gain shows.

Run: python3 engine_adaptive_moves.py        (about two minutes)
Each party runs on its own seeds, pair keys and memory. A fall hands these over with all replies, and the adversary then runs the code of this party again on any request, replies and copies.
Moves 1 and 2 are runs of Yedoma at full size on dealt keys and batches (_exact_group.py). Moves 3 to 6 and 8 are short programs on the engine (_seed_engine.py), with real Join, pads, link and Verdict.
Pair keys are given. Move 7 runs on values (_exact_seeds_lead.py), where the engine is ideal and a fall shows the seeds of all sets that lack the party.
Plays read true values to pick attempts, messages and names, in place of many more runs. Judges read true values. What a reduction shows at a fall is played in engine_adaptive_sign.py.
"""
import sys
from itertools import combinations

import _exact_seeds_plays as ideal
from _exact_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


class Process:
    """One party on its own keys. msg is what it has sent last, and out what it ended with."""
    def __init__(s, keys, j, req, make, drop=(), kind=Party, mem=None, seeds=None, **more):
        mem = keys.mem[j] if mem is None else mem; s.args, s.start, s.replies, s.out = (keys, j, req, make, drop, kind), copy.deepcopy(mem), [], None
        own = Box(N=keys.N, f=keys.f, kid=keys.kid, sets=keys.sets, seeds={j: seeds or keys.seeds[j]}, pairs={k: x for k, x in keys.pairs.items() if j in k}, mem={j: mem})
        s.j, s.party = j, kind(own, j, req, drop, **more); s.run = make(s.party); s.give(None)
    def give(s, reply):
        s.replies.append(reply)
        try: s.msg = s.run.send(reply)
        except (Stop, StopIteration) as end: s.msg, s.out = None, end.value if isinstance(end, StopIteration) else str(end)
    def fall(s, req=None, replies=None, approve=None, **more):
        """The adversary runs this party again from its memory at the start."""
        keys, j, old, *rest = s.args; mem = copy.deepcopy(s.start); mem.get("approved", set()).add(approve)
        new = Process(keys, j, req or old, *rest, mem=mem, **more)
        for r in s.replies[1:] if replies is None else replies: new.give(r)
        return new
    passed = property(lambda s: s.out is not None and not isinstance(s.out, str))


def add(procs):
    """The sums of the messages that these processes have sent last: one reply for all, or one for each target."""
    sent = {x.j: x.msg for x in procs if x.msg is not None}; first = next(iter(sent.values()))
    if isinstance(first, list): return {t.name: add_up(t, [y.msg for m in sent.values() if isinstance(m, list) for y in m if y.name == t.name and y.msg is not None]) for t in first}
    if not isinstance(next(iter(first.values())), dict): return {v: np.bitwise_xor.reduce([m[v] for j, m in sent.items() if j != v] + [np.zeros(4, U)]) for v in sent}
    return {x.j: {W: W.total(np.concatenate([m[x.j][W] for m in sent.values() if isinstance(m, dict) and x.j in m] + [W.zero(1)])) for W in x.party.log["own"]} for x in procs if x.msg is not None}
def go(procs, rounds=999, move=None):
    while rounds and any(x.msg is not None for x in procs):
        live = [x for x in procs if x.msg is not None]; told, rounds = add(live), rounds - 1; public = isinstance(live[0].msg, list)
        if move and public: move(told)
        for x in live: x.give(told if public else told[x.j])
    return procs
def zeros(told): told.update({k: 0 * e for k, e in told.items() if k[0] == "mark"})
def both(name, rule, tries, play, text):
    kept, lost = (sum(bool(play(d)) for _ in range(tries)) for d in ((), (rule,)))
    say(name, kept == 0 and lost == tries, f"{text}: {kept} of {tries} under all rules, {lost} without '{rule}'")


# ---- moves 1 and 2: runs of Yedoma
class Signer(Runner):
    """Two more rules that a play may drop: all of O send Shift, and messages of places go under pads."""
    def panel(s, name, size): return (1, 3, 4) if name[0] == "shift" and "Shift from all" in s.drop else super().panel(name, size)
    def pads(s, ring, n, mod, group, *label): return super().pads(ring, n, mod, () if label[0] == "pad" and "pads" in s.drop else group, *label)
class Pool:
    def __init__(s, N, f, seed): s.g, s.left = Group(N, f, seed), []
    def take(s, fit=lambda a: True):
        while True:
            if not s.left: s.left = list(zip(*s.g.batch(30, 30)))
            a, gate = s.left.pop(); x = fit(a)
            if x: return a, gate, x
    def start(s, j, a, gate, m, O, S, drop):
        if j in S: s.g.keys.mem[j]["approved"].add(m)
        return Process(s.g.keys, j, s.ask(a, gate, m, O, S), lambda x: x.go(signer(s.g.pub)), drop, Signer)
    def ask(s, a, gate, m, O, S): return dict(kid=s.g.keys.kid, prep=O, outs=(), S=S, M=m, attempt=a, gate=gate, fix={"no fold": False})
    def top(s, a): return bits(s.g.true[a].w1, 4).ravel()
    def valid(s, x, m): return x.passed and s.g.verify(s.g.signature(x.out), m)
three, four = Pool(3, 1, 11), Pool(4, 1, 12)
def two(pl): return lambda a: (lambda m: all(m) and m)((pl.g.find(a, "sign"), pl.g.find(a, "sign", start=50)))
bit = lambda w: H("pick", w)[0] & 1

def grind(pl, a, top):
    """A message whose challenge hash on these high bits starts with eight zero bits, and on which the attempt signs."""
    W = word(top.reshape(4, -1))
    return next(m for m in (b"g%d" % i for i in range(10**6)) if challenge(message_rep(pl.g.pub.pk, m), W)[0] == 0 and pl.g.stock(a, m).why == "sign")
def later(drop, first=False):
    """Among four, all online, parties 1 and 2 send Top on a first request. Party 1 falls, and parties 3 and 4 take a second request, whose message is ground on w1, or with 'first' the first one."""
    a, gate, m = four.take(four_signs); O = (1, 2, 3, 4); x = [four.start(j, a, gate, m, O, (1, 2), drop) for j in (1, 2)]; W = add(x); seen = (W[("top",)] == four.top(a)).all()
    if first: return seen and four.valid(go(x + [four.start(j, a, gate, m, O, (1, 2), drop) for j in (3, 4)])[3], m)
    m = grind(four, a, W[("top",)]); req = four.ask(a, gate, m, O, (1, 3)); y = [four.start(j, a, gate, m, O, (1, 3), drop) for j in (3, 4)] + [x[0].fall(req, [], m)]
    closed, judge = (add(y)[("top",)] == four.top(a)).all(), x[1].fall(req, []); y.append(x[1]); true = []      # judge: a copy of party 2 on the second request, which gives true sums
    for name in (("top",), ("fetch", "w"), ("shift", "w"), ("mark", "w")):
        told = add(y) if name != ("top",) else W; true.append((told[name] == add(y[:3] + [judge])[name]).all()); zeros(told)
        for t in y + [judge]: t.give(told)
    go(y, move=zeros)
    return seen and closed, true[2], y[0].out
four_signs = lambda a: four.g.find(a, "sign")
r = [later(d) for d in ((), (), ("Shift from all",), ("Shift from all",))]
say("1, split the request, see w1, then corrupt one side", r == [(True, False, "check 1")] * 2 + [(True, True, "check 1")] * 2 and later((), True),
    "w1 shows on the first request, and after the fall Top closes on the second too. Under all rules the sum for Shift is false there, and without 'Shift from all' Shift opens on a message that was ground on w1. Check 1 stops both, and the first request signs")
def split(drop):
    """Among three, parties 1 and 2 send Top, each on a request of its own. The sum picks the side that stays, the other side falls, and party 3 joins."""
    a, gate, ms = three.take(two(three)); O, S = (1, 2, 3), (1, 2); x = [three.start(j, a, gate, m, O, S, drop) for j, m in zip(S, ms)]; W = add(x)[("top",)]
    i = bit(W); y = go([three.start(3, a, gate, ms[i], O, S, drop), x[i], x[1 - i].fall(three.ask(a, gate, ms[i], O, S), [], ms[i])])
    return (W == three.top(a)).all(), three.valid(y[0], ms[i]), bit(three.top(a)) == i
a, b = ([sum(x) for x in zip(*[split(d) for _ in range(8)])] for d in ((), ("digest in pads",)))
say("  unlike requests at the senders of Top", a[:2] == [0, 8] and a[2] < 8 and b == [8] * 3,
    f"before the fall the sum is w1 in {a[0]} of 8 runs under all rules and in {b[0]} without 'digest in pads'; all runs sign on the request of the side that stays, and this is the side that a hash of w1 picks in {a[2]} and {b[2]} runs")
def ground(drop, victim):
    """Among four with any three online, parties 1 and 2 take a first request. One party falls, and the message of a second request is ground on the sum for Top."""
    g, O = four.g, (1, 2, 3); a, gate, _ = four.take(four_signs); x = [four.start(j, a, gate, b"first", O, (1, 2), drop) for j in (1, 2)]
    third = Process(g.keys, 3, four.ask(a, gate, b"first", O, (1, 2)), lambda y: y.go(signer(g.pub)), drop, Signer, mem=g.snapshot(3)) if victim == 3 else None      # party 3 falls before it starts
    W = add(x + [third] * (victim == 3))[("top",)]; m = grind(four, a, W); req = four.ask(a, gate, m, (1, 3, 4), (3, 4) if victim == 3 else (1, 3))
    y = [four.start(4, a, gate, m, req["prep"], req["S"], drop)] + ([x[0].fall(req, [], m), four.start(3, a, gate, m, req["prep"], req["S"], drop)] if victim == 1 else [third.fall(req, [], m), four.start(1, a, gate, m, req["prep"], req["S"], drop)])
    go(y, move=zeros); return four.valid(y[0], m) and y[0].out.ct[0] == 0 if victim == 1 else ((W == four.top(a)).all(), y[2].out, y[0].out)
both("  a second online set that leaves out the sender that stays", "Top from all", 2, lambda d: ground(d, 1), "with S as senders of Top for a free O, a sender falls after w1 has shown, and the attempt signs a message whose hash was ground on w1")
say("  control", all(ground((), 3) == (True, "request", "check 1") for _ in range(2)), "under all rules the third sender falls and w1 shows; then the second online set holds a party that has taken the attempt and refuses, and the run stops at check 1")

def held(drop):
    """Among four, party 4 holds back its message at Shift, and then falls. The form has degree two, so three points fix its value. Gives whether the three messages give it, and whether the run signs after the fall."""
    a, gate, m = four.take(four_signs); O = (1, 2, 3, 4); x = go([four.start(j, a, gate, m, O, (1, 2), drop) for j in O], 2); true = add(x)["shift", "w"]
    early = value(N_, {y.j: N_.mul(y.msg[0].msg, N_.inv(weight(3, 0, y.j, O))) for y in x[:3]}, O[:3]); x[3] = x[3].fall()
    return (early == true).all(), four.valid(go(x)[0], m)
r = [held(d) for d in ((), (), ("pads",), ("pads",))]
say("2, hold back one sender, then corrupt it", r == [(False, True)] * 2 + [(True, True)] * 2, "three of four messages do not give the value of Shift under all rules, and give it without 'pads'; after the fall the place opens, and the run signs")


# ---- moves 3 to 6 and 8: programs on the engine
def batch(keys, req, prog, drop=(), kind=Party, who=None, **more): return [Process(keys, j, req, lambda s: s.batch(prog), drop, kind, **more) for j in who or req["prep"]]
def drawn(keys, req, ring, name, n, owner=None, seeds=None):
    """A judge: the value of a source under the name of this request."""
    s = Party(Box(f=keys.f, sets=keys.sets, seeds={0: seeds or keys.seeds[0]}, mem={0: {}}), 0, req); s.rid = H("name", req)
    return s.know(ring, "src", name, n, owner or 0) if owner else ring.pr(s.draw(ring, "src", name, n))

def lines(s):
    """The last preparer enters eight residues on 23 bits, with a tie. The top bits are multiplied by hidden bits."""
    d = s.prep[-1]; s.start_link([d]); own = s.know(P, "src", "xi", 8, d)
    V = s.number("V", d, 8, lambda: s.do("V", own), [1 << i for i in range(23)]); s.ties.append((("tie", d), s.draw(P, "src", "xi", 8, d), [(V, lambda lam: lam)]))
    yield
    z = s.gate("kept", B, "z", [(V.v[-8:], s.draw(B, "src", "y", 8))], B.zero(8))
    yield from s.link()
    return dict(V=V.v, z=z.v)
def changed(N, f, fits, fall=True, drop=()):
    """The coordinator adds the bits of q to the first number in the list of an honest dealer. This is a second name of the residue if the number is even and under 8191, which has chance 2^-11."""
    keys = Keys(N, f, "lists"); flip = np.zeros((23, 8), np.uint8); flip[:, 0] = bits(np.array([Q]), 23)[:, 0]
    while True:
        req = keys.request(keys.all); v = drawn(keys, req, P, "xi", 8, N)
        if (v[0] < 8191 and v[0] % 2 == 0) == fits: break
    mem = copy.deepcopy(keys.mem); lie = dict(cheat={"V": lambda own: own ^ Q * (np.arange(8) == 0)})
    x = go(batch(keys, req, lines, drop), 1); told = add(x); told["V"] = told["V"] ^ flip.ravel()
    for y in x: y.give(told)
    left = x[-1].out      # the dealer has stopped, and the others have sent their next round
    if fall: x[-1] = x[-1].fall(**lie)
    go(x); static = go([Process(keys, j, req, lambda s: s.batch(lines), drop, mem=mem[j], **(lie if j == N else {})) for j in keys.all])
    if not all(y.passed for y in x[:-1]): return left, {y.out for y in x[:-1]}
    V = word(value(B, {y.j: y.out.V for y in x}, keys.all[:f + 1]).reshape(23, 8))
    return left, V[0] == v[0] ^ Q and all(y.out.digest == t.out.digest and (y.out.z == t.out.z).all() for y, t in zip(x, static))
r = [changed(*g, *a) for g in ((3, 1), (5, 2)) for a in ((True,), (True, False), (False,), (False, True, ("sums of the link",)))]
say("3, change the list of an honest dealer, go on without it, then corrupt it", r == [("own list", x) for x in (True, {"Verdict"}, {"Verdict"}, True)] * 2,
    "among three and five the dealer stops. On a second name the batch passes after the fall, with the digest and the outputs of a run in which the dealer cheats from the start. With no fall, or on a number that breaks the tie, all fail Verdict; the latter passes without 'sums of the link'")

class SetUp:
    """A set-up among five in which the coordinator changes the seed of one set on its way to the third holder j. The echo waits until the adversary delivers it."""
    def __init__(s, seed, avoid):
        s.keys = k = Keys(5, 2, seed); hold = lambda V: [j for j in k.all if j not in V]; third = lambda i, V: hold(V)[(i + 2) % 3]
        i, s.V = next((i, V) for i, V in enumerate(k.sets) if third(i, V) not in avoid); s.j, s.a, s.b = third(i, s.V), hold(s.V)[i % 3], hold(s.V)[(i + 1) % 3]
        s.first = k.set_up(lambda V, maker, j, sent: sent ^ (V == s.V)); s.run = H("run", k.all, k.f, [H("salt", k.kid, "set-up", j) for j in k.all])
    def other(s, j): x = dict(s.keys.seeds[j]); x[s.V] = bytes(t ^ 1 for t in x[s.V]); return x      # the other copy follows from the change, once j has fallen
    def mac(s, a, b, seeds): return H(s.keys.pairs[min(a, b), max(a, b)], "echo", s.run, a, b, H(*[H("h", seeds[V], s.run, V) for V in s.keys.sets if a not in V and b not in V]), size=32)
    def stores(s, fallen, drop):
        """For a fallen party the adversary sends the MAC on the copy that the receiver holds."""
        seeds = s.keys.seeds; holds = lambda a, b: any(s.mac(a, b, x) == s.mac(a, b, seeds[b]) for x in [seeds[a]] + ([s.other(a)] if a in fallen and s.V in seeds[a] else []))
        return [b for b in s.keys.all if b in fallen or "echo" in drop or all(holds(a, b) for a in s.keys.all if a != b)]
    def request(s, fallen, drop):
        """Only parties that have stored the set-up draw a salt."""
        req, stored = s.keys.request(s.keys.all), s.stores(fallen, drop)
        for j in set(s.keys.all) - set(stored): del s.keys.mem[j]["salt"]
        return req
def coin(s):
    e = s.gate("open", B, "rho", [], s.draw(B, "src", "rho", 256))
    yield
    return dict(rho=e.e)
panel = lambda name: Party(Keys(5, 2, 0), 1, dict(prep=(1, 2, 3, 4, 5), outs=())).panel(name, 3)
def replaced(drop, before, after, swap=True, seed=[0]):
    """before and after name the parties that fall before the echo and after rho has shown. The adversary then replies with the value under the other copy, or with no swap goes on as it began."""
    seed[0] += 1; u = SetUp(seed[0], panel("rho")); who = lambda t: [getattr(u, c) for c in t]; k, early, late = u.keys, who(before), who(after); req = u.request(early, drop)
    copy_ = lambda j, keep: u.other(j) if (j == u.j) != (keep == u.j) else None      # the copy of the holder 'keep'
    stay = u.j if "a" in before and "b" in before else u.b
    x = [Process(k, j, req, lambda s: s.batch(coin), drop, seeds=copy_(j, stay) if j in early else None) for j in k.all]
    if any(y.out for y in x): return {y.out for y in x if y.out}
    go(x, 1); shown = add(x)["rho"]; spy = (early + late)[0]; rid = x[spy - 1].party.rid
    told = {"rho": shown ^ values(B, 256, None, k.seeds[spy][u.V], u.V, "src", rid, "rho") ^ values(B, 256, None, u.other(spy)[u.V], u.V, "src", rid, "rho")}
    if swap: x = [y.fall(seeds=copy_(y.j, u.j if stay == u.b else u.b)) if y.j in early + late else y for y in x]
    for y in x: y.give(told if swap else {"rho": shown})
    assert (told["rho"] != shown).any()
    return {"pass" if y.passed else y.out for y in go(x) if y.j not in early + late}
u = SetUp(0, panel("rho")); r = [set(u.keys.all) - set(u.stores(t, ())) for t in ((), (u.a,), (u.j,), (u.a, u.b))]
say("4, give two holders unlike copies of a seed, then pick one", u.first == u.stores((), ()) and r == [{u.a, u.b, u.j}, {u.b, u.j}, set(), set()], "of the three holders none stores; after a fall of the maker the other two still do not; all store once the odd holder, or both others, have fallen")
r = [replaced((), "", "ab"), replaced((), "j", "a"), replaced((), "ab", ""), replaced((), "j", "", False), replaced((), "ab", "", False), replaced(("echo",), "", "ab")]
say("  the pick after a value has shown", r == [{t} for t in ("salt", "Verdict", "Verdict", "pass", "pass", "pass")], "under all rules the holders have no salt before the pick, so no batch starts; after either pick a batch passes on the rho that opens, and fails Verdict on that of the other copy; without 'echo' rho opens, two holders fall, and three honest parties pass on the other rho")

class Cut(Party):
    def weights(s, W, n): return W.up(np.array([s.key[0] % 8 + 1, 1]))      # one weight of three bits, so that luck shows
def fitted(e): return (6 * int(e[0]) + int(e[1])) * pow(3, -1, Q) % Q * np.array([1, -3])      # errors that cancel at the weight 3, and at the weight 6 once e is taken off
def false_pass(x, C): rest = [t for t in x if t.j not in C]; return all(t.passed for t in rest) and value(P, {t.j: t.out.off for t in rest}, [t.j for t in rest]).any()
def copies(u, j, C): return u.other(j) if j in C and (j == u.j or u.b in C) else None      # fallen holders take the copy of the holder that stays
def moved(u, rid, name, mask): return sum(t * (values(P, 2, None, x[u.V], u.V, "src", rid, name) - values(P, 2, None, x[u.V], u.V, "mask", rid, (1, mask))) for t, x in ((1, u.other(u.a)), (-1, u.keys.seeds[u.a])))
def named(seed, drop):
    """The maker has fallen. It enters two residues under the claim that they are its source, with errors fitted to both copies, on one call of the hash. It picks the copy as late as it can."""
    u = SetUp(seed, ()); k, early = u.keys, "salt after the store" in drop; pick = lambda six: (u.a, u.b) if six else (u.a, u.j); C = pick(seed % 2)
    def prog(s):
        xi, own = s.draw(P, "src", "xi", 2, u.a), s.know(P, "src", "xi", 2, u.a); x = s.input(P, "x", u.a, 2, lambda mask: s.do("x", own, mask))
        yield
        s.row("own", P, "x", [], (x.v - xi) % Q)
        return dict(off=(x.v - xi) % Q)
    req = k.request(k.all) if early else u.request(C, drop); s = Party(Box(f=2, sets=k.sets, seeds={u.a: k.seeds[u.a]}, mem={u.a: {}}), u.a, req); s.rid = H("name", req)
    e = (s.know(P, "src", "xi", 2, u.a) - s.know(P, "mask", (1, "x"), 2, u.a) + fitted(moved(u, s.rid, "xi", "x"))) % Q; c = H("chain", 1, s.rid, e, size=96)[64] % 8 + 1
    if early: C = pick(c == 6)
    assert u.stores(C, drop) == list(k.all)
    x = go([Process(k, j, req, lambda s: s.batch(prog), drop, Cut, seeds=copies(u, j, C), cheat={"x": lambda own, mask: (e + mask) % Q} if j == u.a else None) for j in k.all])
    return false_pass(x, C), c in ((3, 6) if early else (3 + 3 * (seed % 2),))
r = [[named(300 + i, d) for i in range(48)] for d in ((), ("salt after the store",))]
say("  the name after the salts", all(x == y for t in r for x, y in t) and sum(x for x, _ in r[1]) > sum(x for x, _ in r[0]) > 0,
    f"with a weight cut to three bits a false claim passes in {sum(x for x, _ in r[0])} of 48 runs under all rules, at the one weight of eight that fits the copy picked before the salts; if salts are drawn before the store, the weight is hashed before the pick, and it passes in {sum(x for x, _ in r[1])}, at two weights")

def kept(s):
    x = s.draw(P, "src", "x", 2); y = s.gate("kept", P, "y", [], x)
    yield
    return dict(off=(y.v - x) % Q)
def victims(seed, size):
    """A false reply to two kept places, whose errors cancel at the weight 3. After the coin each set of this size falls in turn, and takes the error times its part of each blind off the sums of Verdict."""
    k = Keys(5, 2, seed); x = go(batch(k, k.request(k.all), kept, kind=Cut), 1); told = add(x); told["y"] = (told["y"] + np.array([1, -3])) % Q
    for y in x: y.give(told)
    s, sums, out = x[0].party, add(x), []; c = s.key[0] % 8 + 1
    for C in combinations(k.all, size):
        part = lambda v: sum(values(F, 1, None, k.seeds[min(set(C) - set(V))][V], V, "blind", s.rid, (v, 0)) for V in k.sets if set(C) - set(V))
        rest = [y.fall() for y in x if y.j not in C]      # the honest parties again in the same state, for each set
        for y in rest: y.give({F: (sums[y.j][F] - (c - 3) * part(y.j)) % Q})
        out.append(all(y.passed for y in rest))
    return c, out
r = [[victims(100 + i, t) for i in range(n)] for t, n in ((2, 48), (3, 8))]
say("5, read a coin of the check, then pick the survivors", all(o == [c == 3] * 10 for c, o in r[0]) and all(all(o) for _, o in r[1]),
    f"with the weight cut to three bits a false reply passes in {sum(any(o) for _, o in r[0])} of 48 runs, at one weight of eight, whichever two of five fall; control: it passes at all weights if three fall")
def survivors(seed, drop):
    """The same on unlike copies. The maker has fallen, and the errors are fitted to both copies. The second victim is picked as late as the set-up allows."""
    u = SetUp(seed, panel("y")); k, late = u.keys, "echo" in drop; pick = lambda six: (u.a, u.b) if six else (u.a, u.j); C = (u.a,) if late else pick(seed % 2); req = u.request(C, drop)
    x = go([Process(k, j, req, lambda s: s.batch(kept), drop, Cut, seeds=copies(u, j, C)) for j in k.all], 1); told, s = add(x), x[u.a - 1].party; e = moved(u, s.rid, "x", "y")
    told["y"] = (told["y"] + fitted(e) - e * (u.b in C)) % Q
    for y in x: y.give(told)
    c = s.key[0] % 8 + 1
    if late: C = pick(c == 6); x = [y.fall(seeds=copies(u, y.j, C)) if y.j in C else y for y in x]
    return false_pass(go(x), C), c in ((3, 6) if late else (3 + 3 * (seed % 2),))
r = [[survivors(100 + i, d) for i in range(48)] for d in ((), ("echo",))]
say("  on unlike copies", all(x == y for t in r for x, y in t) and sum(x for x, _ in r[1]) > sum(x for x, _ in r[0]) > 0,
    f"under all rules the pick comes before the batch, and the false reply passes in {sum(x for x, _ in r[0])} of 48 runs, at one weight; without 'echo' the pick follows the coin, and it passes in {sum(x for x, _ in r[1])}, at two weights")

def products(s):
    x, y = s.draw(B, "src", "x", 40), s.draw(B, "src", "y", 24); s.gate("kept", B, "z", [(x, np.resize(y, 40))], 0 * x)
    yield
    return {}
def solve(cols, target):
    """Bits with the sum of the chosen columns equal to the target, or None."""
    rows = {}
    for i, c in enumerate(cols + [target]):
        t = 1 << i
        while c and c.bit_length() in rows: a, b = rows[c.bit_length()]; c, t = c ^ a, t ^ b
        if c: rows[c.bit_length()] = c, t
    return None if c else np.array([t >> i & 1 for i in range(len(cols))])
def target(drop, lie=True, keys=Keys(3, 1, "targets")):
    """The reply to Open is off by one. Party 3 runs its test and then falls. Gives the sum of Verdict toward it, and whether this sum gives the 24 hidden right factors."""
    req = keys.request(keys.all); x = go(batch(keys, req, products, drop), move=lambda told: lie and ("open", "K") in told and told.update({("open", "K"): told["open", "K"] ^ ONE}))
    s = x[2].fall(replies=x[2].replies[1:-1]).party; total = x[2].replies[-1][K] ^ s.log["own"][K]; plan, at, c = sizes(41), np.arange(41), ONE
    for i, (b, z) in enumerate(s.log["K"].coins): c = kmul(np.concatenate(basis(K, b, z.tobytes()))[at // int(np.prod(plan[i + 1:], dtype=int)) % b], c)
    num = lambda v: int.from_bytes(v.tobytes(), "little"); y = solve([num(K.total(c[i:40:24])) for i in range(24)], num(total ^ ONE))
    return total, y is not None and (y == drawn(keys, req, B, "y", 24)).all(), all(t.passed for t in x)
true, false = [target((), False) for _ in range(4)], [target(()) for _ in range(4)]
say("6, corrupt a target after its test", all(t[2] and not t[0].any() for t in true) and all(not t[2] and t[0].any() for t in false), "the sum toward it is zero on four true views, and not zero on four false ones")
both("  the sum on a false view", "blinds", 2, lambda d: target(d)[1], "it gives 24 hidden bits")

def leaders(drop, family):
    """Five holders, all honest up to Low. Then each set of two falls in turn. Gives the sets at which V less the known part of the gate gives a signature with no Release, and the least count of hidden summands."""
    w = ideal.World(ideal.Net(7, drop), bad=(), N=5, f=2, family=family)
    while True:
        b = ideal.Batch(w, w.order(6)); e = b.finish(); got = [(a, g, m) for a, g in zip(e.attempts, e.gates) for m in [w.find(a, ("sign",), tries=12)] if m]
        if got: break
    a, g, m = got[0]; r = ideal.Run(w, [a], [g], m).go(8).peek().end(); V, on, won, hidden = r.shown("low"), slice(1536 * g[2], 1536 * g[2] + 1536), [], {}
    for C in combinations(w.all, 2):
        w.bad = set(C); _, known, hid, _ = w.sources(b.pr, ideal.form(("leaders", 2)), (3, 1536 * b.pr["gates"]), "gate", 2**b.pr["b"]); hidden[C] = [bool(t) for t in hid]
        if ideal.forged(r, V - known[:, on].sum(0)): won.append(C)
    return won, hidden, tuple(sorted(b.pr["dealers"][:2]))
r = [leaders((), t) for t in ("groups", "all")]
say("7, corrupt leaders of a gate after Low", all(not won and hid[L] == [False, False, True] and all(any(h) for h in hid.values()) for won, hid, L in r), "on both families the two leaders show their summands and that of their set stays hidden; each of the ten sets of two lacks a summand, and none signs from V")
r = [leaders((t,), "groups") for t in ("fresh bits of the set", "the family of a gate")]
say("  control", r[0][0] == [r[0][2]] and r[1][0], f"without 'fresh bits of the set' the two leaders get a signature with no Release, and without 'the family of a gate' {len(r[1][0])} of the ten sets do")

def shift(s):
    x = s.draw(Z, "src", "zeta", 1); s.fixed = s.prep[:s.f + 1] if "Shift from all" in s.drop else s.prep; s.panel = lambda name, size: s.fixed
    s.show("open", Z, "shift", 1, lambda: x, len(s.prep), row=([], x))
    yield
    return {}
def guesses(seed, ahead, replies, static=(), drop=()):
    """The parties 'ahead' take these replies to a place of four bits before the others have sent it. Then it opens, and up to two parties with a false reply fall. Gives whether a reply was true, and whether an honest party that took it passes."""
    k = Keys(5, 2, seed); x = batch(k, k.request(k.all), shift, drop); join = add(x); first, rest = [x[j - 1] for j in ahead], [y for y in x if y.j not in ahead]
    for y in first: y.give(join[y.j])
    part = add(first)["shift"]; sent = [copy.copy(y) for y in first]
    for y, e in zip(first, replies): y.give({"shift": part if e is None else np.array([e], np.uint8)})
    for y in rest: y.give(join[y.j])
    true = add(sent + rest); wrong = [y for y in first if (y.replies[-1]["shift"] != true["shift"]).any() or y.j in static]
    for y in rest: y.give(true)
    gone = [y.j for y in wrong][:2] if not static else static; x = [y.fall(replies=[join[y.j], true]) if y.j in gone else y for y in x]
    return len(wrong) < len(first), any(y.passed for y in go(x) if y.j in ahead and y.j not in gone)
n = 64; r = [[guesses(200 + i, *a) for i in range(n)] for a in (((1, 2, 3, 4), (0, 1, 2, 3)), ((1, 2, 3), (0, 1, 2)), ((1, 2, 3), (0, 1, 2), (2, 3)), ((1, 2, 3), (None,) * 3), ((1, 2, 3), (None,) * 3, (), ("Shift from all",)))]; c = [[sum(t[i] for t in x) for i in (0, 1)] for x in r]
say("8, lead all parties to guess the reply of Shift", c[0][0] > c[1][0] == c[1][1] > 2 * c[2][1] > 0 and c[0][1] == 0 and c[3][1] < n // 4 and c[4][1] == n,
    f"on one value modulo 16 among five, in {n} runs: one of four early replies is true in {c[0][0]}, and none of these runs passes, since three parties would have to fall; with three early replies and two falls {c[1][1]} pass, and with two cheaters fixed at the start {c[2][1]}; the sum of their three messages as a reply passes in {c[3][1]}, and in {c[4][1]} if these three are the panel, where no guess is needed")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
