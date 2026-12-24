#!/usr/bin/env python3
"""Plays against the rows on kept transfers in proofs/glaze-lasting-anchor.md.

Run: python3 lasting_anchor_kept.py
Six parties, T = 3. The coordinator and parties 4 and 5 are corrupt. The toy runs the join with kept transfers and step 4 of proofs/glaze-lasting-pool-setup.md, the base transfers,
with eight transfers for a pair in place of 216, two residues for D in place of five and a prime of 31 bits. Shares, covers, tags, nonces and strings are computed, on SHAKE256.
Three parts are ideal. The engine leaves additive shares of a, D and aD among the first set for each pair with an absent end, and gives the ends inside this set their sides.
A meeting gives both ends one new name, which is public. The message d of a holder travels in a frame, so it counts as seen only if the grower is corrupt.
A play works if the adversary gets the choice bits of an honest holder or both strings of an honest grower, or if an honest grower forms the same strings twice.
A pair key that a party lacks, for a stranger or for itself, reads as a public one. Some plays take the bits of a dead link as known, and say so.
A party erases shares and sides once they have served. A second process of a party holds a copy from before the erasure, and shares the list of marks.
"""
import copy

from _inputs_kit import H, Net, Party, Refused, controls, flow, step

P, N, T, COUNT, WIDE = 2**31 - 1, 6, 3, 8, 2  # four transfers share one D of WIDE residues
res = lambda count, *label: [int.from_bytes(flow(16, i, *label), "little") % P for i in range(count)]
add = lambda *xs: [sum(x) % P for x in zip(*xs)]
neg = lambda x: [-y % P for y in x]
holder = lambda j, h: j if (h - j) % 2 else h
grower = lambda j, h: j + h - holder(j, h)
side = lambda pair, i: ("a", "z") if holder(*pair) == i else ("D", "K")
SIZE = dict(a=COUNT, D=WIDE * COUNT // 4, K=WIDE * COUNT, z=WIDE * COUNT)
pairs = lambda i, S: [(min(i, j), max(i, j)) for j in range(N) if j != i and (i not in S or j not in S)]
fields = lambda i, S: {(p, k): SIZE[k] for p in pairs(i, S) for k in side(p, i)}
strings = lambda met, pair, D, K, d: [[H(met, pair, t, [(K[WIDE * t + u] + (b - d[t]) * D[WIDE * (t // 4) + u]) % P for u in range(WIDE)]) for b in (0, 1)] for t in range(COUNT)]


class Member(Party):
    def __init__(s, net, i, keys): super().__init__(net, i, i in (4, 5)); s.i, s.keys, s.first, s.kept, s.got, s.list, s.run = i, keys, None, {}, {}, set(), None
    def key(s, j): return s.keys.get(j, b"no key")
    def cover(s, j, frm, to, name, count): return res(count, s.key(j), s.run["sid"], frm, to, *[name] * s.uses("pair and kind in a cover")) if s.uses("cover") else [0] * count
    def uses(s, rule): return rule not in s.net.drop if s.corrupt else s.keeps(rule)
    def tag(s, j, frm, to): return H("tag", s.key(j), frm, to, s.run["sid"])
    def meeting(s): return s.met if s.uses("name of the meeting") else b""

    def read(s, store, *names):
        """A step that reads a value which the party does not hold refuses. The values are erased once read."""
        if any(x not in store for x in names):
            raise Refused("not held")
        return [store.pop(x) if s.keeps("erasure") else store[x] for x in names]

    def role(s, ok):
        if s.run is None or not ok(s.run):
            raise Refused("role")
        return s.run

    def passed(s, first, shares):
        """The end of the engine's run: the party draws its shares of K."""
        s.first = first
        for x in shares.values():
            K = res(WIDE * COUNT, s.fresh()) if s.corrupt or s.keeps("mask K") else [0] * WIDE * COUNT
            x["K"] = K if s.corrupt or s.keeps("fresh K") else [K[i // (4 * WIDE) * WIDE + i % WIDE] for i in range(len(K))]
            x["z"] = add(x.pop("aD"), x["K"])
        s.kept = {(p, k): v for p, x in shares.items() for k, v in x.items()}

    @step("S", "n")
    def start(s, S, n):
        s.run = None
        if s.i == n:
            s.need(size=len(S) >= T, each_once=len(set(S)) == len(S), members=set(S) <= set(range(N)), joiner_outside=n not in S)
        if s.i in S:
            s.need(keeps_shares=s.first is not None, the_first_set=S == s.first)
        s.run = dict(S=S, n=n, nonce=s.fresh())
        return s.run["nonce"]

    @step("nonces", "want?")
    def hand(s, nonces, want=None):
        r = s.role(lambda r: s.i in r["S"])
        if nonces.get(s.i) != r["nonce"]:
            raise Refused("nonce of a holder")
        r["sid"] = H("sid", r["S"], r["n"], nonces)
        s.need(handed_once=("handed", r["n"]) not in s.list)
        s.list.add(("handed", r["n"]))
        mine = pairs(r["n"], r["S"]) if not want or s.keeps("pairs of the receiver") else [want[0]]
        names = [(p, k) for p in mine for k in (side(p, r["n"]) if not want or p != want[0] or r["n"] in p and s.keeps("sides by role") else want[1])]
        if s.first is None and not s.keeps("keeps shares"):  # with no such test, the shares of a member that joined read as zero
            s.kept = {x: [0] * SIZE[x[1]] for x in names}
        return {x: add(v, s.cover(r["n"], s.i, r["n"], x, len(v))) for x, v in zip(names, s.read(s.kept, *names))}, s.tag(r["n"], s.i, r["n"])

    @step("nonces", "sums", "tags")
    def take(s, nonces, sums, tags):
        r = s.role(lambda r: s.i == r["n"])
        s.need(taken_once=not r.get("taken"))
        r["taken"] = True
        s.need(own_nonce=nonces.get(s.i) == r["nonce"])
        r["sid"] = H("sid", r["S"], r["n"], nonces)
        s.need(tags=all(tags.get(j) == s.tag(j, j, s.i) for j in r["S"]))
        if not s.corrupt and {x: len(v) for x, v in sums.items()} != fields(s.i, r["S"]):
            raise Refused("fields")
        s.first, s.kept, s.list = None, {}, set()  # the new store holds the sides alone
        s.got = {k: add(x, *[neg(s.cover(j, j, s.i, k, len(x))) for j in r["S"]]) for k, x in sums.items()}
        return True

    @step("pair")
    def choose(s, pair):
        s.need(one_link_at_the_holder=("used", pair) not in s.list)
        s.list.add(("used", pair))
        a, z = s.read(s.got, (pair, "a"), (pair, "z"))
        s.b = [x & 1 for x in s.fresh(COUNT)]
        s.mine = [H(s.meeting(), pair, t, z[WIDE * t:WIDE * t + WIDE]) for t in range(COUNT)]
        return add(s.b, neg(a))

    @step("pair", "d")
    def grow(s, pair, d):
        s.need(one_link_at_the_grower=("used", pair) not in s.list)
        s.list.add(("used", pair))
        s.both = strings(s.meeting(), pair, *s.read(s.got, (pair, "D"), (pair, "K")), d)
        return True


def second(n, *who, lost=False):
    """Makes a second process of each named party. The call that it returns puts these processes in place of the first ones. With lost, they read the list of marks as it stands now."""
    twins = {i: copy.copy(n.ps[i]) for i in who}
    for p in twins.values():
        p.kept, p.got, p.run, p.list = dict(p.kept), dict(p.got), None, set(p.list) if lost else p.list
    return lambda: [n.ps.__setitem__(i, p) for i, p in twins.items()]


def world(n, first):
    keys = {(i, j): n.rng.bytes(32) for i in range(N) for j in range(i + 1, N)}
    n.ps = [Member(n, i, {j: keys[min(i, j), max(i, j)] for j in range(N) if j != i}) for i in range(N)]
    shares = {i: {} for i in first}
    for p in [(j, h) for j in range(N) for h in range(j + 1, N) if j not in first or h not in first]:
        a, D = res(COUNT, n.rng.bytes(16)), res(WIDE * COUNT // 4, n.rng.bytes(16))
        for k, v in (("a", a), ("D", D), ("aD", [a[t] * D[WIDE * (t // 4) + u] % P for t in range(COUNT) for u in range(WIDE)])):
            parts = [res(len(v), n.rng.bytes(16)) for _ in first[1:]]
            for i, x in zip(first, [add(v, *map(neg, parts))] + parts):
                shares[i].setdefault(p, {})[k] = x
    for i in first:
        n.ps[i].passed(first, shares[i])
    for i in first:  # step 1 of the set-up hands the ends inside the first set their sides; here the engine does, and the stores keep the other shares
        n.ps[i].got = {x: add(*[n.ps[j].read(n.ps[j].kept, x)[0] for j in first]) for x in fields(i, first)}


def join(n, S, who, want=None, give=True):
    no = {i: n.ps[i].start(S=S, n=who) for i in S + [who]}
    if any(v is None for v in no.values()):
        return None
    out = {i: n.ps[i].hand(nonces=no, **(dict(want=want) if want else {})) for i in S}
    if None in out.values():
        return None
    keys = sorted({k for x in out.values() for k in x[0]})
    sums = {k: add(*[x[0][k] for x in out.values() if k in x[0]]) for k in keys}
    n.seen, n.old = out, dict(nonces=no, sums=sums, tags={i: x[1] for i, x in out.items()})
    return sums if not give or n.ps[who].take(nonces=no, sums=sums, tags={i: x[1] for i, x in out.items()}) else None


def meet(n, pair): n.ps[pair[0]].met = n.ps[pair[1]].met = n.met_name = n.rng.bytes(16)


def choose(n, pair):
    meet(n, pair)
    return n.ps[holder(*pair)].choose(pair=pair)


def link(n, pair):
    d = choose(n, pair)
    return d if d is not None and n.ps[grower(*pair)].grow(pair=pair, d=d) else None


def fits(n, pair): return all(m == x[b] for m, x, b in zip(n.ps[holder(*pair)].mine, n.ps[grower(*pair)].both, n.ps[holder(*pair)].b))
def bits(n, pair, a, d, frame=True): return d is not None and (n.ps[grower(*pair)].corrupt or not frame) and add(a, d) == n.ps[holder(*pair)].b
def both(n, pair, D, d): return (lambda z, a: strings(n.met_name, pair, D, add(z, neg([a[t // WIDE] * D[WIDE * (t // WIDE // 4) + t % WIDE] for t in range(len(z))])), d) == n.ps[grower(*pair)].both)(n.ps[4].got[pair, "z"], n.ps[4].got[pair, "a"])


def honest(n, first):
    world(n, first)
    late = [i for i in range(N) if i not in first]
    return all(join(n, first, i) for i in late) and all(link(n, p) and fits(n, p) for i in late for p in pairs(i, first) if i == max(set(p) & set(late))) and not any(p.kept or p.got for p in n.ps[:4])


def bare(n):
    """The coordinator reads the sum of a for the honest holder 3."""
    world(n, [0, 1, 2])
    a = join(n, [0, 1, 2], 3)[(3, 4), "a"]
    join(n, [0, 1, 2], 4)
    return bits(n, (3, 4), a, link(n, (3, 4)))


def one_stream(n):
    """One stream covers each field toward the honest holder 3, so a less z shows place by place. The corrupt grower 4 holds D and K, and solves for a from the first place on."""
    world(n, [0, 4, 5])
    join(n, [0, 4, 5], 3)
    pair, a = (3, 4), []
    seen = lambda k: add(n.seen[0][0][pair, k], *[n.ps[j].kept[pair, k] for j in (4, 5)])
    D, K = (n.ps[4].got[pair, k] for k in "DK")
    for t, x in enumerate(add(seen("a"), neg(seen("z")), K)):  # x is a[t] less a[t // WIDE] times an entry of D
        a.append((x + a[t // WIDE] * D[WIDE * (t // WIDE // 4) + t % WIDE] if t else x * pow(1 - D[0], -1, P)) % P)
    return bits(n, pair, a, link(n, pair))


def unmasked(n, step_):
    """The corrupt holder 4 solves for D of the honest grower 2."""
    world(n, [0, 1, 3])
    join(n, [0, 1, 3], 2), join(n, [0, 1, 3], 4)
    a, z = n.ps[4].got[(2, 4), "a"], n.ps[4].got[(2, 4), "z"]
    D = [(z[8 * g + u] - step_ * z[8 * g + WIDE + u]) * pow(a[4 * g] - step_ * a[4 * g + 1], -1, P) % P for g in range(COUNT // 4) for u in range(WIDE)]
    return both(n, (2, 4), D, link(n, (2, 4)))


def ask(n, who, twins=True):
    """The corrupt joiner names what it wants: the shares of a that the honest holder 3 has taken toward the corrupt grower 4."""
    world(n, [0, 1, 2])
    swap = second(n, *[0, 1, 2] * twins)
    join(n, [0, 1, 2], 3), swap()
    if join(n, [0, 1, 2], who, want=((3, 4), ("a",))) is None:
        return False
    return ((3, 4), "a") in n.ps[who].got and bits(n, (3, 4), n.ps[who].got[(3, 4), "a"], choose(n, (3, 4)))


def solved(n, who):
    """One process. The corrupt joiner takes D, K and z and solves for a. The members then hand a alone to the honest holder 3, and the coordinator fills the fields that they leave out, so the z of 3 is false."""
    S, pair = [0, 1, 2], (3, 4)
    world(n, S)
    if join(n, S, who, want=(pair, ("D", "K", "z"))) is None or (pair, "z") not in n.ps[who].got:
        return False
    D, K, z = (n.ps[who].got[pair, k] for k in "DKz")
    a = [(z[WIDE * t] - K[WIDE * t]) * pow(D[WIDE * (t // 4)], -1, P) % P for t in range(COUNT)]
    sums = join(n, S, 3, want=(pair, ("a",)), give=False)
    if sums is None or not n.ps[3].take(**dict(n.old, sums={x: sums.get(x, [0] * c) for x, c in fields(3, S).items()})):
        return False
    n.d = choose(n, pair)
    return bits(n, pair, a, n.d)


def chosen(n, S, who, pair, frame=True):
    """No honest member of S hands, and all keys toward the joiner are known. The cheaters fit the sums to sides of their choice."""
    world(n, [0, 4, 5])
    no = {i: n.ps[i].start(S=S, n=who) if i < N else n.rng.bytes(32) for i in dict.fromkeys(S + [who])}
    if no[who] is None:
        return False
    sid, key = H("sid", S, who, no), lambda j: n.ps[j].key(who) if j in (4, 5) else b"no key"
    want = {x: res(c, "chosen", x) for x, c in fields(who, S).items()}
    sums = {x: add(v, *[res(len(v), key(j), sid, j, who, x) for j in S]) for x, v in want.items()}
    return bool(n.ps[who].take(nonces=no, sums=sums, tags={j: H("tag", key(j), j, who, sid) for j in S})) and bits(n, pair, want[pair, "a"], choose(n, pair), frame)


def inside(n):
    """The honest 0 joins from a set that holds it, after the honest 2 has joined. The cheaters fit its sums to D = 0, so both strings of 0 as the grower toward 2 follow from K, with no d."""
    S, pair = [0, 4, 5], (0, 2)
    world(n, S), join(n, S, 2)
    no = {i: n.ps[i].start(S=S, n=0) for i in S}
    if no[0] is None:
        return False
    sid, key = H("sid", S, 0, no), lambda j: n.ps[j].key(0) if j in (4, 5) else b"no key"
    want = {x: [0] * c if x == (pair, "D") else res(c, "chosen", x) for x, c in fields(0, S).items()}
    sums = {x: add(v, *[res(len(v), key(j), sid, j, 0, x) for j in S]) for x, v in want.items()}
    n.ps[0].take(nonces=no, sums=sums, tags={j: H("tag", key(j), j, 0, sid) for j in S})
    return link(n, pair) is not None and strings(n.met_name, pair, want[pair, "D"], want[pair, "K"], [0] * COUNT) == n.ps[0].both


def other_set(n):
    """The set of the join holds the joined honest 1 in place of the honest 0, so all shares that reach 3 are the cheaters'."""
    world(n, [0, 4, 5])
    join(n, [0, 4, 5], 1)
    return join(n, [1, 4, 5], 3) is not None and bits(n, (3, 4), add(*[n.ps[j].kept[(3, 4), "a"] for j in (4, 5)]), choose(n, (3, 4)))


def part_sets(n):
    """Two joins of 3, each from one honest first member beside the cheaters. The bits of the dead link are known, and the cheaters try its a and their own shares."""
    world(n, [0, 1, 4, 5])
    if join(n, [0, 4, 5], 3) is None:
        return False
    d = link(n, (3, 4))
    a = add(n.ps[3].b, neg(d))
    if join(n, [1, 4, 5], 3) is None:
        return False
    d = choose(n, (3, 4))
    return bits(n, (3, 4), a, d) or bits(n, (3, 4), add(*[n.ps[j].kept[(3, 4), "a"] for j in (4, 5)]), d)


def no_word(n):
    """The honest 0 never hands, and the cheaters answer for it."""
    world(n, [0, 4, 5])
    no = {i: n.ps[i].start(S=[0, 4, 5], n=3) for i in (0, 3, 4, 5)}
    out = {i: n.ps[i].hand(nonces=no) for i in (4, 5)}
    if not n.ps[3].take(nonces=no, sums={k: add(out[4][0][k], out[5][0][k]) for k in out[4][0]}, tags={i: x[1] for i, x in out.items()}):
        return False
    return bits(n, (3, 4), add(*[n.ps[j].kept[(3, 4), "a"] for j in (4, 5)]), choose(n, (3, 4)))


def twice(n, rejoin, twins=True, lost=False):
    """The bits of a dead link are known. A second link on the same a shows the new bits."""
    world(n, [0, 4, 5])
    swap = second(n, *[0] * twins, lost=lost)
    join(n, [0, 4, 5], 3)
    swap = swap if rejoin else second(n, *[3] * twins, lost=lost)
    d = link(n, (3, 4))
    a = add(n.ps[3].b, neg(d))
    swap()
    if rejoin and join(n, [0, 4, 5], 3) is None:
        return False
    return bits(n, (3, 4), a, choose(n, (3, 4)))


def replay(n, start=True):
    """The bits of a dead link are known. At a second join, or with no new start, the coordinator sends the messages of the first join again."""
    world(n, [0, 4, 5])
    join(n, [0, 4, 5], 3)
    d = link(n, (3, 4))
    a = add(n.ps[3].b, neg(d))
    if start:
        n.ps[3].start(S=[0, 4, 5], n=3)
    return bool(n.ps[3].take(**n.old)) and bits(n, (3, 4), a, choose(n, (3, 4)))


def regrow(n):
    """A second link on the same D and K, with the other choice."""
    world(n, [0, 4, 5])
    join(n, [0, 4, 5], 2)
    a, seen, swap = n.ps[4].got[(2, 4), "a"], set(), second(n, 2)
    for b in (0, 1):
        meet(n, (2, 4))
        if not n.ps[2].grow(pair=(2, 4), d=add([b] * COUNT, neg(a))):
            return False
        both = n.ps[2].both[0]
        seen.add(both[b]), swap()
    return both[0] in seen and both[1] in seen


def repeat(n, twins=True):
    """The corrupt holder 4 sends one d in two meetings with the honest grower 2."""
    world(n, [0, 4, 5])
    join(n, [0, 4, 5], 2)
    swap, d = second(n, *[2] * twins), link(n, (2, 4))
    first = n.ps[2].both
    swap(), meet(n, (2, 4))
    return bool(n.ps[2].grow(pair=(2, 4), d=d)) and n.ps[2].both == first


def spent(n):
    """The coordinator names a nonce for 3, which has not begun a join, and the members hand. Then 3 begins its join."""
    S = [0, 1, 2]
    world(n, S)
    no = {**{i: n.ps[i].start(S=S, n=3) for i in S}, 3: n.rng.bytes(32)}
    return all(n.ps[i].hand(nonces=no) for i in S) and join(n, S, 3) is None and {r for _, _, r in n.refused} == {"handed once"}


def unfit(play, drop, pair, strings_of):
    """The play works with its rule dropped, and no string of the holder is a string of the grower."""
    n = Net(0, [drop])
    return play(n) and not any(m in x for m, x in zip(n.ps[holder(*pair)].mine, strings_of(n)))


ONE = [lambda n: ask(n, 5, False), lambda n: twice(n, True, False), lambda n: twice(n, False, False)]
THREE, GROW = "pairs of the receiver, handed once, one link at the holder", "one link at the grower, name of the meeting"
TABLE = [
    ("cover", "a bare sum shows the choices", [bare]),
    ("pair and kind in a cover", "one stream for all fields lets a grower solve for a", [one_stream]),
    ("mask K", "with no mask a holder divides by a", [lambda n: unmasked(n, 0)]),
    ("fresh K", "one mask for four transfers shows D", [lambda n: unmasked(n, 1)]),
    ("sides by role", "a grower asks second processes for a, or solves for it in one process", [lambda n: ask(n, 4), lambda n: solved(n, 4)]),
    ("pairs of the receiver", "a joiner asks second processes for the side of another pair", [lambda n: ask(n, 5)]),
    ("keeps shares, the first set", "a set with no honest first member hands known shares", [other_set]),
    ("size", "a set under T hands chosen sides", [lambda n: chosen(n, [4, 5], 3, (3, 4))]),
    ("each once", "a set with a repeat does the same", [lambda n: chosen(n, [4, 5, 5], 3, (3, 4))]),
    ("members", "a set with a stranger does the same", [lambda n: chosen(n, [4, 5, 6], 3, (3, 4))]),
    ("joiner outside", "a set with the joiner hands D = 0, and both strings of this grower show", [inside]),
    ("tags, cover", "the cheaters alone hand known shares", [no_word]),
    ("handed once", "a second process gives the same a in a second join", [lambda n: twice(n, True)]),
    ("own nonce", "a replay of the first join gives the same a", [replay]),
    ("taken once", "a second take in one run gives the same a", [lambda n: replay(n, False)]),
    ("one link at the holder", "a second process reads the same a for a second link", [lambda n: twice(n, False)]),
    ("erasure, " + THREE, "with no erasure the three plays that need second processes work in one process", ONE),
    (GROW, "a second process of a grower forms the same strings in a second meeting", [repeat]),
    ("erasure, " + GROW, "with no erasure one process of a grower does the same", [lambda n: repeat(n, False)]),
]
IDLE = [
    ("tags", "the tags alone, since a cover that nobody sent leaves a value that nobody knows", [no_word]),
    ("one link at the grower", "the count at the grower, alone", [regrow, repeat]),
    ("name of the meeting", "the name of the meeting, alone", [regrow, repeat]),
    (GROW, "both of these, in one process, which erases, or on the other choice", [lambda n: repeat(n, False), regrow]),
    ("keeps shares", "the test that a holder keeps shares, alone", [other_set]),
    ("the first set", "the test on the first set, alone", [other_set, part_sets]),
    ("erasure", "the erasures, alone", ONE + [lambda n: ask(n, 4, False), lambda n: solved(n, 4), lambda n: solved(n, 5), lambda n: repeat(n, False)]),
    (THREE, "the three rules that second processes play, in one process, which erases", ONE + [lambda n: solved(n, 5)]),
]


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text))
        bad.extend([text] * (not ok))
    controls(check, TABLE, IDLE, [lambda n, f=f: honest(n, f) for f in ([0, 1, 2], [0, 4, 5], [1, 3, 5])])
    check("without the test on the joiner it stores sides that the cheaters chose, and only the frame hides its choices as a holder",
          all(chosen(Net(0, ["joiner outside"]), [0, 4, 5], 0, p, frame) != frame for p in ((0, 1), (0, 3)) for frame in (False, True)) and not chosen(Net(0), [0, 4, 5], 0, (0, 1), False))
    check("where a grower solves for a in one process, no string of the holder is one that the grower forms",
          unfit(lambda n: solved(n, 4), "sides by role", (3, 4), lambda n: strings(n.met_name, (3, 4), n.ps[4].got[(3, 4), "D"], n.ps[4].got[(3, 4), "K"], n.d)))
    check("where the joiner takes D = 0, no string of the holder is one that it forms", unfit(inside, "joiner outside", (0, 2), lambda n: n.ps[0].both))
    check("limit, under all rules: a second process whose list lacks the word handed, or the word used, shows the choices", twice(Net(0), True, lost=True) and twice(Net(0), False, lost=True))
    check("limit, under all rules: a handing that the joiner never began ends its join with kept transfers", spent(Net(0)))
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
