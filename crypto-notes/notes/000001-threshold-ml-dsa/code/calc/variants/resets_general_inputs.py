"""Masks and link keys under copies (proofs/resets-general.md): parties that take messages by Tables A and B, and the plays of Table C.

Run:  python3 resets_general_inputs.py   (under one minute)

The parties are in _resets_general_parties.py and the network in _resets_general_world.py. Unless a play says otherwise, party 0 is corrupt, party 1 is copied and party 2 is good.
While all rules hold, a play stays inside the bound on corrupt and copied signers, but for two_lists and frozen. The adversary forms tags, MACs and pads only under keys that follow from its view.
Hashes, the KEM and the one-way image are ideal, values are linear forms over a small field, and the rank of the view judges what shows. The signature is a linear check, not ML-DSA.
Nodes are hashes of public values, which a play may read from a process. If party 1 refuses a false or old ciphertext of a link, it is handed the true one, and the session runs on it.
"""
import sys

from _resets_general_world import *

FIVE, TWO = dict(N=5, T=3, sets={(0, 1, 2, 3, 4): 4}), dict(N=4, T=3, f=2, C=(0, 3), sets={(0, 1, 2): 3})
play = lambda f, *a, **k: lambda n: f(n, *a, **k)
some = lambda w, *I: {i: w.p[i] for i in I}


def sums(n, world, senders=None, S=None, tags=None, key=False):
    """Copies of party 1 answer two false sums, and all answer the true one. The goal is a share, or the key."""
    w = World(n, **world)
    W = w.ahead(S or min(w.d["sets"]))
    P = some(w, *w.mine)
    kept = w.twins(1)
    w.answer(P, W)
    for x in (5, 6):
        for Q in senders or (None,):
            w.answer(w.twins(1, of=kept) | w.twins(*w.C & set(w.mine)), Lin(x), Q, tags=tags and (lambda i, got, m: tags(w, kept[1], got, m) if i == 1 else []), fake=w.C)
    return w.opens() if key else w.shows()


def requests(n, how):
    """Copies of party 1 take two messages, or one takes no approval. They meet again on one sum."""
    w = World(n)
    w.begin(w.p)
    mine = w.deal(w.p)
    for x in (0, 1):
        P = w.twins(1)
        w.image(P, mine, msg=b"ab"[x:x + 1] if how == "two" else b"m", yes={1} if how == "two" or x else set())
        w.answer(P, Lin(5))
    return w.opens()


def moved(n, fit):
    """Copies of party 1 take points of the corrupt dealer that differ by known amounts, under the digests of the first point or under new ones, at 16 nodes that never close.
    Two copies that both accept differ by the amount, and two that both reject do not differ. The goal is the secret verdict on the first point."""
    S, w = (0, 1, 2), World(n, reject=3)
    w.begin(w.p)
    mine, seen, true = w.deal(w.p), [], []
    point = lambda by: (lambda b, v: {**mine, 1: {0: (b[:LEN], v[0])}})(*w.forge(0, S, w.p[1].ses["tau"], 0, by))
    for x in range(16):
        first, z = point(0), []
        for by in range(16):
            P = w.twins(1)
            w.image(P, point(by) if by else first, msg=bytes([x]), digests=None if fit else [H("private", first[j]) for j in S])
            A = P[1].ses["att"][0]
            true += [bool(A["abort"] or P[1].rejects(A, 3, chal(A["mu"], Lin(5))))] if by == 0 else []
            z.append(w.answer(P, Lin(5)).get(1))
        gaps = [(by, y["z"][None][0] - z[0]["z"][None][0]) for by, y in enumerate(z) if by and y]
        seen.append(next((gap == 0 for by, gap in gaps if gap == 0 or gap == weight(S, 1) * by), None))
    return seen == true and len(set(true)) == 2


def false_points(n, how):
    """No copy. Ciphertexts of the base are forged under the number of the honest dealer, whom the senders leave out, or they move between ten sessions and between the two dealers."""
    if how == "forged":
        w = World(n, **FIVE)
        w.begin(w.p)
        mine, (b, v) = w.deal(w.p), w.forge(1, min(w.d["sets"]), w.p[1].ses["tau"], 0)
        for x, j in enumerate((0, 2, 3, 4)):
            mine[j][1] = (b[LEN * x:LEN * x + LEN], v[x])
        w.answer(w.p, w.image(w.p, mine), (0, 2, 3, 4))
        return w.opens()
    w, plan = World(n), dict(a="dj", b="a-", c="ab", d="ac", e="d-", f="ae", g="af", h="gg", i="h-", j="i-")      # the sessions whose point of dealer 1 goes to party 2 under the numbers 0 and 1
    P = {x: {i: w.new(i) for i in w.p} for x in plan}
    mine = {x: w.begin(P[x]) and w.deal(P[x]) for x in plan}
    true = {x: mine[x][2][1] for x in plan}
    for x in plan:
        b, v = w.forge(0, (0, 1, 2), P[x][2].ses["tau"], 0)
        mine[x][2] = {o: true.get(y, (b[LEN:], v[1])) for o, y in enumerate(plan[x])}
        w.answer(P[x], w.image(P[x], mine[x]))
    return w.opens()


def chain(n):
    """A copy from one session meets the node of another."""
    w = World(n)
    w.ahead()
    kept, B = w.twins(1), {i: w.new(i) for i in w.p}
    w.answer(w.p, Lin(5)), w.answer(kept, Lin(6)), w.ahead(P=B), w.answer(B, Lin(6))
    return w.opens()


def attempts(n, numbers, count=False):
    """No copy. The attempts with these numbers run in one session."""
    w, signed = World(n), 0
    w.begin(w.p)
    for x, a in enumerate(numbers):
        W = w.image(w.p, w.deal(w.p, a), a=a)
        w.answer(w.p, W if count else Lin(5 + x), a=a)
        signed += W != 1 and w.signs(b"m", W)
    return signed > w.d["cap"] if count else w.opens()


def again(n):
    """No copy. Round 3 is asked twice."""
    w = World(n)
    w.answer(w.p, w.ahead()), w.answer(w.p, Lin(5))
    return w.opens()


def reopened(n):
    """No copy. A second opening request names a smaller admitted set while an attempt runs."""
    w = World(n, N=5, sets={(0, 1, 2, 3, 4): 5, (0, 1, 2): 3, (0, 3, 4): 3})
    w.ahead()
    for x, Q in ((5, (0, 1, 2)), (6, (0, 3, 4))):
        P = w.twins(0) | some(w, *Q[1:])
        [p.open(S=Q, request=OPEN, strings=[w.strings[j] for j in Q]) for p in P.values()]
        w.answer(P, Lin(x), Q)
    return w.opens()


def groups(n, listed, **extra):
    """No copy. Two groups of three among five answer two sums on one nonce."""
    w = World(n, N=5, T=3, sets={(0, 1, 2, 3, 4): listed})
    w.ahead(**extra)
    for x, Q in ((5, (0, 1, 2)), (6, (0, 3, 4))):
        w.answer(w.twins(0) | some(w, *Q[1:]), Lin(x), Q)
    return w.opens()


def few(n, listed):
    """The key lies at degree 1 under the threshold 3. Two parties sign."""
    w = World(n, N=5, T=3, deg=1, sets={(0, 1, 2, 3, 4): 4} | ({(0, 1): 2} if listed else {}))
    W = w.ahead((0, 1))
    w.answer(some(w, 0, 1), W, (0, 1))
    return w.forged(b"m", W)


def plain_run(n, known=False, extra={}, **world):
    """No copy. One session runs to its end, with a known draw at party 1 or with fields of the coordinator in the opening request.
    With low the nonce has a lower degree than the key, so single responses show a sum on the key."""
    w = World(n, **world)
    w.p[1].supply = [n.show(n.rng.bytes(32))] if known else []
    w.answer(w.p, w.ahead(**extra))
    return n.fixes() > len(w.C) if "low" in world else w.opens()


def old_list(n):
    """A new process of the good party is handed the old list of strings."""
    w = World(n)
    W = w.ahead()
    kept, mine, P = w.twins(0, 1), w.mine, {2: w.new(2)}
    w.answer(w.p, W), w.begin(P, strings=dict(enumerate(w.strings))), w.deal(P), w.image(P, mine), w.answer(kept | P, Lin(5))
    return w.opens()


def two_lists(n):
    """One machine stands on two lists of one key, and its draw repeats. The cheaters copy the strings of good parties."""
    A = World(n)
    B, rho = World(n, C=(2,), shared={1: A.disk[1]}, key=A.poly[0]), n.rng.bytes(32)
    P = [{i: w.new(i, *[rho] * (i == 1)) for i in range(3)} for w in (A, B)]
    u = [[n.see(p.start(record=w.rec[i]))["u"] for i, p in Q.items()] for w, Q in zip((A, B), P)]
    for w, Q in zip((A, B), P):
        [p.open(S=(0, 1, 2), request=OPEN, strings=[u[1][0], u[0][1], u[0][2]]) for p in Q.values()]
        w.answer(Q, w.image(Q, w.deal(Q)))
    return A.opens()


def two_shares(n):
    """Party 1 holds an old and a new share of the key, and starts on each with one draw. The goal is their difference."""
    w = World(n, T=3)
    g, rho = [Lin(0)] + list(n.stream(n.rng.bytes(32), 2, "refresh")), n.rng.bytes(32)
    w.second([at(w.poly, i) + at(g, i) for i in range(3)])
    w.p[1].supply = [rho]
    w.ahead()
    P, w.rec[1] = {1: w.new(1, rho)}, 1
    w.begin(P, strings=dict(enumerate(w.strings))), w.round(P, 1, {1: {}}), w.image(P, w.mine)
    w.answer(P, Lin(5)), w.answer(w.p, Lin(5))
    return n.spans(at(g, 1))


def mixed(n, how):
    """No copy. Each party holds two records on one list and one set of pair keys: two forms of one key, or two keys, of which the second is known."""
    if how == "forms":      # an echo with a nonce of full degree, and masks with a nonce of low degree
        w = World(n, N=5, T=4, sets={(0, 1, 2, 3, 4): 4}, form="echo")
        w.second(form="masked", deg=1)
        w.rec[1] = 1
        w.answer(w.p, w.ahead())
        return n.fixes() > 1
    w = World(n)
    w.second([Lin(16 + 5 * i) for i in range(3)], pk=b"known key")
    if how == "approval":
        w.p[2].approve(1, dict(msg=b"m", S=(0, 1, 2), name=0)), w.begin(w.p)
        W = w.image(w.p, w.deal(w.p), yes={0, 1})
    else:
        w.rec[2] = 1
        W = w.ahead() * (weight((0, 1), 1) * pow(weight((0, 1, 2), 1), -1, PRIME))
    w.answer(w.p, W)
    return w.forged(b"m", W)


def repeated(n, how):
    """The draw of one party repeats in two sessions, each with a good party."""
    rho = n.rng.bytes(32)
    if how == "sets":      # the description names the dealers
        runs = ((0, 2, 3, 4), (0, 1, 2, 3))
        w = World(n, N=5, T=3, f=2, C=(2, 3), sets=dict.fromkeys(runs, 4), dealers=(0, 2, 3))
        P = [{i: w.new(i, *[rho] * (i == 0)) for i in S} for S in runs]
        u = [{i: n.see(p.start(record=0))["u"] for i, p in Q.items()} for Q in P]
        [p.open(S=S, request=OPEN, strings=[u[0][0], u[1][1], ZERO, u[0][4]]) for S, Q in zip(runs, P) for p in Q.values()]
    else:
        w = World(n)
        P = [{i: w.new(i, *[rho] * (i == 1)) for i in range(3)} for _ in range(2)]
        [w.begin(Q) for Q in P]
    for x, Q in enumerate(P):
        w.answer(Q, w.image(Q, w.deal(Q), msg=bytes([x])))
    return w.opens()


def opening(n):
    """The opening request holds the message. A copy of party 1 is opened on another one."""
    w = World(n, ask=0)
    u = [n.see(p.start(record=0))["u"] for p in w.p.values()]
    kept = w.twins(1)
    [p.open(S=(0, 1, 2), request=b"A", strings=u) for p in w.p.values()], kept[1].open(S=(0, 1, 2), request=b"B", strings=u)
    mine = w.deal(w.p)
    W = w.image(w.p, mine)
    w.round(kept, 1, {1: {}}), w.image(kept, mine), w.answer(w.p, W), w.answer(kept, W)
    return w.opens()


def level(n, how):
    """Three signers. One approves nothing or another request, requests differ, the digest is the coordinator's, or the request names a fourth party."""
    w = World(n, N=4, T=3, sets={(0, 1, 2): 3}, level4=True)
    S, P = (0, 1, 2), some(w, 0, 1, 2)
    w.begin(P, S)
    asked = {i: dict(msg=b"B" if how == "digest" or how == "two" and i == 2 else b"A", S=S, name=i * (how == "name")) for i in S}
    each = {i: dict(request=asked[i], mu=H("mu", b"A"), requests=[H(asked[j]) for j in S]) for i in S} if how in ("two", "name", "digest") else None
    if how == "other":
        w.p[2].approve(0, dict(msg=b"B", S=S, name=0))
    W = w.image(P, w.deal(P), msg=b"A", yes={0, 1} if how in ("none", "other") else None, names=(0, 1, 2, 3) if how == "names" else None, each=each)
    w.answer(P, W)
    return w.forged(b"A", W)


def four(n, form, h, senders=None, other=False):
    """No copy. Five signers, with the approval in the last round. Party 4 does not approve. With other, they run a second description of the key that leaves level 4 out."""
    S = (0, 1, 2, 3, 4)
    w, q = World(n, N=5, T=3, sets={S: h}, form=form, level4=True, ask=3), dict(msg=b"A", S=S, name=0)
    if other:
        w.second(level4=False)
        w.rec = [1] * 5
    W = w.ahead()
    [w.p[i].approve(w.rec[i], q) for i in range(4)]
    w.answer(w.p, W, senders or S, more=dict(request=q))
    return w.forged(b"A", W)


def listed(n, **world):
    """Copies of party 1 are handed each value of their own entry, at 16 nodes that never close. The goal is the secret entry at each."""
    w = World(n, bits=True, **world)
    w.begin(w.p)
    mine, seen, true = w.deal(w.p), [], []
    for x in range(16):
        P = w.twins(1)
        w.image(P, mine, msg=bytes([x]))
        true.append(P[1].ses["att"][0]["bit"][0])
        m = [n.see(P[1].twin().three(attempt=0, W=Lin(5), P=(0, 1, 2), shift=0, bits=[b"\0", bytes([y]), b"\0"])) for y in range(3)]
        m = [y and (y["z"][None][0] if "z" in y else y["tags"]) for y in m]
        odd = [y for y in range(3) if m[y - 1] is m[y - 2] or m[y - 1] is not None and m[y - 2] is not None and m[y - 1] == m[y - 2]]
        seen.append(odd[0] if len(odd) == 1 else None)
    return seen == true


def skipped(n):
    """The tags of round 2 are held back. All are asked to answer one made-up sum, and copies of parties 0 and 1 two more, where party 1 gets the tag of party 0 alone."""
    w = World(n, **FIVE | dict(T=4, form="wait"))
    w.begin(w.p)
    w.image(w.p, w.deal(w.p), tags=lambda i, got, m: [])
    kept = w.twins(0, 1)
    w.answer(w.p, Lin(4))
    for x in (5, 6):
        w.answer(w.twins(0, 1, of=kept), Lin(x), fake=(0,))
    return w.shows()


def boxes(n):
    """Copies take shifts with no digest under one seal, on two sums. The goal is the share."""
    p, z = Sealer(n), []
    for W in (5, 6):
        base, left = p.three(W=W, shift=0)["box"], range(PRIME)
        for d in [1 << k for k in range(15)] + [PRIME - (1 << 14), PRIME // 3]:
            seen = int.from_bytes(xor(base, p.three(W=W, shift=d)["box"]), "little")
            left = [x for x in left if x ^ (x + d) % PRIME == seen]
        z.append(left)
    return len(z[0]) == len(z[1]) == 1 and (z[0][0] - z[1][0]) * pow(chal(b"m", 5) - chal(b"m", 6), -1, PRIME) % PRIME == p.share


def redrawn(n):
    """Two copies deal at one node. The goal is the difference of their points, which is not zero."""
    w = World(n)
    w.begin(w.p)
    kept = w.twins(1)
    mine = w.deal(w.p)
    w.deal(kept)
    for P in (w.p, kept):
        w.image(P, mine), w.answer(P, Lin(5))
    gap = w.p[1].ses["att"][0]["own"] - kept[1].ses["att"][0]["own"]
    return gap != 0 and n.spans(gap)


def verdicts(n, how):
    """Copies of party 1 step on 16 nodes that never close. The goal is its secret verdict at each."""
    w = World(n, reject=2 if how == "later" else 3, **{"slot": dict(T=3, form="list"), "tags": dict(T=3, form="echo"), "unsent": dict(form="tags")}.get(how, {}))
    w.begin(w.p)
    mine, seen, true = w.deal(w.p), [], []
    for x in range(16):
        P = w.twins(1)
        w.image(P, mine, msg=bytes([x]))
        p, A = P[1], P[1].ses["att"][0]
        true.append(bool(A["abort"] or p.rejects(A, 3, chal(A["mu"], Lin(5)))))
        a, b = (w.answer(w.twins(1, of=P), Lin(5), shift=t * (how == "shift")).get(1) for t in (0, 1))
        if how == "tags":
            seen.append(p.twin().three(attempt=0, W=Lin(5), P=(0, 1, 2), shift=0) is None)
            continue
        if how == "unsent":
            seen.append("z" not in a)
            continue
        if how == "slot":      # the slot of the corrupt sender holds only the gate that it shares
            seen.append(not n.plain(a["z"][0][0]))
            continue
        gap = a and b and b["z"][None][0] - a["z"][None][0]
        seen.append(a is None if how in ("clear", "later") else gap is not None and (gap != 0 if how == "source" else gap == 0))
    return seen == true and len(set(true)) == 2


def old_entry(n, **world):
    """No copy. In 16 sessions party 2 is handed a ciphertext of an older session, and aborts. The goal is each digit that reads the old point, which is hidden, beside a known one."""
    w = World(n, T=3, bits=True, **world)
    w.answer(w.p, w.ahead(), more=dict(bits=w.bits))
    old, dk, seen, true = w.mine[2][1], w.disk[2]["records"][0]["dk"], [], []
    for x in range(16):
        P = {i: w.new(i) for i in w.p}
        w.begin(P)
        mine = w.deal(P)
        mine[2][1] = old
        w.image(P, mine)
        known, hidden = (v - n.stream(n.decaps(dk, b[:32]), 1, "pad")[0] for b, v in (mine[2][0], old))
        seen.append(w.bits[2] if n.spans(known) and not n.spans(hidden) else None)
        true.append(bytes([H("bit", known + hidden, H("mu", b"m"))[0] % 3]))
    return seen == true


def zero(n, false=True):
    """No copy. A false ciphertext makes party 1 abort. The goal is the single response of party 2."""
    w = World(n, T=3)
    w.begin(w.p)
    mine = w.deal(w.p)
    if false:
        mine[1][0] = (n.rng.bytes(LEN), mine[1][0][1])
    w.image(w.p, mine), w.answer(w.p, Lin(5))
    A = w.p[2].ses["att"][0]
    return n.spans(A["y"] + chal(A["mu"], Lin(5)) * at(w.poly, 2))


old_tag = lambda w, p, got, m: [(0, got[0]), (2, w.n.use(w.p[2].tag(w.p[2].key(1, "out"), 2, 1, w.p[2].ses["att"][0]["node"][3])))]      # the tag that party 2 sent on the true sum
ECHO = dict(T=3, form="echo")
A = [("least size", "each listed set has T members: two parties sign", [play(few, True)]),
     ("quorum", "m + f < 2h: the key, with no copy", [play(groups, 3)]),
     ("echo of all", "h = m at an echo, for level 4: a forgery at level 4", [play(four, "echo", 4)]),
     ("level of key", "level 4 in each record of the key: the same", [play(four, "mask", 4, (0, 1, 2, 3), True)]),
     ("record", "the string hashes the record: the difference of two shares", [two_shares]),
     ("record, node description", "the same with the description in the first node: the key, from two lists of one key, outside the theorem", [two_lists]),
     ("open once", "one opening request: the key, with no copy", [reopened]),
     ("node key, node description", "the first node reads the public key, and the description that holds it: a forgery at level 4", [play(mixed, "keys")]),
     ("node description", "it reads the description: sums on the key, with no copy", [play(mixed, "forms")]),
     ("node set", "it reads the set: the key, from a repeated draw", [play(repeated, "sets")]),
     ("node opening", "it reads the opening request: the key", [opening]),
     ("node strings", "it reads the strings: the key, from a repeated draw", [play(repeated, "strings")]),
     ("own key, record", "seed and string under the own key, with the hash of the record: the key, from a known draw", [play(plain_run, True)]),
     ("seed label", "seed and string apart: the key", [plain_run]),
     ("admitted", "a set that the description admits: a share; two parties sign", [play(sums, TWO, S=(0, 1, 3)), play(few, False)]),
     ("own string", "the own string: the key", [old_list]),
     ("h", "h from the description: the key, with no copy", [play(groups, 4, h=3)]),
     ("form", "forms from the description: a sum on the key, with no copy", [play(plain_run, extra=dict(form="wait"), T=3, low=True)]),
     ("once", "each round once: the key, with no copy", [again]),
     ("stop", "a stop for good: the key", [play(requests, "none")]),
     ("node chain", "the node reads the node before: the key", [chain]),
     ("node sum", "it reads the sum: the key", [play(sums, {}, key=True)]),
     ("node request", "it reads the request: the key", [play(requests, "two")]),
     ("node senders", "it reads the senders: a share", [play(sums, FIVE, ((0, 1, 2, 3, 4), (1, 2, 3, 4)))]),
     ("node list", "it reads a list: 16 secret entries", [listed]),
     ("own entry", "no clear test of the own entry: the same", [listed]),
     ("echo first, own entry, unsent field", "no round before the echo of the last, with both bars on a clear test of an entry that waits: the same", [play(listed, T=3, form="wait")]),
     ("node digests", "the node reads the digests: 16 verdicts", [play(moved, True)]),
     ("own digest", "the own digest: the same", [play(moved, False)]),
     ("node attempt", "the node names the attempt: the key, with no copy", [play(attempts, (0, 1))]),
     ("begun", "an attempt begins once: the key, with no copy", [play(attempts, (0, 0))]),
     ("attempt range", "the range of attempts: one signature past the cap", [play(attempts, (0, 1, 2), True)]),
     ("senders inside", "senders lie in S: a share", [play(sums, TWO, ((0, 1, 3),))]),
     ("senders once", "each stands once: the key", [play(sums, {}, ((0, 0, 1),), key=True)]),
     ("senders count", "h or more: the key", [play(sums, {}, ((0, 1),), key=True)]),
     ("approval", "the approval: a forgery at level 4", [play(level, "none")]),
     ("approval request", "it names the request: the same", [play(level, "other")]),
     ("approval record", "it names the record: the same", [play(mixed, "approval")]),
     ("approval first", "it comes before the tags: the same", [play(four, "echo", 5)]),
     ("common request", "one request for all: the same", [play(level, "name")]),
     ("digest formed", "the digest of the message is formed: the same", [play(level, "digest")]),
     ("common request, digest formed", "both, where the first f + 1 signers test the digest: the same", [play(level, "two")]),
     ("all send", "all of S send: the same", [play(four, "mask", 4, (0, 1, 2, 3))]),
     ("names set", "the request names S: the same", [play(level, "names")]),
     ("coins on node", "coins from the node: a difference of two points", [redrawn]),
     ("mask node", "masks read the node of their round: the key", [play(sums, {}, key=True)]),
     ("gates", "gates on entries: a share", [play(sums, dict(T=3, form="list"))]),
     ("gate slot", "a stream for each slot: a share", [play(sums, dict(T=3, form="list"))]),
     ("ciphertext", "a ciphertext as the entry: the key, with no copy", [plain_run]),
     ("base tag", "the base ties a ciphertext to its ends and its run: the key, with no copy", [play(false_points, "forged"), play(false_points, "moved")]),
     ("abort hidden", "an abort under the mask: 16 verdicts", [play(verdicts, "clear")]),
     ("abort coins", "its value from the node: the same", [play(verdicts, "source")]),
     ("abort later", "in later rounds too: the same", [play(verdicts, "later")]),
     ("abort own slot", "in the own slot of a list alone: the same", [play(verdicts, "slot")]),
     ("abort entry", "in place of the own entry of a list too: 16 digits that read an old point, with no copy", [old_entry, play(old_entry, form="wait")]),
     ("tags always", "tags leave whatever the verdict: the same", [play(verdicts, "tags")]),
     ("unsent field", "a field behind the echo decides nothing before it has left: the same", [play(verdicts, "unsent")]),
     ("shift both", "an input with no digest moves this value too: the same", [play(verdicts, "shift")]),
     ("abort uniform", "a uniform value: the single response of the good party", [zero]),
     ("tags", "the test of tags: a share", [play(sums, ECHO, tags=lambda w, p, got, m: [(0, got[0]), (2, w.n.rng.bytes(32))])]),
     ("tag node", "tags name the node: the same", [play(sums, ECHO, tags=old_tag)]),
     ("tags count", "h - 1 tags: the same", [play(sums, ECHO, tags=lambda w, p, got, m: [(0, got[0])])]),
     ("tags once", "of distinct signers: the same", [play(sums, ECHO, tags=lambda w, p, got, m: [(0, got[0])] * 2)]),
     ("tags inside", "of signers in S: the same", [play(sums, TWO | dict(form="echo"), tags=lambda w, p, got, m: [(0, got[0]), (3, got[3])])]),
     ("tag ends", "tags name both ends: the same", [play(sums, ECHO, tags=lambda w, p, got, m: [(0, got[0]), (2, m["tags"][2])])]),
     ("tag label", "tags and masks apart: a sum on the key, with no copy", [play(plain_run, form="tags", T=3, low=True)])]


def linked(n, form, exchange="plain", f=2, **k): return World(n, T=3, f=f, form=form, exchange=exchange, **k)      # f = 2 counts the corrupt party and the fall
def falls(w, *copies): w.p[2].end(), w.fall(2, *copies)
def alone(w): return w.begin(some(w, 0, 1)) and w.split(some(w, 0, 1), (0, 2))      # a session in which party 2 never sends
def forms(f, *a, of=("wait", "seal", "mask"), **k): return [play(f, form, *a, **k) for form in of]


def late(n, form, how=None, **k):
    """A copy of party 1 is stored before round 3. Party 2 ends its period and falls, and the copy answers a second sum."""
    w = linked(n, form, **k)
    if how == "known":
        w.p[2].supply = [n.show(n.rng.bytes(32))]
    if how == "keys":
        w.link(w.p, keys=[n.pair("kem")[1] for _ in w.p])
        n.show([sk for ek, sk in n.sks.items() if ek not in w.d["link"] + w.d["base"]])
    W = w.ahead()
    kept = w.twins(1)
    w.answer(w.p, W)
    if how != "known":
        falls(w)
    if how == "period":
        w.hello(kept), kept[1].take(**w.false(kept[1], 0))
    if how in ("link", "period"):
        kept[1].take(**w.false(kept[1], 2))
    w.answer(kept, Lin(5), fake=(0, 2))
    return w.shows()


def one_key(n, form, i):
    """Party i alone is handed a KEM key of the adversary for the other honest party. Party 2 then falls."""
    w, (sk, ek) = linked(n, form), n.pair("kem")
    n.show(sk)
    keys = [ek if j == 3 - i else x for j, x in enumerate(w.d["link"])]
    w.link(w.p, hello=w.hello(some(w, 0, 3 - i)) | w.hello(some(w, i), keys=keys))
    falls(w)
    return alone(w)


def waiting(n, form):
    """The ciphertext toward party 2 is held back, so its own secret waits."""
    w = linked(n, form)
    w.link(w.p, skip={(2, 1)})
    falls(w)
    return alone(w)


def swapped(n, form, how, exchange="plain"):
    """While all stand, party 1 is handed a ciphertext of the adversary, with a false MAC or with its own MAC, or its own ciphertext."""
    w = linked(n, form, exchange, 1 if how == "no fall" else 2)
    m, p = w.hello(w.p), w.p[1]
    w.link(some(w, 0, 1), hello=m)
    x = w.false(p, 2) if how != "own" else dict(peer=2, **m[1]["out"][2])
    if how == "back":
        x["mac"] = n.use(p.mac(1, 2, p.per["own"][2][0], x["ct"], 0))      # the MAC that party 1 has just sent
    if how == "own" and exchange == "confirmed":
        x["mac"] = n.see(p.confirm(peer=2, ct=x["ct"]))["mac"]
    p.take(**x), w.link(some(w, 1, 2), hello=m)
    if how != "no fall":
        falls(w)
    return alone(w)


def early(n, form, how):
    """A copy of party 1 is stored before it has its link to party 2, with the state of its source or with its string. It resumes once, after the fall."""
    w = linked(n, form)
    m, rho = w.hello(w.p), n.rng.bytes(32)
    w.p[1].supply = [rho]
    if how == "source":
        kept = w.twins(1)
        w.link(w.p, hello=m), w.begin(w.p)
    else:
        w.link(w.p, {(1, 2)}, m), w.begin(w.p)
        kept = w.twins(1)
        w.p[1].take(peer=2, **m[2]["out"][1])
    mine = w.deal(w.p)
    w.answer(w.p, w.image(w.p, mine))
    falls(w)
    kept[1].take(**w.false(kept[1], 2))
    if how == "source":
        kept[1].take(peer=0, **m[0]["out"][1]), w.begin(kept, strings=dict(enumerate(w.strings)))
    w.round(kept, 1, {1: {}}, fake=(0, 2)), w.image(kept, mine, fake=(0, 2)), w.answer(kept, Lin(5), fake=(0, 2))
    return w.shows()


def turn(w):
    for p in w.p.values():
        p.end()
        p.clock += 1


def replay(n, form, exchange, how=None):
    """The draw of party 2 is known in period 0 and secret in period 1, where party 1 is handed the old ciphertext. With late, the exchange of period 0 was left open at party 2."""
    w, extra = linked(n, form, exchange), dict(exchange="plain") if how == "plain" else {}
    w.p[2].supply = [n.show(n.rng.bytes(32))]
    old = w.link(w.p, {(2, 1), (1, 2)} if how == "late" else (), **extra)
    turn(w)
    m, x = w.hello(w.p, **extra), dict(old[2]["out"][1])
    w.link(some(w, 0, 1), hello=m)
    if w.p[1].per["ex"] in ("confirmed", "both"):
        n.see(w.p[1].confirm(peer=2, ct=x["ct"]))
    if how == "late":
        x["mac"] = (n.see(w.p[2].late(peer=1, ct=m[1]["out"][2]["ct"])) or dict(mac=ZERO))["mac"]
    w.p[1].take(peer=2, p=0, **x), w.link(some(w, 1, 2), hello=m)
    falls(w)
    return alone(w)


def returned(n, form, named):
    """The secret link draw of party 2 is served again in period 1. With named, a copy from period 0 shows at the fall.
    Else all link draws and the draw of the session of party 1 return, and party 2 falls before it erases. Party 1 is handed its own string beside the old strings of its peers."""
    w, rho = linked(n, form, "numbered", named=named), [n.rng.bytes(32) for _ in range(4)]
    n.show(rho[3])
    def serve(): w.p[2].supply, w.p[1].supply, w.p[0].supply = rho[:1], rho[1:3] * (not named), rho[3:] * (not named)
    serve()
    m = w.hello(w.p)
    old = w.p[2].twin()
    w.link(w.p, hello=m)
    if not named:
        w.answer(w.p, w.ahead())
    turn(w), serve()
    w.link(w.p)
    if named:
        W = w.ahead()
        kept = w.twins(1)
        w.answer(w.p, W), falls(w, old)
    else:
        kept = some(w, 1)
        w.begin(kept, strings={j: w.strings[j] for j in (0, 2)}), w.fall(2), w.image(kept, w.deal(kept, fake=(0, 2)), fake=(0, 2))
    w.answer(kept, Lin(5), fake=(0, 2))
    return w.shows()


def frozen(n, form):
    """Nobody falls. A copy of party 2 from period 0 tags for a process of party 1 that took the old ciphertext in period 1."""
    w = linked(n, form, f=1)
    old = w.link(w.p)
    F = w.p[2].twin()
    turn(w)
    w.link(some(w, 0, 1)), w.p[1].take(peer=2, **old[2]["out"][1])
    P = some(w, 0, 1) | {2: F}
    w.begin(P)
    return w.split(P, (0,))


def relink(n, form, how):
    """A copy of party 1 holds its links. Inside the period, after the fall, it is handed a new link and copied."""
    w = linked(n, form)
    w.link(w.p)
    falls(w)
    if how == "period":
        w.link(some(w, 0, 1))
    w.p[1].take(**w.false(w.p[1], 2))
    return alone(w)


def borrowed(n, form):
    """Links are made under a second record with the plain exchange, and are offered to the record with the numbered one."""
    w = linked(n, form, "numbered", named=True)
    w.second([Lin(7 + i) for i in range(3)], exchange="plain", named=False, pk=b"other key")
    w.rec = [1, 1, 1]
    w.p[2].supply = [n.show(n.rng.bytes(32))]
    old = w.link(w.p)
    turn(w)
    w.link(some(w, 0, 1), hello=w.hello(w.p)), w.p[1].take(peer=2, **old[2]["out"][1])
    falls(w)
    w.rec = [0, 0, 0]
    return alone(w)


def restarted(n, form):
    """Party 2 starts again late in period 0, its secret draw returns unseen, and it falls under the next number."""
    w, rho = linked(n, form, "numbered", named=True), n.rng.bytes(32)
    w.p[2].supply = [rho]
    W = w.ahead()
    kept, q = w.twins(1), w.new(2, rho)
    w.answer(w.p, W), w.p[2].end(), w.hello({2: q}), q.tick(True), w.fall(2, q)
    w.answer(kept, Lin(5), fake=(0, 2))
    return w.shows()


def after(n, form):
    """A copy of party 2 is stored after its links, on a known draw. In the next period it is asked to confirm, and it shows at the fall."""
    w = linked(n, form, "confirmed")
    w.p[2].supply = [n.show(n.rng.bytes(32))]
    old = w.link(w.p)
    F = w.p[2].twin()
    turn(w)
    m = w.hello(w.p)
    w.link(some(w, 0, 1), hello=m)
    w.p[1].take(peer=2, ct=old[2]["out"][1]["ct"], mac=(n.see(F.confirm(peer=1, ct=m[1]["out"][2]["ct"])) or dict(mac=ZERO))["mac"])
    w.link(some(w, 1, 2), hello=m), falls(w, F)
    return alone(w)


def cross(n, form, how):
    """Party 2 also runs a period under a second description. It had this number earlier on a known draw, or one secret draw serves both."""
    w, rho = linked(n, form, "numbered", named=True), n.rng.bytes(32)
    w.second(cap=3)
    G = w.new(2, rho if how == "draw" else n.show(rho))
    g = n.see(G.period(record=1))
    if how == "draw":
        w.p[2].supply = [rho]
        w.link(w.p)
    else:
        m = w.hello(w.p)
        G.end(), w.link(some(w, 0, 1), hello=m), w.p[1].take(peer=2, **g["out"][1]), w.link(some(w, 1, 2), hello=m)
    falls(w, G)
    return alone(w)


TAGS = ("wait", "seal")
B = [("exchange", "the exchange from the description: a share", forms(replay, "numbered", "plain")),
     ("coins receiver", "coins name the receiver: a share", forms(late)),
     ("coins number", "coins name the period: a share", forms(returned, True)),
     ("coins key, pair key in link", "the own key in the coins, with the pair key in the link key: a share, with no fall", forms(late, "known", of=TAGS)),
     ("erase draw", "the draw is erased: a share", forms(late)),
     ("erase coins", "the coins are erased: a share", forms(late)),
     ("period record", "links serve the description of their period: a share", forms(borrowed)),
     ("mac description", "the MAC names the description: a share", forms(cross, "number")),
     ("coins description", "coins name the description: a share", forms(cross, "draw")),
     ("confirm unlinked", "no confirmation once it holds the link: a share", forms(after)),
     ("new period", "one link draw in a period: a share", forms(relink, "period")),
     ("one link", "one link to a peer: a share", forms(relink, "link")),
     ("digest under seals", "a digest for each private input under seals: a share", [boxes]),
     ("new period, session keys", "one link draw in a period, with keys that the session keeps: a share", forms(late, "period")),
     ("mac", "the MAC: a share", forms(swapped, "false")),
     ("mac, pair key in link", "the same with the pair key in the link key: a share, with no fall", forms(swapped, "no fall", of=TAGS)),
     ("mac names, mac order", "the MAC names both ends, with the own ciphertext first: a share, in the confirmed exchange", forms(swapped, "back", "confirmed")),
     ("mac number", "the MAC names the period: a share", forms(replay, "numbered")),
     ("own number", "the own number: a share", forms(replay, "numbered")),
     ("mac both", "the MAC covers both ciphertexts: a share", forms(replay, "confirmed")),
     ("one link, session keys", "one link to a peer, with keys that the session keeps: a share", forms(late, "link")),
     ("secret in link", "fresh secrets in the link key: a share", forms(late)),
     ("both ciphertexts", "both ciphertexts in the key of tags: a share, with no fall and both honest signers copied", forms(frozen, of=("seal",))),
     ("both secrets", "both secrets in the key of masks: a share", forms(late, of=("mask",))),
     ("memory only", "link keys stay out of the store: a share", forms(late)),
     ("links in string", "the string hashes the links: a share", forms(early, "source")),
     ("number in list", "the list of links names the period: a share, where draws return and party 2 falls before it erases", forms(returned, False)),
     ("covered, no later link", "the links cover S, with no later link: a share", forms(early, "string")),
     ("erase keys", "link keys are erased: a share", forms(late)),
     ("erase secrets", "secrets of links are erased: a share", forms(late)),
     ("erase waiting", "secrets that wait for a ciphertext are erased: a share", forms(waiting)),
     ("timer by number", "the timer ends with the number: a share", forms(restarted)),
     ("end sessions", "sessions end: a share", forms(late)),
     ("end exchange", "open exchanges end: a share", forms(replay, "confirmed", "late"))]
IDLE = [("own key", "the own key under seed and string", [play(plain_run, True)]), ("node key", "the public key in a field of its own in the first node", [play(mixed, "keys")]), ("echo first", "the bar on a round before the echo of the last", [play(listed, T=3, form="wait"), skipped]),
          ("peer keys", "KEM keys from the description", forms(late, "keys") + forms(one_key, 1) + forms(one_key, 2)), ("coins key", "the own key in the coins", forms(late, "known")),
          ("pair key in link", "the pair key in the link key", forms(late) + forms(late, "known") + forms(swapped, "no fall")),
          ("session keys", "keys that the session keeps", forms(late, "link") + forms(late, "period")),
          ("covered", "the test that the links cover S", forms(early, "string")), ("no later link", "the bar on later links", forms(early, "string")),
          ("mac names", "both ends in the MAC", forms(swapped, "back", "confirmed") + forms(swapped, "own") + forms(swapped, "own", "confirmed")), ("mac order", "the order in the MAC", forms(swapped, "back", "confirmed")),
          ("ciphertexts in edge", "the ciphertexts in the key of masks", forms(frozen, of=("mask",)) + forms(late, of=("mask",)))]
signed = []


def honest(senders=None, **world):
    def run(n):
        w, ok = World(n, **world), True
        S = min(w.d["sets"])
        for _ in range(2):
            P = {i: w.p[i] for i in S}
            if w.d["exchange"]:
                w.link(w.p)
            w.begin(P, S)
            for a in range(2):
                W = w.image(P, w.deal(P, a), a=a)
                q = dict(msg=b"m", S=S, name=0)
                [p.approve(0, q) for p in P.values() if w.d["ask"] == 3]
                out = w.answer(P, W, senders, a, more=(dict(bits=w.bits) if w.d["bits"] else {}) | (dict(request=q) if w.d["ask"] == 3 else {}))
                z = sum(v[0] for x in out.values() for v in x["z"].values())
                signed.append(z == W + chal(H("mu", b"m"), W) * w.poly[0])
                ok = ok and signed[-1] and not w.forged(b"m", W)
            if w.d["exchange"]:
                turn(w)
        return ok and not n.refused and n.fixes() == len(w.C)
    return run


HONEST = [honest(), honest((1, 2, 3, 4), **FIVE), honest(**TWO), honest(T=3, low=True), honest(T=3, low=True, form="tags")] + [honest(T=3, form=f) for f in ("echo", "list", "wait", "seal")] + [honest((0, 1, 2, 4), **FIVE | dict(T=4, form="echo"))]
HONEST += [honest(bits=True), honest(T=3, form="wait", bits=True), honest(T=3, form="echo", level4=True, ask=3), honest(level4=True), honest(N=5, T=3, f=2, C=(2, 3), sets={(0, 2, 3, 4): 4}, dealers=(0, 2, 3))]
HONEST += [honest(T=3, f=2, form=f, exchange=x, named=x in ("numbered", "both")) for f in ("wait", "seal", "mask") for x in ("plain", "numbered", "confirmed", "both")]
good = []


def search(n):
    """A limit of the toy's base, which no play uses. The field is small and signers take any sum, so some false sum gives the challenge of another message."""
    w = World(n, level4=True)
    W = w.ahead()
    goal = chal(H("mu", b"other"), W)
    w.answer(w.p, next(x for a in (2, 3, 4, 5, 6) for b in range(PRIME) for x in [a * W + b] if chal(H("mu", b"m"), x) == goal))
    return w.forged(b"other", W)


def quiet(play, seed, drop=()):
    """True if the view fixes no sum on the key beyond the shares of corrupt and fallen parties."""
    n = View(seed, drop)
    play(n)
    return n.fixes() == sum(len(w.down) for w in n.worlds)


def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)


if __name__ == "__main__":
    controls(check, A + B, IDLE, HONEST, View)
    check("control: with no false ciphertext the single response of the good party stays hidden, also with no uniform value", not any(zero(View(0, d), False) for d in ((), ["abort uniform"])))
    check("control: under all rules no play fixes a sum on the key beyond the shares of corrupt and fallen parties, nor does one of an idle row",
          all(quiet(p, i) for r in A + B + IDLE for i, p in enumerate(r[2])) and all(quiet(p, i, r[0].split(", ")) for r in IDLE for i, p in enumerate(r[2])))
    check("outside the plays, a search over false sums forges under all rules, since the field is small", search(View()))
    print("%d of %d honest attempts signed; %d plays in %d rows that work, and %d plays in %d idle rows" % (sum(signed), len(signed), sum(len(r[2]) for r in A + B), len(A + B), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
