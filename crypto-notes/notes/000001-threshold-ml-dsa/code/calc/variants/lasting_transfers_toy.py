"""A toy of links that last and of tags on them. Its parties take messages and make the tests of Tables A and B, and its plays are the moves of Table C (proofs/lasting-transfers.md).

Run: python3 lasting_transfers_toy.py   (one to two minutes)

Trees, extension, check, hashes and tags are real, at small sizes. Base transfers, channels, the coin of the check on tags and its reference are ideal.
Keys of links have 32 bits, and keys of tags six digits of 16, 16 and 7 values. Weights have 16 bits, and a call has 8 spare rows in place of 128.
Each play must fail under all rules and work with the rule of its row dropped. A play makes far fewer hash calls than a search of a key needs.
"""
from _inputs_kit import controls
from _lasting_transfers_plays import *

L = 4


def ends(n, v, name="p", corrupt=True):
    e, f = End(n, name, v.name, corrupt=corrupt), End(n, v.name, name, corrupt=v.corrupt)
    set_up(*sorted((e, f), key=lambda x: x.role))
    return e, f


def tagged(n, v, name="p", corrupt=True, bent=None, start=True, before=None, link=None, label="tags"):
    """A link between a prover and the verifier v, and the start of the pair."""
    e, f = link or ends(n, v, name, corrupt)
    carry(e, f, label, M * DEP)
    p = Prover(n, e, label)
    p.flips = v.flips(f, label)
    if p.flips is None:
        p.started = None
        return p
    if before:
        before(e)
    m = p.start(**p.flips)
    if m is None:
        p.started = None
        return p
    if bent:
        t, l, side = bent
        m["trees"][t]["words"][l][side] = bytes(SZ)
    p.msg = m
    p.started = start and v.take_trees(who=name, **m)
    return p


def rand(n, k): return [int(x) for x in n.rng.integers(1, Q, k)]


def forge(v, p, theta, at, true, guess):
    """Open another value, on a guess of the digits."""
    tags = p.calls[theta]["tags"]
    r = v.opening(who=p.name, theta=theta, at=at, value=(true + 1) % Q, tag=joined([t[at] + g for t, g in zip(tags, guess)]))
    return bool(r) and r["false"]


def honest_call(n, v, p, theta):
    x = rand(n, L + MASKS)
    if v.expect(p.name, theta, L, x) is None:
        return None
    coin = v.take_corr(who=p.name, **p.call(theta, [x] * M))
    return x if coin and v.check(who=p.name, **p.show(**coin)) else None


def unseen(coin):
    """A vector with a one in front that the weights send to zero."""
    w = spread(coin, L + MASKS)
    det = pow(w[0][1] * w[1][2] - w[0][2] * w[1][1], -1, Q)
    return [1, (w[0][2] * w[1][0] - w[0][0] * w[1][2]) * det % Q, (w[0][0] * w[1][1] - w[0][1] * w[1][0]) * det % Q] + [0] * (L + MASKS - 3)


def false_value(how):
    """All trees hold another vector than the reference."""
    def play(n):
        v = Verifier(n, "v")
        p, x = tagged(n, v), rand(n, L + MASKS)
        coin = v.expect("p", 1, L, x).get("coin")
        shift = [1] + [0] * (L + MASKS - 1)
        if how == "second copy":
            coin = v.take_corr(who="p", **p.call(1, [x] * M))["coin"]
        if how in ("early", "second copy", "named", "late part"):
            coin = coin or bytes(32)
            shift = unseen(coin)
        y = [(a + b) % Q for a, b in zip(x, shift)]
        got = v.take_corr(who="p", **p.call(1, [y] * M))
        if got and how == "late part":
            got = v.take_part(who="p", theta=1, part=xor(got["coin"], coin))
        if got and how == "late reference":
            x = [(a - b) % Q for a, b in zip(y, unseen(got["coin"]))]
            got = v.rebind(who="p", theta=1, reference=x) is not None and got
        if got and how == "late masks":
            w = spread(got["coin"], L + MASKS)
            y = y[:L] + [(m - r[0]) % Q for m, r in zip(y[L:], w)]
            got = v.take_corr(who="p", late=True, **p.call(1, [y] * M))
        if not got:
            return False
        use = coin if how == "named" else got["coin"]
        m = p.show(theta=1, coin=use)
        if how == "claimed":
            m["y"] = [dot(r, x) for r in spread(use, L + MASKS)]
        if how == "named":
            m["y"] = [dot(r, x) for r in spread(use, L + MASKS)]
        if how != "unchecked":
            v.check(who="p", **m, coin=use)
        r = v.opening(who="p", theta=1, at=0, value=y[0], tag=joined([t[0] for t in p.calls[1]["tags"]]))
        return bool(r) and r["false"]
    return play


def first_tree_only(n):
    """The check reads tree 0 alone. It holds the reference, and the others hold another value. One digit is left to guess, once in each session."""
    for _ in range(80):
        v = Verifier(n, "v")
        p, x = tagged(n, v), rand(n, L + MASKS)
        v.expect("p", 1, L, x)
        coin = v.take_corr(who="p", **p.call(1, [x] + [[(x[0] + 1) % Q] + x[1:]] * (M - 1)))
        if v.check(who="p", **p.show(**coin)) and forge(v, p, 1, 0, x[0], [3] + [0] * (M - 1)):
            return True
    return False


def digit_test(n, v, p, theta, t, g):
    """The message of a check that passes if digit t is g."""
    x = rand(n, L + MASKS)
    v.expect(p.name, theta, L, x)
    coin = v.take_corr(who=p.name, **p.call(theta, [[(x[0] + (k == t)) % Q] + x[1:] for k in range(M)]))
    if coin:
        p.calls[theta]["x"] = x
        m, w = p.show(**coin), spread(coin["coin"], L + MASKS)
        m["tags"][t] = [(a - g * r[0]) % Q for a, r in zip(m["tags"][t], w)]
        return m


def test_digit(n, v, p, theta, t, g):
    m = digit_test(n, v, p, theta, t, g)
    return bool(m) and bool(v.check(who=p.name, **m))


def tags_at_once(n):
    """All calls are opened first, then all checks run, and the session ends last."""
    v = Verifier(n, "v")
    p = tagged(n, v)
    ms = {(t, g): digit_test(n, v, p, (t, g), t, g) for t, g in product(range(M), range(LV))}
    key = {t: g for (t, g), m in ms.items() if v.check(who="p", **m)}
    v.settle()
    return [key.get(t) for t in range(M)] == v.digits


def digits_by_verdicts(how):
    def play(n):
        lasting = n.rng.bytes(32)      # a lasting secret of the verifier, which the prover does not read
        v, key = Verifier(n, "v", lasting), [None] * M
        p = tagged(n, v)
        for t, g in product(range(M), range(LV)):
            if key[t] is None and test_digit(n, v, p, (t, g), t, g):
                key[t] = g
            elif key[t] is None and how == "sessions":
                v = Verifier(n, "v", lasting)
                p = tagged(n, v)
        x = None not in key and honest_call(n, v, p, "last")
        return bool(x) and forge(v, p, "last", 0, x[0], key)
    return play


def many_provers(n):
    """Each of 24 provers tests one bit by a false sum in a tree, and one more forges."""
    v = Verifier(n, "v")
    last = tagged(n, v, "last")
    key = [sum((not tagged(n, v, "p%d%d" % (t, l), bent=(t, l, 0)).started) << DEP - 1 - l for l in range(DEP)) for t in range(M)]
    x = honest_call(n, v, last, 1)
    return bool(x) and forge(v, last, 1, 0, x[0], key)


def shared_transfers(n):
    """The flips show the sum of each digit with the first. One digit is left to guess, once in each session."""
    for _ in range(60):
        v = Verifier(n, "v")
        p = tagged(n, v)
        nib = lambda t: sum(bit(p.flips["flips"], DEP * t + l) << DEP - 1 - l for l in range(DEP))
        x = honest_call(n, v, p, 1)
        if forge(v, p, 1, 0, x[0], [5 ^ nib(0) ^ nib(t) for t in range(M)]):
            return True
    return False


def read_values(n, v, p, m, trees, t):
    nm = n.names(p.end.lid, p.end.way(True), "tags", t)
    g = [residues(n, nm, m["theta"], i, leaf, L + MASKS) for i, leaf in enumerate(trees) if leaf]
    return [(sum(c) - x) % Q for c, x in zip(zip(*g), m["corr"][t])] == p.calls[m["theta"]]["x"]


def both_seeds(early):
    """The verifier sends flips for strings on the call that serves the trees, before or after their start. The known strings give both seeds of each transfer."""
    def play(n):
        v, got = Verifier(n, "v", corrupt=True), []
        ask = lambda e: got.append(e.take_flips(lid=e.lid, theta="tags", flips=0))
        p = tagged(n, v, corrupt=False, before=ask if early else None)
        if not early:
            ask(p.end)
        if not (got[0] and p.started):
            return False
        nm = n.names(p.end.lid, p.end.way(True), "tags", 0)
        a, b = (puncture(nm, p.msg["trees"][0], [c] * DEP, [got[0]["pads"][place(n, 0, l)][c ^ bit(p.flips["flips"], l)] for l in range(DEP)])[1] for c in (0, 1))
        return read_values(n, v, p, p.enter(1, rand(n, L)), [x or y for x, y in zip(a, b)], 0)
    return play


def flips_on_tags(n):
    """The caller of strings at the verifier flips known bits on the call that serves the trees."""
    v = Verifier(n, "v")
    p = tagged(n, v)
    f = v.pairs["p"]["end"].flips("tags")
    x = f and honest_call(n, v, p, 1)
    return bool(x) and forge(v, p, 1, 0, x[0], [sum((bit(f["flips"] ^ p.flips["flips"], DEP * t + l) ^ 1) << DEP - 1 - l for l in range(DEP)) for t in range(M)])


def outside_digit(n):
    v = Verifier(n, "v", corrupt=True, digits=[1, 1, 15, 1, 1, 15])
    p = tagged(n, v, corrupt=False)
    return read_values(n, v, p, p.enter(1, rand(n, L)), v.pairs["p"]["held"][2][:SETS[2]], 2)


def flips_again(n):
    v = Verifier(n, "v", corrupt=True, digits=[0] * M)
    p = tagged(n, v, corrupt=False)
    first = v.pairs["p"].pop("held")
    v.digits = [15] * M
    m = p.start(flips=p.flips["flips"] ^ (1 << M * DEP) - 1)
    if not m:
        return False
    v.take_trees(who="p", **m)
    return read_values(n, v, p, p.enter(1, rand(n, L)), [a or b for a, b in zip(first[0], v.pairs["p"]["held"][0])], 0)


def twin_trees(n):
    v = Verifier(n, "v", corrupt=True, digits=[0, 15, 0, 0, 0, 0])
    p = tagged(n, v, corrupt=False)
    held = v.pairs["p"]["held"]
    return read_values(n, v, p, p.enter(1, rand(n, L)), [a or b for a, b in zip(held[0], held[1])], 0)


def values_twice(second):
    def play(n):
        v = Verifier(n, "v", corrupt=True)
        p, x, y = tagged(n, v, corrupt=False), rand(n, L), rand(n, L)
        a, b = p.enter(1, x), p.enter(second, y)
        return bool(b) and all((c - d) % Q == (t - s) % Q for c, d, s, t in zip(a["corr"][0], b["corr"][0], x, y))
    return play


def shown_sums(times):
    """The shown values on several coins. The move works if a sum of the values follows."""
    def play(n):
        v = Verifier(n, "v", corrupt=True)
        p, x = tagged(n, v, corrupt=False), rand(n, L)
        p.enter(1, x)
        got = [p.show(theta=1, coin=bytes([i])) for i in range(times)]
        w = [spread(bytes([i]), L + MASKS) for i in range(times)]
        if times == 1:
            return got[0]["y"][0] == dot(w[0][0][:L], x)
        return bool(got[1]) and (got[0]["y"][0] - got[1]["y"][0]) % Q == dot([a - b for a, b in zip(w[0][0][:L], w[1][0][:L])], x)
    return play


def two_verifiers(n):
    """One set of masks toward two verifiers, who name two lists of weights."""
    p, q = (tagged(n, Verifier(n, name, corrupt=True), corrupt=False) for name in "vw")
    q.lists = p.lists
    x = rand(n, L + MASKS)
    p.call(1, [x] * M), q.call(1, [x] * M)
    a, b = p.show(theta=1, coin=b"1"), q.show(theta=1, coin=b"2")
    return bool(b) and (a["y"][0] - b["y"][0]) % Q == dot([i - j for i, j in zip(spread(b"1", L + MASKS)[0], spread(b"2", L + MASKS)[0])], x)


def bent_tag_tree(n):
    """A false sum in a tree, on the side that the verifier uses, which the play is given. The move works if the check passes all the same."""
    v = Verifier(n, "v")
    p = tagged(n, v, bent=(0, 3, 1 - v.digits[0] % 2))
    return bool(p.started) and bool(honest_call(n, v, p, 1))


def keys_won(n):
    """One prover starts again and again on one link, each time on a call with a new label. It tests one bit each time, and names one key after the first failure.
    This runs against each of 23 keys of the verifier. It gives the number of keys that the prover names."""
    places = [(t, l) for t, l in product(range(M), range(DEP)) if 1 << DEP - 1 - l < SETS[t]]
    unit = lambda t, l: [(1 << DEP - 1 - l) * (k == t) for k in range(M)]
    won = 0
    for digits in [[0] * M] + [unit(*x) for x in places]:
        v, guess = Verifier(n, "v", digits=digits), [0] * M
        link = ends(n, v)
        for t, l in places:
            p = tagged(n, v, bent=(t, l, 0), link=link, label=("tags", t, l))
            if not p.started:
                guess = unit(t, l) if p.flips else guess
                break
        won += guess == digits
    return won


def started_again(n): return keys_won(n) > 2 * M + 1


def label_again(n):
    v = Verifier(n, "v")
    p = tagged(n, v)
    x, y = honest_call(n, v, p, 1), honest_call(n, v, p, 1)
    return bool(y) and forge(v, p, 1, 0, y[0], [0] * M)


def early_keys(n):
    """Corrections come before the trees. The verifier holds no leaves then, and so forms no key."""
    v = Verifier(n, "v")
    p = tagged(n, v, start=False)
    x = rand(n, L + MASKS)
    v.expect("p", 1, L, x)
    try:
        return bool(v.take_corr(who="p", **p.call(1, [x] * M)))
    except KeyError:
        return False


def honest_links(n):
    """Two honest ends on a channel, with six calls in both directions whose messages are mixed."""
    a, b = End(n, "a", "b", wired=True), End(n, "b", "a", wired=True)
    ok = set_up(a, b)
    calls = [(a, b, t) if t % 2 else (b, a, t) for t in range(1, 7)]
    for h, o, t in calls:
        h.open(True, t)
    corr = [o.open(False, t) for h, o, t in calls]
    seeds = [h.take_corr(**m) for (h, o, t), m in zip(calls, corr)]
    for i in n.rng.permutation(6):
        h, o, t = calls[i]
        ok = ok and h.take_answer(**o.take_seed(**seeds[i]))
        o.take_pads(**spend(h, o, t)[1])
        k = o.calls[False, t, "call"]
        ok = ok and all(g == x[bit(k["want"], j)] for j, (g, x) in enumerate(zip(k["got"], h.calls[True, t, "call"]["texts"])))
    return ok


def early_calls(n):
    """Two honest ends: calls of the first direction before and across the turning call."""
    a, b = End(n, "a", "b", wired=True), End(n, "b", "a", wired=True)
    va, vb = a.hello(), b.hello()
    a.name_link(**vb)
    a.take_trees(**b.name_link(**va))
    ok = carry(a, b, 1) and b.open(True, 9) is None and a.open(False, 9) is None
    a.open(True, 2)
    s = a.take_corr(**b.open(False, 2))
    b.take_trees(**a.take_answer(**b.take_seed(**a.take_corr(**b.open(False, b.turn, NT * DEP, "set-up")))))
    ok = ok and a.take_answer(**b.take_seed(**s)) and carry(b, a, 3)
    for h, o, t in ((a, b, 1), (a, b, 2), (b, a, 3)):
        o.take_pads(**spend(h, o, t)[1])
        k = o.calls[False, t, "call"]
        ok = ok and all(g == x[bit(k["want"], j)] for j, (g, x) in enumerate(zip(k["got"], h.calls[True, t, "call"]["texts"])))
    return ok


def honest_tags(n):
    v = Verifier(n, "v")
    ok = True
    for name in "pq":
        p, x = tagged(n, v, name, corrupt=False), rand(n, L)
        m = p.enter(1, x)
        v.expect(name, 1, L, p.calls[1]["x"])
        part = p.fresh()
        v.take_corr(who=name, bound=hx(32, "part", part), **m)
        ok = ok and v.check(who=name, **p.show(**v.take_part(who=name, theta=1, part=part)))
        ok = ok and v.opening(who=name, theta=1, at=1, value=x[1], tag=joined([t[1] for t in p.calls[1]["tags"]])) == {"false": False}
    return ok


def unchecked_tag(n):
    v = Verifier(n, "v")
    p = tagged(n, v)
    x = honest_call(n, v, p, 1)
    return forge(v, p, 1, 0, x[0], [0] * M)


three = lambda p: [p] * 3
TABLE = [
    ("own value, fresh bytes", "A, a value and secrets that repeat: the key", three(by_verdicts("new links"))),
    ("value apart", "A, the value is the secret: the key, or the roots", [shown_value("a"), shown_value("b")] * 2),
    ("parties in the label", "A, two ends of one party are joined", three(mirror)),
    ("scope in the label", "A, ends of two scopes are joined", three(two_scopes)),
    ("channel", "A, the network stands in for an honest partner", three(stand_in)),
    ("memory", "A, an end that is loaded: the key, or a sum of choices", [by_verdicts("restart"), choices_twice(1, True)] * 2),
    ("grow after the pass", "A, trees on unchecked rows: the key", three(early_trees)),
    ("trees before the turning call", "A, a seed before the first trees: a false column passes", three(trees_after_seed(True))),
    ("ready", "A, a call before the second trees: a false column passes", three(trees_after_seed(False))),
    ("turning word, label once at the owner", "A, a caller's label meets the turning call: the key", three(turning_word)),
    ("turning word, label once at the holder", "A, the same at the holder: choices", three(turning_pads)),
    ("turning word", "A, a caller's label shuts out the turning call", three(shut_out)),
    ("one flip for a bit", "A, a sum of choices; on the call of the trees, digits and a false opening", [flipped_twice, flips_on_tags] * 2),
    ("label once at the owner", "A, a sum of choices", three(choices_twice(1))),
    ("call in expansions", "A, the same on two labels", three(choices_twice(2))),
    ("label once at the holder", "A, a sum of hidden strings", three(pads_twice)),
    ("tree in hashes, row in outputs", "A, trees alike: both strings", three(trees_alike)),
    ("row in outputs", "A, roots searched one by one: a hidden string", three(two_rows)),
    ("call in outputs", "A, the same: a sum of hidden strings", three(two_calls)),
    ("value once", "A, a second base run: choices", three(value_twice)),
    ("trees once", "A, second trees after a seed: a false column passes", three(trees_again)),
    ("seed after the corrections", "A, errors in the kernel: the key", three(in_kernel("early"))),
    ("a seed for each call", "A, the same by an old seed", three(in_kernel("earlier call"))),
    ("first copy", "A, the same by a second copy", three(in_kernel("second copy"))),
    ("own seed", "A, the same by a named seed", three(in_kernel("named"))),
    ("answer once", "A, many seeds: choices", three(sums_of_choices("many"))),
    ("unit weights", "A, a searched seed: a parity of choices", three(sums_of_choices("search"))),
    ("own count", "A, a named count: choices", three(sums_of_choices("count"))),
    ("no output before the pass", "A, the key", three(unchecked(range(NT), True))),
    ("check of a call", "A, the key", three(unchecked(range(NT), False))),
    ("all columns", "A, half of the key", three(unchecked(range(NT // 2, NT), False))),
    ("first failure ends", "A, checks in turn: the key", three(by_verdicts("in turn"))),
    ("open calls end", "A, calls side by side: the key", three(by_verdicts("side by side"))),
    ("one verdict at a time", "A, verdicts at once: the key", three(by_verdicts("at once"))),
    ("flips once", "A, both strings", three(flips_twice)),
    ("fresh digits", "B, digits over sessions: a false opening", three(digits_by_verdicts("sessions"))),
    ("first failure ends the session", "B, digits in one session: a false opening", three(digits_by_verdicts("one"))),
    ("one verdict at a time on tags", "B, verdicts at once: the digits", three(tags_at_once)),
    ("start once at the verifier", "B, starts again: more keys than the paths allow", [started_again]),
    ("toward all provers", "B, a bit for each prover: a false opening", three(many_provers)),
    ("a transfer serves one level", "B, flips show sums of digits: a false opening", three(shared_transfers)),
    ("start once", "B, a second list of flips: the values", three(flips_again)),
    ("a root for each tree, tree in hashes", "B, twin trees: the values", three(twin_trees)),
    ("all leaves", "B, a digit outside the set: the values", three(outside_digit)),
    ("label once at the prover", "B, a difference of values", three(values_twice(1))),
    ("call in expansions of tags", "B, the same on two labels", three(values_twice(2))),
    ("weights after the corrections", "B, a false value under true tags", three(false_value("early"))),
    ("first copy of corrections", "B, the same by a second copy", three(false_value("second copy"))),
    ("masks before the weights", "B, the same by late masks", three(false_value("late masks"))),
    ("parts are bound", "B, the same by a late part of the coin", three(false_value("late part"))),
    ("reference before the weights", "B, the same by a late reference", three(false_value("late reference"))),
    ("own weights", "B, the same by named weights", three(false_value("named"))),
    ("values against the reference", "B, the same by false values", three(false_value("shown"))),
    ("tags of the check", "B, the same with no test", three(false_value("claimed"))),
    ("check before use", "B, the same with no check", three(false_value("unchecked"))),
    ("all trees", "B, one digit left to guess", three(first_tree_only)),
    ("masks", "B, a sum of values", three(shown_sums(1))),
    ("one list for a set of masks", "B, one verifier: a sum of values", three(shown_sums(2))),
    ("one purpose", "B, flips for strings on the call of the trees: the values", [both_seeds(False), both_seeds(True)] * 2),
    ("one list for a set of masks", "B, two verifiers: a sum of values", three(two_verifiers)),
    ("tag of an opening", "B, a false opening", three(unchecked_tag)),
]
IDLE = [
    ("turning word", "the word of the turning call alone, on keys and choices", [turning_word, turning_pads] * 2),
    ("own value", "the own value alone", [by_verdicts("new links")]),
    ("fresh bytes", "fresh bytes alone", [by_verdicts("new links")]),
    ("tree in hashes", "the tree in hashes alone", [trees_alike, twin_trees]),
    ("a root for each tree", "a root for each tree alone", [twin_trees]),
    ("label in hashes", "the label in hashes", [crossed, trees_alike, mirror]),
    ("direction in hashes", "the direction in hashes", [trees_alike, choices_twice(2), turning_word]),
    ("named link", "the name in messages", [crossed, mirror]),
    ("check of trees", "the check of trees", three(false_sum)),
    ("check of the trees for tags", "the check of trees for tags", three(bent_tag_tree)),
    ("label once at the verifier", "a label once at the verifier", [label_again]),
    ("length", "the length of corrections", [long_corrections]),
    ("order", "the order of steps", [answer_first, early_keys]),
]

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print("ok  " if ok else "FAIL", text)
        bad.extend([] if ok else [text])

    controls(check, [(rules, "%s (dropped: %s)" % (text, rules), plays) for rules, text, plays in TABLE], IDLE, [honest_links] * 10 + [early_calls] * 5 + [honest_tags] * 10, World)
    joined = [(rules.split(", "), plays) for rules, _, plays in TABLE if ", " in rules]
    check("in the %d rows with two rules, each rule that is kept stops all plays of its row" % len(joined), not any(f(World(i, set(rules) - {r})) for rules, plays in joined for r in rules for i, f in enumerate(plays)))
    print("keys that a prover names after starts again: %d with the rule dropped, %d under it; Lemma 4 allows %d" % (keys_won(World(0, ["start once at the verifier"])), keys_won(World(0)), 2 * M + 1))
    raise SystemExit(bool(bad))
