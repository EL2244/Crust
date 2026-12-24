"""Seeded Graupel: moves with a named rule dropped, a fault or a changed parameter. Each move also runs on the form as specified.

Run: python3 attacks-graupel-seeded.py   (about four minutes on four cores)
Parties: those of _graupel_seeded.py, at (N, f, e) = (4, 1, 1) unless a line says otherwise. The key counts as found if
the recovered s1 signs a new message for the stock verifier. The lines on the guard test its size, with draws that are set
by hand at all holders, which no role grants. The last part is on the sketched resharing.
"""
from multiprocessing import Pool

from _graupel_seeded import *


def both(text, move, drop):
    show("play", f"{text}; dropped: {', '.join(RULES[r] for r in drop)}", lambda: move(drop))
    show("control", "dropped: nothing", lambda: move([]))


def lead(g, t, a, step, record, value, voters, records):
    """Leads party 1 to value. The polynomial goes through (0, value), the point of party 1 and the true points of as many
    honest parties as the degree leaves free. voters tag their points on it, and these honest parties gave true tags."""
    m, x, label = g.point(1, t, a, step, record)
    points, tags = {0: value % m, 1: x}, {}
    for k in range(2, g.e + 1):
        try:
            _, points[k], tag, _ = g.send(k, t, a, step, records[k])
            tags[k] = tag[1]
        except Refuse:
            points[k] = 0 * x
    S = tuple(sorted(points))
    tags.update({k: g.tag(k, 1, label, value_at(points, S, k, m)) for k in voters})
    returned = {k: value_at(points, S, k, m) for k in sorted(g.corrupt | set(range(2, g.e + 1)))[:g.e]}
    return g.take(1, t, a, step, record, returned, tags)


def false_values(n, f, coordinator):
    """Party 1 takes a false w, v and verdict, twice, and answers two challenges on one nonce."""
    def move(drop):
        g = Group(n, f, f, "false values", drop, void=0)
        (t, records, _), answers, voters = g.start([b"m"], calm(0)), [], g.corrupt | ({0} if coordinator else set())
        for turn in (1, 2):
            mine = {i: dict(r) for i, r in records.items()}
            for step, value in (("w", rng_of(turn).integers(0, PW, 1536)), ("v", np.array([turn], dtype=object)), ("b", np.array([0], dtype=object))):
                lead(g, t, 0, step, mine[1], value, voters, mine)
            answers += [g.point(1, t, 0, "z", mine[1])[1].reshape(5, N), g.pick(t.mus[0], mine[1][0, "w"][0])[3]]
        return forges(g.pk, g.s1_from_points({1: s1_from_two(*answers), **{j: g.point_of_s1(j) for j in g.corrupt}}))
    return move


both("false values under the cheaters' tags: the key from two answers", false_values(4, 1, False), ["count"])
both("the same at (7, 2, 2)", false_values(7, 2, False), ["count"])
both("false values under the tags of the cheater and the coordinator: the key from two answers", false_values(4, 1, True), ["parties"])


def one_false_value(drop):
    """At (7, 2, 2): two cheaters, the coordinator and one true tag of an honest party make T - 1 = 4 tags."""
    g = Group(7, 2, 2, "one value", drop, void=0)
    (t, records, _), chosen = g.start([b"m"], calm(0)), rng_of("chosen").integers(0, PW, 1536)
    return (lead(g, t, 0, "w", records[1], chosen, g.corrupt | {0}, records) == chosen).all()


both("at (7, 2, 2) party 1 takes a value of the coordinator's choice for w", one_false_value, ["parties"])


def reflected(job):
    """The coordinator returns each party's own point and tags at S3 to S5, and also runs the attempt truly."""
    g, j = GROUPS[job[0]], job[1]
    g.memo.clear()
    (t, records, coin), found, took = g.start([b"message %d" % j], calm(j)), {}, 0
    for i in g.parties:
        mine = dict(records[i])
        try:
            for step in "wvb":
                _, x, tags, _ = g.send(i, t, 0, step, mine)
                g.take(i, t, 0, step, mine, {i % g.n + 1: x}, tags)
                took += step == "w"
            z, c = g.point(i, t, 0, "z", mine)[1].reshape(5, N), g.pick(t.mus[0], mine[0, "w"][0])[3]
            true = g.test(t, 0, records, calm(j), coin)
            if true and true["accepted"]:
                found[i] = s1_from_two(z, c, g.point(i, t, 0, "z", records[i])[1].reshape(5, N), true["picked"][3])
        except Refuse:
            pass
    return found, took


ENDS, counts = ["sender", "receiver"], []
GROUPS = {(f"mirror {n}", *ENDS): Group(4, 1, 1, f"mirror {n}", ENDS, void=0) for n in range(15)}
GROUPS.update({("mirror 0", *drop): Group(4, 1, 1, "mirror 0", drop, void=0) for drop in ([], ENDS[:1], ENDS[1:])})
for key, g in GROUPS.items():
    points, took = {}, 0
    with Pool(4) as pool:
        for j, (found, count) in enumerate(pool.imap(reflected, ((key, j) for j in range(8000 if len(key) == 3 else 200)), 4), 1):
            points, took = {**points, **found}, took + count
            if len(points) > 1:
                counts.append(j if forges(g.pk, g.s1_from_points(points)) else 0)
                break
    if len(key) < 3:
        report("control", f"own tags returned; dropped: {RULES[key[1]] if key[1:] else 'nothing'}: {took} false values taken in 200 messages", took)
report("play", f"own tags returned, nobody corrupt; dropped: both ends in a tag: on 15 keys, the key after {min(counts)} to {max(counts)} "
       f"messages, {sorted(counts)[7]} in the median", len(counts) == 15 and all(counts))


def denied(drop):
    g = Group(4, 1, 1, "denied", drop)
    (one, t, _), (two, _, _) = g.sign(b"m", calm(0)), g.sign(b"m", calm(1), deny=1)
    return g.verifies(t, 0, one) and g.verifies(t, 0, two) and one != two


both("a valid response is called invalid: two valid signatures on one message", denied, ["failed"])


def kernel(forms, m):
    rank, _, x = solve(forms[:, :len(forms)], -forms[:, len(forms)], m)
    return np.concatenate([x, [1], np.zeros(forms.shape[1] - len(forms) - 1, dtype=np.int64)])


def false_claim(drop):
    """One message. On the first attempt that passes, the cookies from before S3 go back with a false claim."""
    g = Group(4, 1, 1, "claim", drop, checked=True, void=0)
    t, records, coin = g.start([b"m"], calm(0))

    def answer(a, claim, mine):
        g.show(t, a, "w", mine, calm(a), (None,), claim=claim)
        g.open(t, a, "v", mine, calm(a))
        if g.unguard(g.open(t, a, "b", mine, calm(a)), P) == 0:
            return g.open(t, a, "z", mine, calm(a), show=False).reshape(5, N), g.pick(t.mus[0], claim)[3]

    for a in range(20):
        before, w = {i: dict(r) for i, r in records.items()}, g.collect(t, a, "w", records, calm(a))[0]
        if true := answer(a, w, records):
            false = answer(a, (w + kernel(g.forms(g.point(4, t, a, "w", before[4])[2], w, PW), PW)) % PW, before)
            return false and forges(g.pk, s1_from_two(*true, *false))


both("a claim for w in the kernel of the forms: the key at the first message", false_claim, ["claim"])


def one_approval(drop):
    """Party 1 approves. The coin follows from its point and the cheater's, and goes to all with the tags that come back."""
    g = Group(4, 1, 1, "approval", drop, void=0)
    t, records, net = Request(g, [b"m"]), {i: {} for i in g.parties}, calm(0)
    g.approved |= {(1, t.bid), (4, t.bid)}
    sent = {i: g.send(i, t, -1, "coin", records[i]) for i in (1, 4)}
    points = {i: sent[i][1] for i in sent}
    coin = value_at(points, (1, 4), 0, q)
    g.deliver(t, -1, "coin", records, net, (None, lambda j: value_at(points, (1, 4), j, q), [1, 4], [1, 4], {i: sent[i][2] for i in sent}))
    records[4][-1, "coin"] = coin, mac(g.ck[4], t.bid, -1, "coin", coin)
    for a in range(50):
        got = g.test(t, a, records, net, coin)
        if got and got["accepted"] and (sig := g.finish(got["picked"], g.open(t, a, "z", records, net))):
            return g.verifies(t, 0, sig)


both("one honest approval, where T - f = 2 are asked: a signature", one_approval, ["approval"])


def new_engine(drop):
    g = Group(4, 1, 1, "engine", drop)
    old = g.sign(b"m", calm(0))[0]
    g.fix(g.ok_of[()], g.s1_of[()], "two")
    new, t, _ = g.sign(b"m", calm(1))
    return g.verifies(t, 0, new) and g.verifies(t, 0, old) and old != new


both("a new evaluator identifier: the old signature verifies beside the new one", new_engine, ["context"])

for forward_all in (True, False):
    g = Group(7, 2, 2, "tags", forward_all=forward_all)
    signed = sum(bool(tried(lambda: g.sign(b"m%d" % j, calm(j, g.corrupt, always=1)))[0]) for j in range(12))
    report("control" if forward_all else "play", f"(7, 2, 2), true points with false tags, and the coordinator forwards "
           f"{'all tags' if forward_all else 'T - 1 tags'}: {signed} of 12 signed; a stall", signed < 12)
    assert signed in (0, 12)

def at_the_edge(**options):
    """The counts of attempts with a false v or verdict, and of rejected attempts that pass."""
    g = Group(7, 2, 2, "edge", void=0, **options)
    t, records, coin = g.start([b"m%d" % a for a in range(40)], calm(0), batch=True)
    passed = sum(got["accepted"] and got["refused"] for a in range(40) if (got := g.test(t, a, records, calm(a), coin, index=a)))
    return g.count["wrong"], passed


print("(7, 2, 2), 40 attempts, with 20 of 21 draws for v and the verdict at the edge of the support")
true, narrow, wide = at_the_edge(edge=-1), at_the_edge(edge=-1, guard=149), at_the_edge(edge=-1.3)
report("play", f"a guard of 149, for 8 deviations: v or the verdict is false ({narrow[0]} times)", narrow[0])
report("control", f"the specified guard of 1,307: v or the verdict is false ({true[0]} times)", true[0])
report("play", f"a sampler with 1.3 times the support: rejected attempts pass ({wide[1]} times)", wide[1])
report("control", f"the specified support: rejected attempts pass ({true[1]} times)", true[1])


def skipped(fault):
    """Party 1 is asked again for its point of z, and a fault skips its product c s1. The true point follows from the others."""
    g = Group(4, 1, 1, "fault")
    _, t, got = g.sign(b"m", calm(0))
    points = {i: g.point(i, t, got["a"], "z", got["records"][i])[1] for i in (2, 3)}

    class Skips(Program):
        def product(self, c, s):
            return 0 * s if fault else times(c, s)

    g.build[1] = Skips()
    again, c = g.point(1, t, got["a"], "z", got["records"][1])[1], got["picked"][3]
    mine = s1_from_two(value_at(points, (2, 3), 1, q).reshape(5, N), c, again.reshape(5, N), 0 * c)
    return forges(g.pk, g.s1_from_points({1: mine % q, 4: g.point_of_s1(4)}))


show("play", "one wrong point of z beside the true one gives the party's point of s1, and with one cheater the key", lambda: skipped(True))
show("control", "no fault", lambda: skipped(False))


def all_seeds(group):
    """The listed parties add the pieces of s1 whose seeds they hold to the public correction."""
    g = Group(9, 2, 4, "seeds")
    return forges(g.pk, centred(sum(g.s1_of[B] for B in g.sets + [()] if set(group) - set(B)), q))


outside = next(S for S in itertools.combinations(range(1, 10), 3) if not any(set(S) <= set(B) for B in cover(9, 4, 2)))
show("play", f"(9, 2, 4), limit: f + 1 = 3 parties {outside}, inside no set of the cover, hold every seed and the key", lambda: all_seeds(outside))
show("control", "the four parties of one set of the cover", lambda: all_seeds(cover(9, 4, 2)[0]))


def reshare(drop, goal):
    """Old parties (4, 1, 1) send points of the new parties' shares of s1. The new committee (7, 2, 2) opens s1 less its pieces."""
    old = Group(4, 1, 1, "old")
    new, keys = Group(7, 2, 2, "new", old=old), {i: digest("signing key", i) for i in old.parties}

    def parcel(i, j, task):
        named = None if "task" in drop else task
        above = lambda B: [rng_of(old.named(B), named, d).integers(0, q, (5, N)) if B else 0 for d in (1, 2)]
        x = old.share(i, q, lambda B: combine([1, j, j * j], [old.s1_of[B], *above(B)], q)).ravel()
        return x, mac(keys[i], task, i, j, x)

    def receive(j, task, parcels):
        good = {i: x for i, (x, sig) in parcels.items() if "signed" in drop or sig == mac(keys[i], task, i, j, x)}
        if len(good) < 3 or not (found := fitting(good, 1, 3, q)):
            raise Refuse("fewer than T signed points")
        return value_at(good, found[0], 0, q)

    if goal == "zero":  # parties 1 to 3 get zeros, so their points of the correction lack their points of s1
        given = lambda j: {i: (np.zeros(1280, dtype=np.int64), b"") if j < 4 else parcel(i, j, new.run) for i in old.parties}
        sent = {j: (receive(j, new.run, given(j)) - new.share(j, q, lambda B: new.s1_of[B].ravel() if B else 0)) % q for j in new.parties}
        points = {j: (value_at(sent, (4, 5, 6), j, q) - sent[j]) % q for j in (1, 2, 3)}
        return forges(old.pk, centred(value_at(points, (1, 2, 3), 0, q), q).reshape(5, N))
    points = {j: receive(j, task, {i: parcel(i, j, task) for i in old.parties}) for j, task in ((1, new.run), (2, new.run), (3, b"another task"))}
    return forges(old.pk, centred(value_at(points, (1, 2, 3), 0, q), q).reshape(5, N))


both("resharing, nobody corrupt: the coordinator hands zeros to three new parties, and their points of the correction give s1", lambda drop: reshare(drop, "zero"), ["signed"])
both("resharing: two cheaters of one new committee and one of another join their points: s1", lambda drop: reshare(drop, "join"), ["task"])
