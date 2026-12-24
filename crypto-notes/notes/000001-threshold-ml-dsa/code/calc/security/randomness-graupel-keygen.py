"""Graupel's key generation under copies. The copy is the event, and all rules stand but in the lines that name one.

Run: python3 randomness-graupel-keygen.py   (about six minutes on four cores)
Parties: those of _graupel_keygen.py. In each play the first run ends with all shares stored and marked, and the
adversary then resumes copies that it took between two rounds, each with the store of that time. A party that is not
named as copied or corrupt runs once.
  1. Round 24. A copy of an uploader takes a false first coin and sends [A' | I] a on the mask a of the first run.
  2. Round 26. A copy takes a false second coin, so its two projections give (Pi - Pi') e. Modulo q_29 the errors e of
     the lock rows are affine in its mask on the opening key alone.
  3. Round 24 again. Errors that come from the source are new in each copy, on the same rows, and their mean vanishes.
     As specified they are new only if the reply to round 23 changes, which form B stops beside a good party.
  4. A copy of a party whose point travels takes a shifted point after the third coin has opened.
Form B (proofs/resets-graupel.md, section 6) adds an echo before rounds 24 and 26. It is the control of 1 and 2
beside a good party, and the setting of 3.
"""
from multiprocessing import Pool

from _graupel_keygen import *


def first(T, N, label, components, keep, echoes=False, drop=()):
    engine = Engine(T, N, label, components)
    parties, copies = {i: engine.party(i, echoes=echoes, drop=drop) for i in range(1, N + 1)}, {keep: {}}
    log = run(parties, keep=copies)
    assert all(p.mark for p in parties.values())
    return engine, parties, copies[keep], log


def resumed(copies, number, change, log, corrupt=()):
    """The messages of round number from copies that take a changed reply. Corrupt parties give their tags on it, and
    tags that neither makes are the recorded ones."""
    name, twins = "upload" if number == 24 else "project", {i: p.clone() for i, p in copies.items()}
    for i, p in twins.items():
        (p.take23 if number == 24 else p.take25)(dict(sum=change(log[number - 1][1][i]["sum"].copy())))
    tags = {i: {**log[name][1][i]["tags"], **{j: o.echo(name)["tags"][i] for j, o in twins.items() if j != i}} for i in twins}
    return twins, {i: getattr(p, f"round{number}")(tags[i]) for i, p in twins.items() if i not in corrupt}


def moved(place):
    def change(values):
        values[place] = (values[place] + 1) % PM
        return values
    return change


def two_matrices(T, N, corrupt, copied, echoes=False, false_coin=True):
    engine, parties, copies, log = first(T, N, f"coin {T} {N}", 6, 23, echoes)
    L, seen = engine.layout, parties[N]
    try:
        twins, sent = resumed({i: copies[i] for i in corrupt + copied}, 24, moved(L.size) if false_coin else lambda x: x, log, corrupt)
    except Refuse as refused:
        return False, f"the copy stops at {refused}"
    copied = [i for i in copied if i <= T]
    d = ntt_q(sum(log[24][0][i]["t"] - sent[i]["t"] for i in copied) % q)
    gap = (mldsa.expand_a(seen.rho) - mldsa.expand_a(twins[copied[0]].rho)) % q
    solved = [solve(gap[:, :, k], d[:, k], q) for k in range(256)]
    mask = intt_q(np.array([x[2] for x in solved]).T)
    known = seen.o[L["s"]][:1280] + sum(parties[i].own[L["s"]][:1280] for i in corrupt)
    return forges(seen.stored["pk"], centred(mask + known.reshape(5, 256), q)), f"rank {sum(x[0] for x in solved)} of 1280"


print("1. a false first coin, 6 components: s1 signs a new message for the stock verifier")
for kind, text, play in (
        ("play", "2 of 3, uploader 1 corrupt, uploader 2 copied, party 3 good", (2, 3, [1], [2])),
        ("play", "3 of 5, nobody corrupt, all three uploaders copied, parties 4 and 5 good", (3, 5, [], [1, 2, 3])),
        ("control", "3 of 5, uploader 1 corrupt, uploader 2 copied, uploader 3 good", (3, 5, [1], [2])),
        ("control", "2 of 3 as above, and the copy takes the true reply", (2, 3, [1], [2], False, False)),
        ("control", "2 of 3 as above, in form B", (2, 3, [1], [2], True)),
        ("play", "2 of 3 in form B, uploader 1 corrupt, parties 2 and 3 copied", (2, 3, [1], [2, 3], True))):
    got, how = two_matrices(*play)
    report(kind, f"{text} ({how})", got)


def opening_key(engine, parties, mask, prime):
    """The opening key from the honest mask modulo a prime, beside corrupt uploader 1. Gives a forgery or not."""
    L, seen = engine.layout, parties[3]
    ok = centred(mask + seen.o[L["ok"]] + parties[1].own[L["ok"]], prime).reshape(-1, 256)
    return np.abs(ok).max() <= 1 and forges(seen.stored["pk"], s1_from_ok(engine.loaded(seen.stored)[0], ok))


def two_projections(components, rows, echoes=False):
    engine, parties, copies, log = first(2, 3, "projections", components, 25, echoes)
    pub, n, p = engine.public, engine.ring.n, QS[29]
    try:
        twins, sent = resumed({i: copies[i] for i in (1, 2)}, 26, moved(0), log, [1])
    except Refuse as refused:
        return False, f"the copy stops at {refused}"
    gap = pub.projection(parties[3].omega[2])[:, :4 * n].astype(np.int64) - pub.projection(twins[2].omega[2])[:, :4 * n]
    halves, M, y = pub.halves(parties[3].seed), [], []
    for b in range(1, 6):
        c0 = np.concatenate([log[24][0][2]["rows"][r][6].ravel() for r in GROUPS[b]])
        M += [pub.transposed([halves[r][6] for r in GROUPS[b]], row.reshape(4, n) % p, 29) for row in gap]
        y += list((log[26][0][2]["pr"][b] - sent[2]["pr"][b] - gap @ c0) % p)
    rank, _, mask = solve(np.array(M[:rows]), np.array(y[:rows]), p)
    return opening_key(engine, parties, mask, p), f"rank {rank} of {n}"


print("2. a false second coin, 2 of 3 as above: the opening key gives a forgery")
for kind, components, rows in (("play", 6, 1536), ("control", 6, 1024), ("play", 10, 2560), ("control", 10, 2048)):
    got, how = two_projections(components, rows)
    report(kind, f"{components} components, one copy, {rows} of its 2560 equations ({how})", got)
got, how = two_projections(6, 1536, True)
report("control", f"6 components, in form B ({how})", got)
print("rule: elimination takes as many equations as the opening key has values, and gets 512 for each copy and group that reads its mask alone modulo q_29;"
      f" at 15360 values and eleven groups (five of the lock, six of to-opening) {-(-15360 // (512 * 11))} copies (scaled)")

BARE = [(r, 0) for r in (1, 2, 3)] + [(r, 6) for r in range(4, 24)]  # rows and primes with no payload


def redrawn(steps, moves=False):
    """The sum over these copies of each bare row less its first value. With moves, each takes another value in d."""
    total, place = 0, engine.layout["m2"].start
    for k in steps:
        def change(values):
            values[place] = (values[place] + k * moves) % PM
            return values
        copies[2].source = Source(f"source of copy {k}, {engine.label}")
        rows = resumed({1: copies[1], 2: copies[2]}, 24, change, log, [1])[1][2]["rows"]
        total = total + np.array([centred(rows[r][i] - log[24][0][2]["rows"][r][i], QS[LOCK[i]]) for r, i in BARE])
    return total


def by_division(mean):
    """Divides each averaged row by its uniform half, and takes the first row that gives a ternary key."""
    R = engine.ring
    for (r, i), back, e in zip(BARE, inverses, np.rint(mean).astype(np.int64)):
        mask = R.co1(-R.ev1(log[24][0][2]["rows"][r][i] + e, LOCK[i]) * back % QS[LOCK[i]], LOCK[i]).ravel()
        if opening_key(engine, parties, mask, QS[LOCK[i]]):
            return True
    return False


def surest(mean):
    """The places in the lock rows whose means lie nearest to integers, 32 more than the opening key has values."""
    return np.argsort(np.abs(mean[3:] - np.rint(mean[3:])).ravel())[:engine.ring.n + 32]


def by_elimination(mean):
    """Solves modulo q_29 on the surest values."""
    n, unit = engine.ring.n, np.eye(engine.ring.n, dtype=np.int64)
    M = np.array([engine.public.transposed([halves[4 + k // n][6]], [unit[k % n]], 29) for k in surest(mean)])
    y = -np.array([log[24][0][2]["rows"][4 + k // n][6].ravel()[k % n] + round(mean[3:].ravel()[k]) for k in surest(mean)])
    return opening_key(engine, parties, solve(M, y, QS[29])[2], QS[29])


def all_right(mean):
    """A judge's count: whether the mean removes the true error at each of the surest places."""
    return (np.rint(mean[3:]).ravel()[surest(mean)] == -np.ravel(parties[2].e[4:24])[surest(mean)]).all()


def means(components, echoes, drop, moves, most, label="errors"):
    global engine, parties, copies, log, halves, inverses
    engine, parties, copies, log = first(2, 3, label, components, 23, echoes, drop)
    halves = engine.public.halves(parties[3].seed)
    inverses = [np.array([pow(int(x), -1, QS[LOCK[i]]) for x in halves[r][i].ravel()]).reshape(-1, 256) for r, i in BARE]
    with Pool(4) as pool:
        sums = np.cumsum(pool.starmap(redrawn, [(range(k, k + 100), moves) for k in range(1, most, 100)]), axis=0)
    return {100 * n: x / (100 * n + 1) for n, x in enumerate(sums, 1)}


print("3. copies of uploader 2 send round 24 again, 2 of 3 as above, counted in hundreds: the opening key gives a forgery")
least = lambda way, mean: next((n for n, x in mean.items() if way(x)), None)
for components in (6, 60):
    ways, counts = [by_division, all_right] + [by_elimination] * (components == 6), []
    for n in range(3):
        mean = means(components, True, ["errors key"], False, 1700, f"errors {n}")
        counts.append([least(way, mean) for way in ways])
    for way, count in zip(ways, zip(*counts)):
        if way is all_right:
            print(f"   a judge's count, with no elimination run: the {engine.ring.n + 32} surest values at {components} components are first all right after {count} copies")
        else:
            report("play", f"form B, true reply, dropped: {KG_RULES['errors key']}; {components} components, "
                   f"{way.__name__.replace('_', ' ')}, first after {count} copies in three runs", all(count))
mean = means(6, True, [], False, 1800)
report("control", "form B, true reply, all rules; 6 components, either way after 1800 copies", by_division(mean[1800]) or by_elimination(mean[1800]))
mean = means(6, False, [], True, 800)
report("play", f"form A, all rules, one value of d changed in each reply; 6 components, by elimination, first after {least(by_elimination, mean)} copies",
       by_elimination(mean[800]))
engine, parties, copies, log = first(2, 3, "errors", 6, 23, True)
try:
    stop = redrawn([1], True) is None
except Refuse as refused:
    stop = refused
report("control", f"form B, all rules, one value of d changed (the copy stops at {stop}); a copy sends round 24", not stop)

print("4. a shifted point, 2 of 3, 6 components, nobody corrupt, parties 1 and 2 good")
engine, parties, copies, log = first(2, 3, "points", 6, 24)
n, shift = engine.ring.n, np.arange(1, engine.ring.n + 1)
point = log[24][1][3]["points"][1].copy()
point[:, :n] += shift
early = {i: engine.party(i) for i in (1, 2, 3)}
stop = outcome(early, on_replies=lambda number, back: number == 24 and back[3]["points"].update({1: point % MODS[:, 0]}))
report("control", f"with no copy the shift comes before the third coin, and the run stops at {stop}; a false share is marked", stop is None)
for k, c in enumerate(range(ON_SHARES, len(CLAIMS))):
    point[CLAIMS[c][1], n + k] -= int((parties[3].claims[c][3] * shift % PRIME[c]).sum())
twin = copies[3]
twin.round25(dict(log[24][1][3], points={1: point % MODS[:, 0]}))
twin.take25(log[25][1][3])
twin.round26()
for number in range(27, 33):
    getattr(twin, f"round{number}")(log[number - 1][1][3])
twin.finish(log[32][1][3])
true, false = parties[3].stored, twin.stored
signs = []
for holder in (parties[3], twin):
    S, co, _ = signers(engine, {1: parties[1], 3: holder}, [1, 3])
    prepare(co, S, 2)
    v, sent = session(co, S, range(14), b"a message")
    signs.append(sum(co.finish(j, sent) is not None for j in v))
print(f"the copy's record has the true group key and pair keys: {false['group'] == true['group'] and false['pair'] == true['pair']}; "
      f"the true coin key: {false['ck'] == true['ck']}; signatures in 14 attempts with party 1: {signs[0]} on the true share, {signs[1]} on the copy's")
report("play", "a copy of party 3 takes it after the third coin, with the masks of its list moved; a false share is marked, under another coin key",
       twin.mark and false["share"] != true["share"] and false["ck"] != true["ck"] and signs[0] > 0 and signs[1] == 0)
