"""Vetoes, copied runs and a lasting seed in key generation on small groups (proofs/glaze-group-keys.md, section 7), at 17 of 25 on ML-DSA-87.

Run: python3 attacks-glaze-group-keys-runs.py   (needs numpy, numba and cryptography; half a minute)
The rounds are those of _glaze_group_rounds.py, whose head says what is real. A copy is the state of an honest run at an earlier round. The adversary relays all messages and holds
the runs of its cheaters. A set signs if the value at zero of its shares signs for a stock verifier, which stands for a session, and a forgery is such a signature by the adversary.
A set is barred if this value has a Euclidean norm over 10^6. A true first part has under 10^3, and a false one here about 10^8.
"""
from _glaze_group_rounds import *

ok, rng = True, np.random.default_rng(7)


def check(what, holds):
    global ok
    ok = ok and bool(holds)
    print("ok  " if holds else "FAIL", what, flush=True)


def ends(step):
    try:
        step()
        return "passes"
    except Refused as why:
        return "refused at " + str(why)


def same(a, b): return flat(a[0]) == flat(b[0])
def shares(parties, who): return {i: parties[i].share for i in who}
def norm(x): return float(np.linalg.norm(x.astype(float)))
def no_image(a, x): return np.r_[x, -M.mat_vec(a, x, M.ZETAS), np.zeros(256, np.int64)] % Q


def moved(cheater, log, j, v):
    """The reply to round 3 for party j, where the cheater adds v to its point under a new value agree."""
    every, parts = reply(log[2], j)
    e = (cheater.e[j] + v) % Q
    return every, {**parts, cheater.i: (e, cheater.c.agree(cheater.salt, cheater.i, j, cheater.root[j], e))}


def in_kernel(p, a, big):
    """A vector with no image on which the matrix p vanishes."""
    m, x = (p[:, :L] - times(p[:, L:] % Q, big)) % Q, rng.integers(0, Q, L)
    rows = np.c_[m[:, :256], -times(m[:, 256:], x[256:, None]) % Q]
    assert (echelon(rows) == np.arange(256)).all()
    x[:256] = rows[:, 256]
    return no_image(a, x)


print("1. The five rounds on triples: one cheater, party 0")


class Apart(Party):
    def shared(p, value): return value + below(len(value), "another vector")


c = Class(False, 3, "plain")
run = start(c, "honest")
check("control, an honest run is certified, and parties 1 to 17 and 8 to 24 sign", certified(rounds(run, 5, [])) and all(signs(run[1].pk, rebuilt(shares(run, range(a, a + T)))) for a in (1, 8)))
run = start(c, "apart", Apart, (0,))
log = rounds(run, 5, [])
got = rebuilt(shares(run, range(1, 18)))
check("under all rules it deals points of another vector: the key is certified, parties 1 to 17 and 8 to 24 sign nothing, and the first set signs once it takes the vector off",
      certified(log) and not any(signs(run[1].pk, rebuilt(shares(run, range(a, a + T)))) for a in (1, 8)) and signs(run[1].pk, M.centred(got - below(L, "another vector"))))
run = start(c, "point")
log = rounds(run, 3, [])
before = deepcopy(run[20])
log.append([p.go(*(moved(run[0], log, 20, below(L, "off")) if p.i == 20 else reply(log[2], p.i))) for p in run])
rounds(run, 1, log)
check("under all rules it sends party 20 a false point: the key is certified, parties 8 to 24 sign nothing, and parties 1 to 17 sign",
      certified(log) and not signs(run[1].pk, rebuilt(shares(run, range(8, 25)))) and signs(run[1].pk, rebuilt(shares(run, range(1, 18)))))
again = before.go(*reply(log[2], 20))
check("a copy of party 20 from before round 4 takes the true point: equal messages, the certified kid and another share",
      same(again, log[3][20]) and before.go(*reply(log[3], 20))[0] == run[1].kid and (before.share != run[20].share).all())

print("2. The tied form on pairs: one cheater, party 0, which sends points to parties 17 to 24")
c = Class(True, 2, "tied")
run = start(c, "tied")
log = rounds(run, 3, [])
copies, base = {j: deepcopy(run[j]) for j in range(17, 25)}, deepcopy((run, log))
rounds(run, 1, log)
p, a = project(run[0].sid, [m[0][1] for m in log[3]]), run[0].a
big, paused = dense(a), deepcopy((run, log))
rounds(run, 2, log)
true = rebuilt(shares(run, range(8, 25)))
check("control, an honest run is certified, and parties 8 to 24 sign with a first part of norm %.0f" % norm(true), certified(log) and signs(run[1].pk, true))
for who in ((17,), range(17, 25)):
    parties, seen = deepcopy(paused)
    v, equal = {j: in_kernel(p, a, big) for j in who}, True
    for j in who:
        parties[j] = deepcopy(copies[j])
        equal &= same(parties[j].go(*moved(parties[0], seen, j, v[j])), seen[3][j])
    rounds(parties, 2, seen)
    equal &= all(same(x, y) for r in (4, 5) for x, y in zip(seen[r], log[r]))
    sets = [sorted(rng.choice(range(1, 25), T, replace=False).tolist()) for _ in range(300)] + [list(range(1, 17)) + [j] for j in range(17, 25)]
    barred = [norm(rebuilt(shares(parties, s))) > 1e6 for s in sets]
    held = list(range(16)) + [17]
    mended = M.centred(rebuilt(shares(parties, held)) - weights([i + 1 for i in held], 0)[-1] * v[17][:L])
    check("%s from before round 4, replayed after it with a vector in the kernel of P that has no image: all messages repeat, the kid is certified, parties 8 to 24 rebuild a first part of norm %.1e and sign nothing"
          % ("a copy of party 17" if len(who) == 1 else "copies of all eight", norm(rebuilt(shares(parties, range(8, 25))))),
          equal and certified(seen) and parties[1].kid == run[1].kid and not signs(run[1].pk, rebuilt(shares(parties, range(8, 25)))))
    check("  %d of %d honest sets are barred, just those with a copied party; the set of parties 0 to 15 and 17 signs once the cheater takes its vector off" % (sum(barred), len(sets)),
          barred == [bool(set(s) & set(who)) for s in sets] and signs(run[1].pk, mended) and not signs(run[1].pk, rebuilt(shares(parties, held))))
parties, seen = deepcopy(paused)
why = ends(lambda: parties[17].go(*moved(parties[0], seen, 17, v[17]), number=4))
check("control, with no copy a second request for round 4 is " + why, why == "refused at the order of rounds")
parties, seen = deepcopy(base)
guess = in_kernel(project(run[0].sid, [parties[0].coin2] + [H("guess", l) for l in range(1, N)]), a, big)
seen.append([x.go(*(moved(parties[0], seen, 17, guess) if x.i == 17 else reply(seen[2], x.i))) for x in parties])
why = ends(lambda: rounds(parties, 2, seen))
check("control, with no copy the vector is aimed at a matrix from guessed coins, and the run is " + why, why == "refused at (G7) degree")
parties, seen = deepcopy(paused)
parties[17] = deepcopy(copies[17])
parties[17].go(*moved(parties[0], seen, 17, no_image(a, rng.integers(0, Q, L))))
why = ends(lambda: rounds(parties, 2, seen))
check("control, a copy and a vector with no image outside the kernel: the run is " + why, why == "refused at (G7) degree")

print("3. The five rounds: a recording, 16 stores and the lasting seed of one honest party")


def opened(h, i, honest, seed):
    """The honest parties with which the reader forms the pair key of i, those for which it reads both parts (their first polynomials), and whether it forges."""
    c = Class(False, h, "lasting")
    run = start(c, "lasting")
    log, bad = rounds(run, 5, []), [x for x in range(N) if x not in honest]
    known = {g: s for x in bad for g, s in run[x].seeds.items()}
    for j, (ct, box, _) in reply(log[0], i)[1].items():
        known = {**c.opened(j, i, log[0][j][0], ct, c.kem.decaps(seed(c), ct), box), **known}
    sid, salt, seeds = run[bad[0]].sid, run[bad[0]].salt, {g: known.get(g, b"") for g in c.dealer}
    pad = lambda l, x: c.pad(salt, l, x, c.root(sid, l, x, seeds))
    point = lambda l, x: pad(l, x) if derives(x, l) else (log[2][l][1][x][0] - pad(l, x)) % Q
    part = lambda l, x: M.centred(through({y + 1: point(l, y) for y in bad + [x]}, 0))
    others = [l for l in honest if l != i]
    pairs = [l for l in others if H("pair", run[bad[0]].kid, sorted((i, l)), c.root(sid, i, l, seeds)) == run[i].pair[l]]
    both = [l for l in others if (part(i, l) == run[i].part[:L]).all() and (part(l, i) == run[l].part[:L]).all()]
    # The stores give the value at zero up to the honest parts, through the point of the sum at x_i.
    at_i = sum(point(l, i) for l in others + bad) + through({**{y + 1: point(i, y) for y in bad}, others[0] + 1: point(i, others[0])}, i + 1)
    return pairs, both, signs(run[i].pk, rebuilt({i: at_i, **shares(run, bad)}), b"never approved")


for h in (2, 3):
    dealer = Class(False, h, "lasting").dealer
    free = lambda i, l, x: all(d != i for g, d in dealer.items() if i in g and l in g and set(g) <= set(x))
    draw = lambda: sorted(rng.choice(N, 9, replace=False).tolist())
    some = next(x for x in iter(draw, None) if 0 < sum(free(x[4], l, x) for l in x if l != x[4]) < 8)
    want = [l for l in some if l != some[4] and free(some[4], l, some)]
    pairs, both, won = opened(h, some[4], some, lambda c: c.lasting[some[4]])
    check("h = %d, one drawn coalition: the pair keys with %d of 8 honest parties and the shared parts of both ends, just where the party dealt none of their hidden seeds; no forgery" % (h, len(want)),
          pairs == both == want and not won)
    check("  control, under another seed: no pair key, no part and no forgery", opened(h, some[4], some, lambda c: H("other")) == ([], [], False))
dealer = Class(False, 2, "lasting").dealer
none = [12] + [l for l in range(N) if l != 12 and dealer[tuple(sorted((12, l)))] != 12][:8]
pairs, both, won = opened(2, 12, none, lambda c: c.lasting[12])
check("h = 2, a party that dealt no hidden seed: all eight pair keys, all shared parts and a forgery with no response", len(pairs) == len(both) == 8 and won)
check("  control, under another seed: none of these", opened(2, 12, none, lambda c: H("other")) == ([], [], False))
print("all checks and controls hold" if ok else "FAILED")
