"""A toy of robust Frazil for large groups (proofs/tables-large-robust.md) at full size, under a stock verifier.

Run:  python3 tables_robust_toy.py   (about five minutes)

Batches are ideal up to the pass of the first check, and tables_robust_batch_toy.py runs them on real dealings. The second check does not run, the audit names a false point by the dealt values in place of a replay, and no play lies in the last MACs or in rounds 1 and 2 of the run. The other steps from the roots on run on points,
subkeys, pads, votes and marks, and tables_robust_moves.py plays a lying coordinator. Floats stand for exact Gaussians, SHAKE256 for F and Hash, and alias tables for rows at the first 1.
"""
from _robust_plays import *

print("1. Signatures with no lie, under signer sets that change with each list")
for N, out, total, size in ((4, 0, 10, (4, 1)), (4, 1, 10, (4, 1)), (7, 0, 20, (4, 1)), (7, 2, 10, (4, 1)), (13, 1, 10, (6, 1)), (13, 4, 10, (6, 2)), (25, 0, 20, (6, 1)), (25, 3, 8, (6, 1)), (25, 8, 8, (6, 1)), (50, 0, 4, (4, 1)), (100, 0, 3, (4, 1)))[:11 - 5 * QUICK]:
    g = group(N, N + out, size=size)
    g.late = set(range(1, out + 1))
    ok = sum(bool(g.sign(b"message %d" % i)) for i in range(total))
    check("%d holders, %d left out: %d of %d verify, in %d lists and %d batches; %d long releases, each a miss of the format; refused by the verifier %d; events %d" % (N, out, ok, total, g.n.lists, g.n.batches, g.n.long, g.n.refused, len(g.events)),
          ok == total and not g.events and g.n.long == g.n.missed and not g.n.refused)
g = group(7, 7)
g.K = Box(**{k: getattr(g.K, k) for k in dir(g.K) if k[0] != "_"})
g.K.finish = lambda *x, true=g.K.finish: true(*x) and not x[3][0] % 2 and true(*x)
ok = sum(bool(g.sign(b"message %d" % i)) for i in range(6))
check("control: a verifier that refuses half of all signatures still gives %d of 6, and the count shows its refusals" % ok, ok == 6 and g.n.refused > 0)


AFTER = {
    "a false term of the coin": ("", coin), "a false term in Number, for one honest owner": ("", part("number", 0, row)), "false terms in Number, for all owners": ("", part("number", 0, rows)),
    "a false tag in Number": ("", part("number", 1, lambda g, j, x, v: flip(x))), "a false low digit in the wrap": ("", part("number", 2, lambda g, j, x, v: flip(x))),
    "a false top digit in the wrap": ("", part("number", 2, lambda g, j, x, v: flip(x, 7, 128))), "none on a coin with a pick": ("", whole("number", lambda g, j, x, v: "none")),
    "a false term of a lock at a pass": ("p", lock), "false terms of all locks at a pass": ("p", part("release", 0, rows)), "a false tag in Release at a pass": ("p", part("release", 1, lambda g, j, x, v: flip(x))),
    "a false refusal at a refusal": ("r", refusal), "false locks and a guess of the refusal at a pass": ("p", both(part("release", 0, rows), refusal)),
    "a false point of the response": ("p", part("release", 2, lambda g, j, x, v: (x + (np.arange(len(x)) == 3)) % q)),
    **{"silence at " + x: ("p", silent(x)) for x in ("list", "number", "release")},
    **{"another subkey for %s, %s" % (u, w): (k, keyed(u, *c)) for u, k in (("list", ""), ("wrap", ""), ("lock", "p"), ("refuse", "r")) for w, c in (("true mark", (0, 1)), ("false mark", (1, 1)), ("no key at the gate", (1, None)), ("false key at the gate", (1, b"k" * 32)))},
    **{"a false coin, and in the dispute " + w: ("", both(one(coin), p)) for w, p in (("false votes", votes("burn")), ("no votes", silent("burn")), ("silence", silent("open 2")), ("false points of the coin", field("open 2", "coin", lambda g, j, x, v: flip(x))),
        ("false points of a blind", field("open 2", "blind", lambda g, j, x, v: flip(x, -1))), ("false top digits of the number", field("open 2", "point", lambda g, j, x, v: x + U(j % 31 + 1 << 59))))},
    "one false tag in Number, and in the dispute false keys": ("", both(one(part("number", 1, lambda g, j, x, v: flip(x))), field("open 2", "key", lambda g, j, x, v: flip(x)))),
    "a false coin, and in the dispute other subkeys": ("", both(one(coin), field("open 2", "list", lambda g, j, x, v: other(g, j, x, 0)))),
    **{"a false lock, and in the dispute " + w: ("p", both(one(lock), p)) for w, p in (("false votes", both(votes("burn"), votes("vouch"))), ("no second votes", silent("vouch")), ("false points of b", field("open 3", "b", lambda g, j, x, v: flip(x))),
        ("false points of the refusal blind", field("open 3", "short", lambda g, j, x, v: flip(x))), ("silence at (E4)", silent("open 4")), ("false points of a blind", field("open 4", "blind", lambda g, j, x, v: flip(x))),
        ("false points of the response", field("open 4", "z", lambda g, j, x, v: (x + j) % q)), ("points of the response in concert", field("open 4", "z", lambda g, j, x, v: (x + shift(g, v)[j]) % q)), ("a false key", field("open 4", "key", lambda g, j, x, v: flip(x))))},
    **{"a false response, and then " + w: ("p", both(one(part("release", 2, lambda g, j, x, v: (x + 1) % q)), p)) for w, p in (("false votes", votes("show")), ("no votes", silent("show")), ("silent witnesses", silent("witness")), ("false witnesses", whole("witness", lambda g, j, x, v: (x + j) % q)))},
}
AHEAD = {
    "false hashes of keys": whole("fix", lambda g, j, x, v: dict.fromkeys(x, b"")), "a false root": whole("root", lambda g, j, x, v: b""), "a false first string": part("audit", 0, lambda g, j, x, v: b""),
    "a false point of x": audit("px", lambda g, j, x: (flip(x[0]), x[1])), "a false point of mu": audit("pmu", lambda g, j, x: (x + 1) % q), "a false noise key": audit("eta", lambda g, j, x: flip(x)),
    "a false salt": audit("salt", lambda g, j, x: b""), "false term keys": audit("term", lambda g, j, x: other(g, j, x, 0) if x else x), "false leaves": part("audit", 2, lambda g, j, x, v: dict.fromkeys(x, b"")),
    "a false second string": whole("lock 2", lambda g, j, x, v: b""), "a Commit off its leaf": whole("commit", lambda g, j, x, v: {i: (y[0], y[1][:-1] + [y[1][-1] ^ 1]) for i, y in x.items()}),
    "noise that is bent in all attempts": whole("bend", lambda g, j, x, a: 200000), **{"silence at " + x: silent(x) for x in ("fix", "root", "audit", "lock 2", "commit")},
    **{"another term key, " + w: keyed("term", *c) for w, c in (("true mark", (0, 1)), ("false mark", (1, 1)), ("no key at the gate", (1, None)))},
}


READ = {      # these lies come after a first one, and must be read
    "one false tag in Number, and in the dispute false keys": lambda g, many, members: (g.events[0].who, g.events[0].why) == (list(range(1, members + 1)), "a false message of Number"),
    "a false response, and then silent witnesses": lambda g, many, members: g.late >= set(range(members + 1, many + 1)),
}


def play(N, seed, kinds, lie, many, members, total=1, drop=()):
    g = group(N, seed, *drop, cheats=range(1, many + 1), size=(3, 1))
    g.lie = lie(g)
    S = sorted(list(range(1, members + 1)) + [0] + list(range(many + 1, N))[:g.T - members - 1])
    ok = all(g.sign(b"play %d" % i, kinds or "p", S if i == 0 else None) for i in range(total))
    return g, ok and g.sound() and len(g.events) <= many and not g.n.struck


def table(plays, title):
    print(title)
    runs = 0
    for i, (what, (kinds, lie)) in enumerate(plays.items()):
        res = []
        for N, many, members in ((4, 1, 1), (7, 2, 1), (13, 4, 3), (25, 8, 6))[:3 + (i % 6 == 0 and not QUICK)]:
            g, ok = play(N, 100 + i, kinds, lie, many, members)
            res.append((ok and bool(g.events) and ("at the gate" not in what or g.gates > 0) and (what not in READ or READ[what](g, many, members)), "%d: %s" % (N, ", ".join("%s %d" % (e.how, len(e.who)) for e in g.events))))
        runs += len(res)
        check(what + ": " + "; ".join(x for _, x in res), all(x for x, _ in res))
    print("   %d plays" % runs)


table(AFTER, "2. Lies after the message: all messages are signed, only cheaters are named or late, and no pass is struck out")
table({k: ("", v) for k, v in AHEAD.items()}, "3. Lies ahead of the message")
print("4. More plays")
for N, members in ((7, 2), (13, 4), (13, 2), (25, 8), (50, 16), (100, 33), (100, 20))[:7 - 3 * QUICK]:
    g, ok = play(N, 300 + N, "p", concert, SIZES[N][0], members)
    check("%d holders, all cheaters shift the response in concert, %d of them signers: signed, %d long releases, %d with two candidates, events %d" % (N, members, g.n.long, g.n.many, len(g.events)), ok and g.n.many >= 1 and not g.events)
if not QUICK:
    check("the last list decoding among 100 took under one second", g.secs < 1)
n = []
for d in ((), ("beside",)):
    g = group(7, 350, *d, cheats=[1, 2], size=(9, 1))
    g.lie = concert(g)
    n += [all(g.sign(b"long %d" % i, "p", [0, 1, 2, 3, 4]) for i in range(6)) and not g.events, g.n.vain]
check("seven holders, two in concert on six messages: %d list beside a long release is spent in vain, and %d if the next list never waits" % (n[1], n[3]), n[0] and n[2] and n[1] == 1 and n[3] >= 4)
movers = lambda m: play(25, 400, "p", lambda g: (lambda h: lambda st, j, x, v: h(st, j, x, v) if j <= m else x)(closest(g)), 8, 8)
(g, ok), (g6, ok6) = movers(5), movers(6)
check("25 holders, a shift with zeros at d_z honest holders: five of eight are too few for a second candidate, named %d; six give %d long release with two candidates, named %d" % (len(g.named), g6.n.many, len(g6.named)),
      ok and g.named == {1, 2, 3, 4, 5} and not g.n.many and ok6 and g6.n.many >= 1 and not g6.named)
g, ok = play(25, 410, "p", lambda g: (lambda h: lambda st, j, x, v: h(st, j, x, v) if j <= 6 else None if st == "witness" else x)(closest(g)), 8, 6)
check("the same by six signers, and two witnesses are silent: signed, %d long release with two candidates, events %s" % (g.n.many, [(e.how, e.who, e.why) for e in g.events]), ok and g.n.many == 1 and not g.named and g.late == {7, 8} and len(g.events) == 1)
for what in ("a false coin, and in the dispute false top digits of the number", "a false lock, and in the dispute false points of a blind")[:2 - 2 * QUICK]:
    g, ok = play(100, 450, *AFTER[what], 33, 20)
    check("100 holders, 33 cheaters, %s: named %d" % (what, len(g.named)), ok and len(g.named) == 33)
n = [sum(play(7, 460 + i, "p", silent("release"), 2, 1, 1, d)[0].n.struck for i in range(4)) for d in ((), ("go on",))]
check("silence at Release strikes out %d passes in four plays, and %d if the coordinator drops the list" % tuple(n), n[0] == 0 and n[1] >= 3)
only = lambda j0, p: lambda g: (lambda h: lambda st, j, x, v: h(st, j, x, v) if j == j0 else x)(p(g))
false_b, n = field("open 3", "b", lambda g, j, x, v: flip(x)), []
for d in ((), ("kinds",)):
    for lie in (both(only(1, silent("release")), only(2, false_b)), both(only(1, both(lock, false_b)), only(2, silent("open 4")))):
        g = group(7, 5, *d, cheats=[1, 2], size=(3, 1))
        g.lie = lie(g)
        n.append((bool(g.sign(b"m", "p", [0, 1, 2, 3, 4])), sorted(g.named), sorted(g.late)))
check("a liar and a silent party in one dispute, named and late: %s, %s; with one kind for all: %s, %s" % tuple(x[1:] for x in n), n[:2] == [(True, [2], [1]), (True, [1], [2])] and all(set(x[1]) & set(x[2]) for x in n[2:]))
ALL, n = [x for _, x in AFTER.values()] + list(AHEAD.values()) + [concert], Box(ok=0, events=0, lists=0, out=0)
RUNS = 24 - 16 * QUICK
for i in range(RUNS):
    def mixed(g):
        memo = {}
        def lie(st, j, x, v):
            at = j, g.n.lists, g.n.batches
            if at not in memo: memo[at] = ALL[g.rng.integers(len(ALL))](g) if g.rng.random() < 0.5 else lambda *y: y[2]
            return memo[at](st, j, x, v)
        return lie
    N = (7, 10, 13)[i % 3]
    g, ok = play(N, 500 + i, "", mixed, SIZES[N][0], 1, 6)
    n.ok += ok; n.events += len(g.events); n.lists += g.n.lists; n.out += len(g.named | g.late)
check("%d runs of six messages among 7, 10 and 13, where f cheaters draw a lie for each list and batch: %d sound, %d events, %d cheaters out, %d lists" % (RUNS, n.ok, n.events, n.out, n.lists), n.ok == RUNS)
spoiled, RUNS = [], 150 - 120 * QUICK
for i in range(RUNS):
    g = group(4, 700 + i, cheats=[1], lie=lambda st, j, x, a: 200000 * (a.i == 2) if st == "bend" else x)
    spoiled.append(0)
    while not g.named:
        g.v = None
        try: g.run(b"bent")
        except Event as e: g.named.update(e.who)
        spoiled[-1] += bool(g.v and g.v.a.i == 2 and g.v.b and not g.v.sig and not g.named)
        if g.ready and not any(a.i == 2 for a in g.ready): g.ready = []
check("one bent attempt in each batch of four, one audited: %.2f spoiled releases for a name over %d names, with a standard error of %.2f, at a bound of 1.77" % (np.mean(spoiled), RUNS, np.std(spoiled) / RUNS ** .5), abs(np.mean(spoiled) - 1.77) < 2.5 * np.std(spoiled) / RUNS ** .5)
sys.exit(1 if bad else 0)
