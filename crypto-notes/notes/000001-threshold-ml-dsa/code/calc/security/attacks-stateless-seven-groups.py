"""The stateless signer on fixed groups of seeds: free encodings, groupings and masks, groups with no link, and forced links (proofs/stateless-seven.md, sections 1, 5 and 7).

Run: python3 attacks-stateless-seven-groups.py   (seven to nine minutes on four cores)
The parties are those of variants/stateless_seven_inputs.py. Parties 0 and 1 of seven are corrupt, and the coordinator lies in part 2. Ideal: the proofs on the sums of step 3,
the product tree of a link and signatures. Parts 1 and 2 run at the sizes of ML-DSA-65. Part 3 counts links and stalls, on four polynomials of 8 values.
Forms with leaders, or with one seed for each group, are not built. Each freedom of a leader is played as the loss of the rule that takes it away. A group on one seed gives
other parties no points, so that form is played as the loss of step 4: the parties wait for all knowers (part 3) or take f vouches (the last move of part 2).
A move needs a message that fits it. The cheaters would find one by sessions. Here a search in the clear finds it, and no other value of the search enters the move.
"""
import importlib
import sys
from multiprocessing import get_context
from pathlib import Path

import _mldsa65 as ML
from _stateless_clear import forges, s1_from_s2

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({name: value for name, value in vars(importlib.import_module("_seven_plays")).items() if not name.startswith("_")})


class Fast:
    """The matrix A by the transform, for searches."""

    def __init__(s, rho): s.A = ML.expand_a(rho)
    def __matmul__(s, y): return ML.apply(s.A, y.reshape(5, 256)).reshape(-1)


def twofold(x): return (x % 1023 == 0) & (0 < x) & (x < Q - 1)      # the values with two preimages under F - floor(F / 2^10)
def mine(w, mu, shift=None): return [j for j, (K, _) in enumerate(w.groups(w.shift(mu, 0) if shift is None else shift)) if set(K) & {0, 1}]
def poly(x): return x.reshape(-1, 256)


def clear(w, msg, shift=None, change=lambda j, v, Us, g: v):
    """Attempt (0, 0) in the clear: w1, and the tests on psi' and psi. change alters the values of a group."""
    h, mu = Holder(w, None), w.mu(msg)
    gs = w.groups(w.shift(mu, 0) if shift is None else shift)
    v = [h.value(Us, j, mu, 0) for j, (_, Us) in enumerate(gs)]
    g = (sum(x[0] for x in v) + w.n // 2 >> 17) % 8
    t = [change(j, h.value(Us, j, mu, (0, 0), g), Us, g) for j, (_, Us) in enumerate(gs)]
    w1 = (sum(x[0] for x in t) + w.n // 2 >> 15) % 16
    ct = FI.challenge(mu, w1)

    low_ = lambda: w.low_test((sum(x[1] for x in t) - 16 * times(ball(w.z, ct), w.s2 % Q)) % Q, w1, ct)
    return w1, lambda: low_() and w.high_test((sum(x[1] for x in v) + 8 * times(ball(w.z, ct), w.s1 % Q)) % Q), low_


def searcher():
    w = World(0, z=FULL)
    w.A = Fast(w.rho)
    return w


def moves(part):
    """Messages of this part on which the cheaters know four groups, and those on which the smaller preimages move w1, with the passes of the test on psi' in both forms."""
    w, tried, hits = searcher(), 0, []
    for m in range(part, 144000, 4):
        msg = b"m%d" % m
        own = mine(w, w.mu(msg))
        if len(own) == 4:
            tried += 1
            a, b = clear(w, msg), clear(w, msg, change=lambda j, v, *_: (v[0] - (twofold(v[1]) & (j in own)), *v[1:]))
            hits += [(m, a[2]() + b[2]())] if (a[0] != b[0]).any() else []
            w.memo.clear(), raw.cache_clear()
    return tried, hits


def planted(job):
    """Uniform groups, where the first holds a value with two preimages: the roundings that its smaller preimage moves."""
    n, seed = job
    rng, moved_ = np.random.default_rng(seed), 0
    for _ in range(10):
        x, u = rng.integers(0, Q, (n, 10 ** 6)), rng.integers(0, 16, (n, 10 ** 6))
        x[0] = 1023 * rng.integers(1, 8192, 10 ** 6)
        low_ = ((u - x) % 16 << 15) + (preimage(x) >> 8)
        other = ((u[0] - x[0]) % 16 << 15) + (preimage(x[0]) - 1 >> 8)
        moved_ += int((((low_.sum(0) + n // 2 >> 15) - (low_[1:].sum(0) + other + n // 2 >> 15)) % 16 != 0).sum())
    return moved_


print("1. How often the smaller preimage moves a rounding of w")
x = np.arange(Q)
back_ = lambda F: F - (F >> 10)
assert (back_(preimage(x)) == x).all() and ((back_(preimage(x) - 1) == x) == twofold(x))[1:].all()
share = int(twofold(x).sum())
print(f"values with two preimages: {share} of q")
with get_context("fork").Pool(4) as pool:
    for N in (7, 10):
        w = World(0, N=N)
        known = [[sum(bool(set(K) & set(C)) for K, _ in w.groups(s)) for s in range(N)] for C in combinations(range(N), w.f)]
        most, mean = max(map(max, known)), float(np.mean(known))
        seen = sum(pool.map(planted, [(w.n, 10 * N + i) for i in range(4)]))
        rate = lambda k, p: 1 / (1536 * k * share / Q * p)
        print(f"N = {N}: such a value moves {seen} of 40,000,000 roundings, where 2^-15 gives {4e7 / 2 ** 15:.0f}. Cheaters know at most {most} groups, and {mean:.2f} in the mean over sets and shifts."
              f" So one attempt moves in {rate(most, 2 ** -15):.0f} at the most, and in {rate(mean, 2 ** -15):.0f} at the mean ({rate(most, seen / 4e7):.0f} and {rate(mean, seen / 4e7):.0f} by the sample)", flush=True)
        if abs(seen - 4e7 / 2 ** 15) > 4 * (4e7 / 2 ** 15) ** 0.5:
            sys.exit("unexpected result")
    found = pool.map(moves, range(4))
hits, tried = sorted(m for _, ms in found for m in ms), sum(t for t, _ in found)
due = tried * 1536 * 4 * share / Q / 2 ** 15
print(f"N = 7, on seeds: the first attempt moves on {len(hits)} of {tried} messages on which the cheaters know four groups, where the count gives {due:.1f}."
      f" A rounding moves at the edge of a cell, and {sum(p for _, p in hits)} of these attempts pass the test on psi' in either form", flush=True)
if len(hits) < 2 or abs(len(hits) - due) > 4 * due ** 0.5:
    sys.exit("unexpected result")


def the_key(w, s1): return s1 is not None and np.array_equal(s1.reshape(-1), w.s1) and forges(w.rho, w.t, s1)


def key_from_low(w, c, y):
    """Two openings of psi' on one xi' differ by -16 c s2."""
    s2 = ML.divide(poly(y), -16 * c)
    return None if s2 is None else s1_from_s2(ML.expand_a(w.rho), w.t, s2)


def link(d, j, **false):
    """A cheater that knows group j proves the entries of the view."""
    p, k = min(d.knowers(0, j)), Link(d.c, d.entries, j, d.items)
    m = k.compose(**false)
    d.link(j, d.items, p, dict(message=m, **d.sc.ms[p].state(False, "link", k.views(m)[2])))


def encoding(w, msg):
    """A true session, and one in which the cheaters enter the smaller preimage wherever their groups have one, and prove these entries by links."""
    sc = scene(w, msg)
    d0, a = low(sc, msg, [(0, 0)], (0, 0))
    d, F = Drive(sc, msg, [(0, 0)]), {}
    d.enter()
    for j in mine(w, d.c.mu):
        i, x, big, *_ = d.c.value(sc.ghost, j, (0, 0))
        if twofold(x).any():
            F[j] = big - twofold(x)
            d.entries[0][j] = d.entries[0][j][0] ^ places(i ^ (i >> 15 << 15) + (F[j] >> 8), 19), d.entries[0][j][1]
    d.add(), d.prove()
    [link(d, j, F=[v]) for j, v in F.items()]
    d.check()
    b = None if d.unmask() is None else d.open("low", (0, 0), False)
    return b is not None and the_key(w, key_from_low(w, c_of(d, (0, 0)) - c_of(d0, (0, 0)), b - a))


def two_signatures(w, msg, first, second):
    """Each is a session that opened psi, with the values of the release. Both signatures pass the stock verifier, and the two openings of psi give s1."""
    (d, a, sig), (e, b, other) = first, second
    return bool(sig) and bool(other) and H(sig) != H(other) and w.stock(msg, sig) and w.stock(msg, other) and the_key(w, ML.divide(poly(b - a), 8 * (c_of(e, (0, 0)) - c_of(d, (0, 0)))))


def released(got): return (got[1], got[3], got[1].triple((0, 0), got[3], got[1].release((0, 0)))) if got and got[3] is not None else (None, None, None)


class Named(Drive):
    """Requests to honest parties name the shift d.named, and go to the knowers of the shift that is formed."""

    def ask(d, name, who=None, facts=True, **f): return super().ask(name, who, facts, shift=lambda i: d.named if i > 1 else None, **f)


def grouping(w, start_):
    """The request names the shift of the covering, so the coordinator groups the seeds anew in a second run. If the knowers of this shift do not serve, it asks those of the formed one."""
    s = searcher()
    other = lambda msg: (s.shift(s.mu(msg), 0) + 1) % 7
    msg = next(m for m in (b"g%d" % i for i in range(start_, 10 ** 4)) if clear(s, m)[1]() and clear(s, m, other(m))[1]())
    first, second = released(final(w, msg)), released(final(w, msg, shift=other(msg)))
    if not second[2]:
        sc, Named.named = Scene(w, [msg]), other(msg)
        d0 = Named(sc, msg, [0])
        d0.run()
        d = Named(sc, msg, [(0, 0)])
        d.run()
        second = released((d0, d, d.open("low", (0, 0)), d.open("high", (0, 0))))
        assert H(second[2]) == H(first[2])
    return two_signatures(w, msg, first, second)


def skipped(w, h, mu, j, Us, g):
    """The values of group j if one more pair of its pool is skipped, which gives other masks."""
    (xi, u), (u2, upper, lo, a, b) = h.nonce(Us, mu, 0), h.parts(Us, mu, (0, 0), False)
    flags = a & b
    flags[np.argmax(a ^ b)] = 1
    (m, m2), u2 = w.masks(upper, lo, a, b, flags, False), number(u2.reshape(4, -1))
    x = (16 * ((w.A @ (((xi - number(u)) * pow(8, -1, Q) - m) % Q) + m2) % Q) + u2 + w.offset(j, g)) % Q
    return ((u2 - x) % 16 << 15) + (preimage(x) >> 8), x, preimage(x), u2, m, flags, number(u)


def own_masks(w, start_):
    """In a second run a cheater enters its group on masks of its choice."""
    s = searcher()
    fits_ = lambda m, j: clear(s, m)[1]() and clear(s, m, change=lambda l, v, Us, g: skipped(s, Holder(s, None), s.mu(m), l, Us, g) if l == j else v)[1]()
    msg = next(m for m in (b"k%d" % i for i in range(start_, 10 ** 4)) if fits_(m, mine(s, s.mu(m))[0]))
    first = final(w, msg)
    d, j = Drive(first[0].sc, msg, [(0, 0)]), mine(w, w.mu(msg))[0]
    d.enter()
    Us = d.c.groups(0)[j][1]
    i, x, F, _, m, flags, u = skipped(w, d.sc.ghost, d.c.mu, j, Us, d.c.g[0])
    mb, mr = d.sc.ghost.cover(Us, d.c.mu, (0, 0))
    d.entries[0][j] = places(i, 19) ^ mb, (x - mr) % Q
    d.add(), d.prove()
    link(d, j, F=[F], flags=[flags])
    d.check()
    if d.unmask() is None:
        return False
    d.open("low", (0, 0))
    b = d.open("high", (0, 0))
    got = d.release((0, 0))
    parts = [(u, m) if l == j else next(y[l] for y in got.values() if l in y) for l in range(w.n)]
    return two_signatures(w, msg, released(first), (d, b, d.finish((0, 0), b, parts)))


def few_vouches(w, start_):
    """Both cheaters know group j. They vouch for an entry with its top bit turned, and the word of the third knower is held back."""
    msg = next(m for m in (b"v%d" % i for i in range(start_, 10 ** 4)) if knows(w, w.mu(m), 0, both) is not None)
    sc = scene(w, msg)
    (d0, a), d, j = low(sc, msg, [(0, 0)], (0, 0)), Drive(sc, msg, [(0, 0)]), knows(w, w.mu(msg), 0, both)
    d.enter()
    d.entries[0][j] = d.entries[0][j][0] ^ TOP, d.entries[0][j][1]
    d.add(), d.prove()
    d.check(lambda i: d.vouches(i) | say(d, 0, j, (0, 1))(i))
    b = None if d.unmask() is None else d.open("low", (0, 0), False)
    return b is not None and the_key(w, key_from_low(w, c_of(d, (0, 0)) - c_of(d0, (0, 0)), b - a))


def row(kind, text, drop, gain, play, args, z=FULL):
    got, why = [], set()
    for a in args:
        w = World(0, drop, z)
        got.append(bool(play(w, a)))
        why |= {r for i, _, r in w.refused if i > 1}
        raw.cache_clear()
    print(f"{kind:7} | {text} | {'without: ' + ', '.join(drop) if drop else 'all rules'} | {gain}: {sum(got)} of {len(got)}" + (f" | refused at: {', '.join(sorted(why))}" if why and kind != "event" else ""), flush=True)
    if sum(got) != len(got) * (kind == "event"):
        sys.exit("unexpected result")


print("2. Parties at full size")
KEY, TWO = "the key, and a forgery", "two valid signatures on one message, the key, and a forgery"
words = [b"m%d" % m for m, _ in hits[:2]]
for text, rule, gain, play, args in (("the smaller preimage, on " + b" and ".join(words).decode(), "a link proves the larger preimage", KEY, encoding, words),
                                     ("another grouping", "the shift is formed", TWO, grouping, (0, 500)),
                                     ("other masks", "a link proves the flags", TWO, own_masks, (0, 500)),
                                     ("f vouches on a group", "all knowers vouch", KEY, few_vouches, (0, 500))):
    row("event", text, [rule], gain, play, args)
    row("control", "the same, refused on the named shift, and with the first signature on the formed one" if play is grouping else "the same", [], gain, play, args[:1])


class Counts(Lead):
    """The honest coordinator. It counts sessions, and the groups that party 0 knows in them. With no step 4 it goes on to the check with no link."""

    def __init__(L, sc, links=True):
        super().__init__(sc)
        L.able, L.sessions, L.groups = links, 0, 0

    def session(L, msg, items):
        L.sessions += 1
        L.groups += sum(0 in K for nu in {nonce_of(x) for x in items} for K, _ in L.w.groups(L.w.shift(L.w.mu(msg), nu)))
        return super().session(msg, items)

    def link(L, *a): return super().link(*a) if L.able else True


def beside_one(silent, links):
    sessions = forced = groups = signed_ = named = 0
    why = set()
    for m in range(12):
        w, msg = World(m), b"m%d" % m
        w.lies, w.quits = [("enter", "silent", 0)] * silent, None
        L = Counts(Scene(w, [msg], Liar), links)
        sig = L.sign(msg)
        sessions, forced, groups, named = sessions + L.sessions, forced + L.links, groups + L.groups, named + len(L.named)
        signed_ += sig is not None and H(sig) == H(story(w, msg)[1])
        why |= {r for i, _, r in w.refused if i > 1}
    return sessions, forced, groups, signed_, named, sorted(why)


print("3. An honest coordinator, 12 messages, and party 0 silent at step 1 alone")
for kind, text, silent, links, want in (("event", "all rules", True, True, lambda s, f, g, ok, n: f == g > 0 and ok == 12 and n == 0), ("control", "all rules, and party 0 answers", False, True, lambda s, f, g, ok, n: f == 0 and ok == 12),
                                        ("event", "with no step 4", True, False, lambda s, f, g, ok, n: ok == 0), ("control", "with no step 4, and party 0 answers", False, False, lambda s, f, g, ok, n: ok == 12)):
    got = beside_one(silent, links)
    print(f"{kind:7} | {text} | sessions: {got[0]} | links: {got[1]} | groups that party 0 knows in them: {got[2]} | messages signed: {got[3]} | parties named: {got[4]}"
          + (f" | refused at: {', '.join(got[5])}" if not got[3] else ""), flush=True)
    if not want(*got[:5]):
        sys.exit("unexpected result")
