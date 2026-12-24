"""Attacks on the sessions of Flurry (specs/flurry.md, sections 5, 8 and 9): signer sets, nonces, masks, the slow path and cheaters with no name, against the parties of _flurry_rules.py.

Run: python3 attacks-flurry-signing.py   (about a minute)

All sizes and budgets are those of the specification. Unless a label says otherwise there are five makers and T = 3, and labels name the corrupt places. The moves on fractions depend on these places, and the script counts the sets of places for which they reach the key.
For a set of fewer than T, where nu_S is 0 or less, a party with no test on the size pays at nu = 1.
Applications approve each message of a session, and none approves the message of a forgery. Pair keys are drawn in place of the pairing.
"""
from itertools import combinations, permutations

from _flurry_plays import *

SIX = (4, 5, 7, 8, 9, 10)
CAP = 18  # denominators up to CAP leave five deviations of the noise of two nonces between multiples of q / d
def enough(N): return 8.8 * 90.5 * N ** .5  # a modulus that covers 4.4 deviations of s1 on each side, for N pieces of deviation 90.5


def read_off(g, k, moves, run):
    """Takes the move whose fraction adds most to the modulus, until the modulus covers s1 or no move adds. A move is (fraction, arguments of run)."""
    r, odd = Residues(), lambda n: n // gcd(n, 2 ** 9)
    while r.mod < enough(len(k.D)) and r.used < 12:
        f, move = max(moves, key=lambda m: (m[0].denominator <= CAP) * (odd(r.gain(m[0])) if run.odd else r.gain(m[0])))
        if r.gain(f) == 1 or (got := run(*move)) is None: break
        if got: r.add(got[0], f, got[1])
    return r
def outcome(g, k, r): return r.used, r.mod, int(((r.rest - true_key(g, k)) % r.mod == 0).sum()) if r.mod > 1 else 0, forged(g, k.cert, r.key())


# Moves on fractions. Each lists (fraction, arguments) from the places alone.
def few_moves(g): return [(fraction(g, S, i), (S, i)) for i in g.lst.all if i not in g.bad for n in (1, 2) for out in combinations(g.bad, n) for S in [bytes(sorted({i, *g.bad} - set(out)))]]
def bare_moves(g): return [(fraction(g, S, i), (S, i)) for i, j in permutations([i for i in g.lst.all if i not in g.bad][:4], 2) for c in g.bad for S in [bytes(sorted({i, j, *g.bad} - {c}))]]
def split_moves(g):
    less = lambda i, j, c: bytes(sorted({i, j, *g.bad} - {c}))
    return [(fraction(g, less(i, j, c), i) + fraction(g, less(i, j, d), j), (i, j, less(i, j, c), less(i, j, d))) for i, j in combinations([i for i in g.lst.all if i not in g.bad], 2) for c, d in permutations(g.bad, 2)]
def moduli(moves, T, N):
    """The modulus that the moves reach, for each set of T - 1 corrupt places."""
    return [lcm(*[f.denominator for f, _ in moves(Obj(bad=C, lst=Obj(T=T, all=bytes(range(1, N + 1))))) if f.denominator <= CAP]) for C in combinations(range(1, N + 1), T - 1)]


def single(moves, T, N, bad):
    """The response of one honest signer is read alone: in a set of fewer than T (few_moves), or beside a second honest signer and T - 2 corrupt ones (bare_moves)."""
    def play(net):
        g = Group(net, T, N, bad)
        k = g.key()
        def run(S, i): return (s := session(g, k, S)) and s.whole and (stripped(g, k, s, i, s.ch[3]), s.ch[3])
        run.odd = False
        return outcome(g, k, read_off(g, k, moves(g), run))
    return play


def split(net):
    """7 of 10. Two honest signers get requests for two sets, on salts that give both of them the same rotations and so the same challenge."""
    g = Group(net, 7, 10, SIX)
    k = g.key()
    def run(i, j, S, S2):
        c = begin(g, k, bytes(sorted({*S, *S2})))
        made, mu = dict(zip(c.S, c.made)), R.mu_of(H(k.pk, 64), b"", b"approved")
        sides, seen, salts = [Obj(**vars(c) | dict(S=x, made=[made[p] for p in x])) for x in (S, S2)], ({}, {}), None
        while not salts:
            for n, x in enumerate(sides):
                rot = dict(zip(x.S, spin(k.kid, mu, x.S, b"".join(m[:64] for m in x.made), salt := net.fresh(32))))
                seen[n][rot[i], rot[j]] = salt
                if (rot[i], rot[j]) in seen[1 - n]: salts = [d[rot[i], rot[j]] for d in seen]
        asked, op = [g.request(k, x.S, x, b"", b"approved", salt)[2] for x, salt in zip(sides, salts)], {p: t.op for p, t in c.own.items()}
        for p, request in zip((i, j), asked): g.host[p].approve(k.at[p], b"", b"approved"); op[p] = g.host[p].reveal(k.by, k.at[p], c.name, request, b"", b"approved")
        v = 0
        for p, x, request in zip((i, j), sides, asked):
            ops = b"".join(op[n] for n in x.S)
            s = Obj(c=c, S=x.S, mu=mu, request=request, ch=g.challenge(k, mu, b"", request, ops))
            if not (z := g.host[p].answer(k.by, k.at[p], c.name, ops)): return False
            s.z = {p: unpack(z, 23)}
            v = v + stripped(g, k, s, p, s.ch[3])
        return v, s.ch[3]
    run.odd = False
    return outcome(g, k, read_off(g, k, split_moves(g), run))


def steering(net):
    """17 of 25. Party 1 runs a build with no radius of steering, so that it mostly hashes another w1 than party 2 on one request."""
    g = Group(net, 17, 25, range(3, 19))
    g.host[1].supply(other := read_list(net, g.raw, g.digest, g.lst.ek.values(), R=0), 1)
    k = g.key()
    row = other.row(k.D)
    def run(S):
        if not ((s := session(g, k, S)) and s.whole): return False
        one = Obj(**vars(s) | dict(ch=Challenge(g.domain, s.w, s.mu, row)))
        return stripped(g, k, one, 1, one.ch[3]) + stripped(g, k, s, 2, s.ch[3]), one.ch[3] - s.ch[3]
    run.odd = True
    sets = [bytes(sorted({1, 2, *g.bad} - {c})) for c in g.bad]
    return outcome(g, k, read_off(g, k, [(fraction(g, S, 1), (S,)) for S in sets], run))


def twice(net):
    """One nonce of party 1 is revealed and answered on two requests."""
    g = Group(net, bad=(4, 5))
    c = begin(g, k := g.key(), b(1, 4, 5))
    one, two = [(s := bind_to(g, k, c, M)) and collect(g, k, s) for M in (b"first", b"second")]
    return forged(g, k.cert, key_from(g, k, 1, share_from(g, k, one, two, 1)))


def chosen(net, event):
    """The opening of a committed nonce is read before Reveal. A false sum then sets w1 to a string that was fixed before the Commit."""
    g = Group(net, bad=(4, 5))
    k, S, salt = g.key(), b(1, 4, 5), net.fresh(32)
    w1, mu = unpack(net.fresh(768), 4), R.mu_of(H(k.pk, 64), b"", b"approved")
    want = R.SampleInBall(H(mu + pack(w1, 4), 48))
    c = begin(g, k, S)
    op = g.host[1].secret(k.at[1]).nonces[c.name].op if event else net.fresh(48)
    seen = unpack(c.made[0][64:], k.row.bw) - unpads(k.kid, 1, op, k.row)[1]
    rot = spin(k.kid, mu, S, b"".join(m[:64] for m in c.made), salt)
    s = collect(g, k, bind_to(g, k, c, b"approved", salt, Enc((w1 * 2 * R.GAMMA2 - A_of(g.domain)[:, 0]) % Q, k.row.bw) - X(rot[0], seen)))
    return s.whole and R.size(centre(s.bare - mul(want, true_key(g, k)), Q)) < SHORT and bool((s.ch[3] == want).all())


# ---- one cheater beside an honest coordinator ----
def flip(x, at): return x[:at] + b(x[at] ^ 1) + x[at + 1:]
class Cheater(Host):
    """It runs each step truly, and then spoils the parts of its replies that how names."""
    how = ()
    def open(h, *a): r = super().open(*a); return r[:48] + bytes(len(r) - 48) if "finish" in h.how else r
    def give(h, *a): r = super().give(*a); return flip(r, 0) if "take" in h.how else r
    def reveal(h, *a): r = super().reveal(*a); return None if "silent" in h.how else flip(r, 0) if "opening" in h.how else xor(r, h.net.fresh(48) + bytes(len(r) - 48)) if "slot" in h.how else r
    def disclose(h, *a): r = super().disclose(*a); return flip(r, 0) if "opening" in h.how else r
    def confirm(h, *a): r = super().confirm(*a); return bytes(len(r)) if "slow" in h.how else r
    def answer(h, *a): r = super().answer(*a); return r and (flip(r, 2) if "response" in h.how else r)
def with_cheater(net, *how):
    g = Group(net, hosts={i: (Cheater if i == 5 else Host)(net) for i in range(1, 6)})
    g.host[5].how = how
    return g
def opens(k, c, S, i, op): return bool(op) and unpads(k.kid, i, op, k.row, c.lab)[0] == c.made[S.index(i)][:64]
def lead(g, k, S):
    """One session of an honest coordinator. It gives whether a signature passes, the places that it names for a false opening, and those that refuse or stay silent."""
    c = g.commit(k, S)
    mu, _, request = g.request(k, S, c, b"", b"approved")
    ask = lambda what, who, *a: {i: getattr(g.host[i], what)(k.by, k.at[i], c.name, *[x(i) if callable(x) else x for x in a]) for i in who}
    missing = lambda got: [i for i, x in got.items() if not x]
    for i in S: g.host[i].approve(k.at[i], b"", b"approved")
    if missing(op := ask("reveal", S, request, b"", b"approved")): return False, [], missing(op)
    if c.lab: op = dict(zip(S, cut(xor(*op.values()), 48)))
    if c.lab and not all(opens(k, c, S, i, op[i]) for i in S) and g.net.keeps("a false slot names nobody"):
        tags = list(ask("confirm", S).values())
        if missing(op := ask("disclose", S, lambda i: to(i, S, tags))): return False, [], missing(op)
    if named := [i for i in S if not opens(k, c, S, i, op[i])]: return False, named, []
    if missing(z := ask("answer", S, ops := b"".join(op.values()))): return False, [], []  # the peak test, which the coordinator sees too
    sig = R.Combine([centre(sum(unpack(v, 23) for v in z.values()), Q)], k.pk, g.challenge(k, mu, c.lab, request, ops), b"", None)
    return bool(sig) and stock(k.pk, b"approved", sig), [], []


def refill(g, k, i):
    """Party i crashes, enters again and takes three gifts, of which one should count."""
    g.host[i].start()
    inv = g.enter(k, i)
    take(g, k, i, inv, [g.give(k, j, k.at[j], i, inv, 1000 * UNIT) for j in (3, 4, 5)])


def aside(net, how):
    """An honest coordinator meets refusals that false tags of place 5 cause, first at the step that how names. Then it makes keys on sets of three, where place 5 sends false tags for Finish.
    It gives the parties that are out, and whether a signature comes."""
    g, live = with_cheater(net, *how), {1, 2, 3, 4, 5}
    def silent(who):
        if not net.keeps("silence sets nobody aside"): live.difference_update(who)
    k = g.key(terms=GATED if "slow" in how else TERMS)
    silent([i for i in k.D if not k.done[i]])
    for i, j in ((1, 2), (3, 4)) if "slow" in how else (): silent(lead(g, k, b(i, j, 5))[2])
    for i in (1, 2) if "take" in how else (): refill(g, k, i); silent(lead(g, k, b(i, 4, 5))[2])
    first, g.host[5].how = 5 - len(live), ("finish",)
    for D in sorted(combinations(range(1, 6), 3), reverse=True):
        if set(D) <= live:
            k = g.key(bytes(D))
            silent([i for i in D if not k.done[i]])
            if k.cert and any(lead(g, k, k.D)[0] for _ in range(3)): return first, 5 - len(live), True
    return first, 5 - len(live), False


def late(net, event):
    """Take has no reply. A false tag of place 5 shows only as the refusal of the honest taker at its next Reveal."""
    g = with_cheater(net, *["take"] * event)
    refill(g, k := g.key(), 1)
    return lead(g, k, b(1, 4, 5))[1:] == ([], [1])


def burn(how, terms):
    """Parties 1 and 2 try 30 sessions with place 5. It gives signatures, named places, places that refuse or stay silent, and the units that a session costs party 1 at its lowest root."""
    g = with_cheater(Net(0), *how)
    k = g.key(terms=terms)
    before, got = spare(g, k, 1), [lead(g, k, b(1, 2, 5)) for _ in range(30)]
    return sum(x[0] for x in got), sorted({i for x in got for i in x[1]}), sorted({i for x in got for i in x[2]}), (before - spare(g, k, 1)) / UNIT / 30


def slot(net):
    """Place 5 changes the slot of party 1 in its gated reply, and is true in all else."""
    g = with_cheater(net, "slot")
    return lead(g, g.key(terms=GATED), b(1, 2, 5))[1] == [1]


class Telling(Host):
    @step
    def told(h, by, state, name):
        """What a refusal on the slow path tells its requester."""
        x = h.gated(by, state, name)
        return b"" if h.net.keeps("a refusal shows no tag") else b"".join(confirm(h.net, h.mem.K[j], x.cd, j, h.i) for j in x.S if j != h.i)
def freed(how):
    """Only party 1 binds the gated request, and party 2 never sees it. The opening of party 1 should stay shut."""
    def play(net):
        g = Group(net, bad=(5,), hosts={i: Telling(net) for i in range(1, 6)})
        c = g.commit(k := g.key(terms=GATED), S := b(1, 2, 5))
        mu, _, request = g.request(k, S, c, b"", b"approved")
        h, cd, key, ask = g.host[1], G("content", k.kid + mu + c.lab + request).read(64), g.host[5].mem.K[1], (k.by, k.at[1], c.name)
        h.approve(k.at[1], b"", b"approved")
        reply = h.reveal(*ask, request, b"", b"approved")
        if how == "gate": return any(opens(k, c, S, 1, xor(reply, gate)[:48]) for gate in (bytes(144), G("gate", key + cd + both(1, 5)).read(144)))
        guess = h.confirm(*ask)[:32] if how == "back" else bytes(32)
        if how == "told" and not h.disclose(*ask, bytes(64)): guess = (h.told(*ask) + bytes(32))[:32]
        return opens(k, c, S, 1, h.disclose(*ask, guess + confirm(net, key, cd, 5, 1)))
    return play


check("the hosts give the bytes of the vector file", vectors())
check("honest runs sign for the stock verifier", honest())
rows = [("3 of 5, places 4, 5 corrupt, sets of fewer than T", "at least T at reveal", single(few_moves, 3, 5, (4, 5)), False),
        ("7 of 10, places 4, 5, 7 to 10 corrupt, sets of fewer than T", "at least T at reveal", single(few_moves, 7, 10, SIX), True),
        ("7 of 10, the same places, one response of two honest ones", "masks", single(bare_moves, 7, 10, SIX), True),
        ("17 of 25, places 5 to 20 corrupt, one response of two honest ones", "masks", single(bare_moves, 17, 25, range(5, 21)), True),
        ("7 of 10, places 4, 5, 7 to 10 corrupt, two requests with one challenge", "masks read the request", split, True),
        ("the same move with the other part of the binding of the masks left out", "masks read the hash of the challenge", split, None),
        ("17 of 25, places 3 to 18 corrupt, two builds that steer apart", "masks read the hash of the challenge", steering, True)]
def one(play, seed, drop): out = play(n := Net(seed, drop)); return out, set(n.refused), n.met
done = iter(spread(one, [(play, s, drop) for _, rule, play, _ in rows for drop in ((rule,), ()) for s in range(2)]))
for text, rule, _, whole in rows:
    got, kept = ([next(done) for _ in range(2)] for _ in range(2))
    show = lambda side: "; ".join("%d sessions, s1 modulo %d right at %d of 1280, forgery %s" % (*o[:3], "yes" if o[3] else "no") for o, _, _ in side)
    why = ", ".join(sorted(set().union(*[r for _, r, _ in kept]))) or "nothing"
    check("%s | without: %s: %s | under all rules: %s | refused at %s" % (text, rule, show(got), show(kept), why),
          all((o[2] == 1280) == (whole is not None) and o[3] == bool(whole) and rule in m for o, _, m in got) and all(o[2] < 640 and not o[3] for o, _, _ in kept))
reach = spread(moduli, [(m, T, N) for T, N in ((3, 5), (7, 10)) for m in (few_moves, bare_moves, split_moves)])
for text, small, large, want in zip(("sets of fewer than T", "no masks", "two requests"), reach[:3], reach[3:], ((20, 49), (144, 75), (18, 68))):
    got = max(small), sum(d >= enough(10) for d in large)
    check("computed from the places, %s: the modulus is at most %d at 3 of 5, and covers s1 for %d of the 210 sets of corrupt places at 7 of 10" % (text, *got), got == want)
table([
    ("3 of 5, places 4, 5 corrupt: two challenges on one nonce give the share, and a forgery", "nonce taken at reveal", twice),
    ("limit, the same places: party 1 answers a challenge that was fixed before its Commit", ("its opening is read before Reveal", "no read"), chosen),
    ("limit, place 5 corrupt: the honest taker of three gifts refuses its next Reveal, and nobody is named", ("a false tag on one gift", "true tags"), late),
    ("gated, place 5 corrupt: an honest signer is named for a slot that place 5 changed", "a false slot names nobody", slot),
    ("gated, place 5 corrupt: an opening shows while another honest signer holds no request, from the reply to Reveal", "gates", freed("gate")),
    ("gated: the same on the slow path with no tag", "tags on the slow path", freed("none")),
    ("gated: the same with the own tag sent back", "confirmation names both places", freed("back")),
    ("gated: the same with the tags that a refusal shows", "a refusal shows no tag", freed("told")),
])
moves = [("Finish", ("finish",), 4), ("Take after crashes of parties 1 and 2", ("take",), 2), ("the slow path, after a false slot", ("slot", "slow"), 4)]
done = iter(spread(lambda how, drop: aside(Net(0, drop), how), [(how, drop) for _, how, _ in moves for drop in (["silence sets nobody aside"], [])]))
for text, _, first in moves:
    got, kept = next(done), next(done)
    show = lambda x: "%d honest parties out there, %d after new keys, signature %s" % (*x[:2], "yes" if x[2] else "no")
    check("3 of 5, place 5 corrupt, false tags for %s | without: silence sets nobody aside: %s | under all rules: %s" % (text, show(got), show(kept)), got == (first, 4, False) and kept == (0, 0, True))
moves = [("sends false responses", ("response",), TERMS, []), ("is silent at Reveal", ("silent",), TERMS, [5]), ("sends a false slot and false tags, gated", ("slot", "slow"), GATED, [1, 2]),
         ("sends a false slot alone, gated", ("slot",), GATED, None), ("is honest", (), TERMS, None), ("is honest, gated", (), GATED, None)]
for (text, _, _, quiet), (good, named, silent, units) in zip(moves, spread(burn, [m[1:3] for m in moves])):
    check("limit: place 5 %s | signatures %d of 30 | named %s | refusing or silent %s | units for a session at the lowest root of party 1: %.0f" % (text, good, named, silent, units),
          not named and silent == (quiet or []) and (good >= 27 if quiet is None else good == 0) and (units == 640) == bool(quiet))
for text, terms in (("plain", TERMS), ("gated", GATED)):
    good, named, silent, _ = burn(("opening",), terms)
    check("control, %s: place 5 sends a false opening in the clear | signatures %d of 30 | named %s" % (text, good, named), (good, named, silent) == (0, [5], []))
end()
