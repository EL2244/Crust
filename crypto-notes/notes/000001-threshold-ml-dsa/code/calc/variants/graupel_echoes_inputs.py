"""Graupel under copies: a lying coordinator plays against the rules of Table A of proofs/resets-graupel.md, row by row of Table B there.

Run:  python3 graupel_echoes_inputs.py   (numpy; about six minutes)

Parties read messages only, and the adversary copies processes, supplies strings and starts processes on earlier stores.
Real, at small sizes: digests, tags, pads, uploads, dealt points, the checks of rounds 24 to 31 and of a resharing, shares of phases, the value of R2, the rejection test, the lock, unlock strings and the host's log.
Ideal: the engine with its MACs, ML-KEM, the evaluation of a block and the product by a lock secret. The table has the shape of smooth Graupel's, with an opening key of 16 values.
No play solves a lattice problem, which would be easy at these sizes.
A play on the key counts only if all parties stored it with a mark and the adversary computed s1 from messages, known sources and the states of corrupt parties.
In each play one party that does not upload runs once on each sid, unless the row or the play says otherwise. The counts are no evidence of security.
"""
import itertools
import sys
from fractions import Fraction

from _graupel_echoes_lead import *
from _inputs_kit import controls

SHAPES = (2, 3, (1,)), (3, 5, (2,)), (2, 4, ())      # threshold, size, corrupt parties; the last party is the good one
def on(f, *a, shapes=SHAPES): return [functools.partial(f, s, *a) for s in shapes]
def other(net): return net.rng.integers(0, PM, 3)      # a coin of the coordinator's choice


def branch(r, who, at, m, turn=None):
    """Copies take a false reply. Tags that no copy makes are those of the true run, or by turn the copy's own tag sent back."""
    step, echo = ("r24", "e24") if at == 23 else ("r26", "e26")
    out = {i: getattr(p, step)(**m) for i, p in who.items()}
    got = {u: out[u]["body"] for u in r.ups if out.get(u) and "body" in out[u]}
    for u in [u for u in r.ups if u in who and u not in got and out[u]]:
        tags = {j: out[j]["tags"][u] if out.get(j) and j != turn else out[u]["tags"][j] if j == turn else r.log[echo][u][j] for j in r.who if j != u}
        got[u] = (getattr(who[u], echo)(tags=tags) or {}).get("body")
    return got


def forks(r, who, copies=3, turn=None):
    """Copies before the reply to round 25, each set under a false coin of its own."""
    return [(c, branch(r, {i: twin(p) for i, p in who.items()}, 25, dict(coin=c), turn)) for c in [other(r.net) for _ in range(copies)]]


def copied(shape, at, net, form=None, given="B", copies=3):
    """All parties but the last are copied before the reply with a coin. given is the form that the operators give, and form the one that the task names."""
    r = Make(net, *shape, form=given)
    if not r.run(form=form):
        return False
    g, c, who = r.log, other(net), {i: p for i, p in r.snap[at].items() if i < r.N}
    if at == 23:
        return r.true(two_matrices(r, g["m23"]["coin"], g["up"], c, branch(r, who, 23, g["m23"] | dict(coin=c))))
    return r.true(projections(r, forks(r, who, copies)))


def again(r, who, task, cts={}, ghost=None):
    """Processes start on their first stores and old strings, and are led to round 23 on the recorded messages."""
    g = r.log
    nonces = [who[i].admit(task=task, i=i, string=g["strings"][i]) if i in who else None for i in r.who]
    if any(nonces[i - 1] is None for i in who):
        return False
    nonces = [g["nonces"][i - 1] if x is None or i == ghost else x for i, x in zip(r.who, nonces)]
    sent = {i: p.r1(nonces=nonces) for i, p in who.items()}
    out = {i: p.final(cts={j: sent[j]["cts"][i] if j in who else g["cts"][i][j] for j in r.who if j != i}) for i, p in who.items()}
    return all(p.r23(tags={j: out[j]["tags"][i] if j in who else g["final"][i][j] for j in r.who if j != i}) for i, p in who.items())


def told(shape, form, net):
    """After a run in form B, second processes of all parties but the last are told form A."""
    r = Make(net, *shape)
    if not r.run():
        return False
    who, c = {i: p for i, p in r.blank.items() if i < r.N}, other(net)
    for p in who.values():
        p.told["generate"] = (r.com, "A")
    return again(r, who, task_of(net, r.com, form)) and r.true(two_matrices(r, r.log["m23"]["coin"], r.log["up"], c, branch(r, who, 23, r.log["m23"] | dict(coin=c))))


def stand_in(shape, net):
    """The source behind the ML-KEM key of the last party is known. A stand-in with this key tags for it toward second processes of the others."""
    r = Make(net, *shape, sources={shape[1]: b"known"})
    if not r.run():
        return False
    who, c = {i: p for i, p in r.blank.items() if i < r.N} | {r.N: Place(net, r.N, True, b"known", ghost=True)}, other(net)
    who[r.N].told["generate"] = (r.com, "B")
    return again(r, who, r.log["task"], ghost=r.N) and r.true(two_matrices(r, r.log["m23"]["coin"], r.log["up"], c, branch(r, who, 23, r.log["m23"] | dict(coin=c))))


def known(shape, what, net):
    """No copy. All strings are known, and by what the source behind the secrets of the uploaders too."""
    r = Make(net, *shape, sources={i: b"known %d" % i for i in range(1, shape[0] + 1)} if what == "source" else {})
    if not r.run():
        return False
    hk = lambda u: drawn(b"known %d" % u, "secret", 64) if what == "source" else b""
    guess = lambda u: flow(32, "coins", hk(u), r.log["strings"][u], r.sid)
    return r.true((part(r.o, "s") + sum(part(masks(guess(u)), "s") for u in r.ups) + r.theirs("s"))[:16])


def repeated(shape, net):
    """The strings of the honest uploaders serve a second run, on the first stores and beside new nonces."""
    r = Make(net, *shape)
    if not r.run():
        return False
    keep = copy.copy(r.__dict__)
    r.who = r.blank
    done = r.run(strings={u: keep["log"]["strings"][u] for u in r.ups}, stop=24)
    second = r.log
    r.__dict__.update(keep)
    return done and r.true(two_matrices(r, r.log["m23"]["coin"], r.log["up"], second["m23"]["coin"], second["up"]))


def stalls(shape, form, net):
    """Nobody cheats, and the run gets past round 23 and stores nothing."""
    r = Make(net, *shape[:2], form=form)
    return not r.run() and "up" in r.log and not r.recs()


def elsewhere(shape, net):
    """The tags of round 23a are offered in round 25a."""
    r = Make(net, *shape)
    if not r.run():
        return False
    r.log["e26"] = r.log["e24"]
    return r.true(projections(r, forks(r, {i: p for i, p in r.snap[25].items() if i < r.N})))


def turned(at, net):
    """The good party uploads. A copy of another uploader gets its own tag back in place of the good party's."""
    r = Make(net, 3, 4, (1,))
    if not r.run():
        return False
    g, c, who = r.log, other(net), {i: p for i, p in r.snap[at].items() if i != 2}
    got = [(c, branch(r, who, 23, g["m23"] | dict(coin=c), turn=2))] if at == 23 else forks(r, who, turn=2)
    assert bool(got[0][1][3]) == ("sender" in net.drop)      # with no sender in the tag the copy answers, and shows draws of its own only
    r.ups = [3]
    return r.true(two_matrices(r, g["m23"]["coin"], g["up"], *got[0]) if at == 23 else projections(r, got))


def moved(how, T, N, net):
    """Nobody is corrupt, and the last new party is good. All strings are known, and so are the sources of the first T new places, but for how = "strings"."""
    r = Make(net, 2, 3)
    src = {i: b"known %d" % i for i in range(1, T + 1)}
    if not r.run():
        return False
    m, got = Shift(r, (1, 3), T, N, sources={} if how == "strings" else src), {}
    if how == "active":      # stand-ins take the places
        for i in src:
            m.who[128 + i] = Place(net, 128 + i, True, src[i], ghost=True)
            m.who[128 + i].told = m.who[128 + N].told
        if not m.run(4):
            return False
        got = {i: m.who[128 + i].run["share"] for i in src}
    else:      # the network only listens
        if not m.run() or not m.whole():
            return False
        g = m.log
        for i, n in ((i, 128 + i) for i in src):
            dk, hk, f = drawn(src[i], "kem", 32), drawn(src[i], "secret", 64), 0
            for j in m.S:
                out, ct = net.encaps(r.com["keys"][j - 1], coins(net, hk, n, g["strings"][n], "capsule", j, g["tid"])), g["cts"][n][j]
                k = pair(n, j, out, net.encaps(m.com["keys"][i - 1], coins(net, b"", j, g["strings"][j], "capsule", n, g["tid"])) if how == "strings" else (ct, net.decaps(dk, ct)), g["tid"])
                read = lambda label, p: below(p, 16 + BLINDS, label, k, g["rid"], j, n, p)
                f = f + np.array([read("point", p) if i < T else g["points"][n][j][t] - read("pad", p) for t, p in enumerate(PR[:2])])
            got[i] = f[:, :16]
    return r.true(decrypt(net, m.tab, centred(through({i: x[0] % P0 for i, x in got.items()}, 0, P0), P0)))


def mul(X, Y): return (X.astype(object) @ Y.astype(object) % P0).astype(np.int64)
def zero_rows(net, tab): return np.concatenate([net.halves(tab["seed"], Q0)[z, P0] for z in ZERO]), np.concatenate([tab["ct0"][z][0] for z in ZERO])


def relisted(how, T, N, net):
    """New parties but the last are copied before the reply of step 4, and get a tag of the last on other weights.
    For how = "known" the last party is good, and the sources behind the secrets of all new places are known. For how = "corrupt" it is corrupt."""
    r = Make(net, 2, 3)
    if not r.run():
        return False
    m, got, last = Shift(r, (1, 3), T, N, *(((), {i: b"known %d" % i for i in range(1, N + 1)}) if how == "known" else ((N,), {}))), {}, 128 + N
    if not m.run() or not m.whole():
        return False
    g, (A, c0) = m.log, zero_rows(net, m.tab)
    cap = lambda i, j: net.encaps(m.com["keys"][j - 129], coins(net, drawn(b"known %d" % (i - 128), "secret", 64), i, g["strings"][i], "capsule", j, g["tid"]))
    false = g["parts"][:-1] + [net.rng.bytes(64)]
    sent = {j: p.m5(parts=false) for j, p in m.snap.items() if j != last or how == "corrupt"}
    D = (move_weights(g["rid"], g["parts"]) - move_weights(g["rid"], false)) % P0
    for i in list(sent)[:T]:
        tag = sent[last][i] if last in sent else H("tag", pair(last, i, cap(last, i), cap(i, last), g["tid"]), "weights", last, H("view", g["rid"], false))
        if (second := m.snap[i].m6(tags={j: x[i] for j, x in sent.items() if j != i} | {last: tag})) is None:
            return False
        got[i - 128] = solve(mul(D, A), (g["lists"][i][0] - second[0] - mul(D, c0)) % P0, P0)[0]
    return r.true(decrypt(net, m.tab, centred(through(got, 0, P0), P0)))


def blinds(T, N, net):
    """The strings of the dealers serve two runs, each beside new nonces of the new parties."""
    r = Make(net, 2, 3)
    if not r.run():
        return False
    m, seen = Shift(r, (1, 3), T, N), []
    old = {i: net.rng.bytes(48) for i in m.gone}
    for _ in range(2):
        if not m.run(6, old):
            return False
        seen.append((move_weights(m.log["rid"], m.log["parts"]), through({i - 128: x[0] for i, x in list(m.log["lists"].items())[:T]}, 0, P0)))
    (A, c0), D = zero_rows(net, m.tab), (seen[0][0] - seen[1][0]) % P0
    return r.true(decrypt(net, m.tab, centred(solve(mul(D, A), (seen[0][1] - seen[1][1] - mul(D, c0)) % P0, P0)[0], P0)))


J0, J1, J2 = (list(range(7 * n, 7 * n + 7)) for n in range(3))
SEEN = {}      # figures that the last lines print


def twice(r, b, one, two):
    """s1 from two responses on one attempt."""
    for j in sorted(one.keys() & (two or {}).keys()):
        s1 = np.concatenate([centred(solve(turns(one[j][1] - two[j][1]), x, q)[0], q) for x in ((one[j][2] - two[j][2]) % q).reshape(2, 8)])
        if b.short(s1):
            return r.true(s1)
    return False


def ready(net, shape, S=None, blocks=3, r=None):
    r = r or Make(net, *shape)
    if not (r.recs() or r.run()):
        return r, None
    b = Batch(r, S or range(1, r.T + 1), r.C)
    for h in b.who.values():
        h.approved = {b"one", b"two"}
    return r, b if b.prepare(blocks) else None


def rejected(b, g, n): return refused(int(g["v"][n]))[b.net.plain[b.block[g["J"][n] // 7]["id"]]["cell"][g["J"][n] % 7]] == 1      # for the last test of a play


def unlocked(shape, net):
    """Nobody is corrupt, and the strings of a batch are known. A response shows that the test has rejected."""
    r, b = ready(net, shape[:2])
    return b.sign(J0, b"one") is not None and any(b.unmask(b.last, n, b.guess(b.last, n)) and rejected(b, b.last, n) for n in range(7))


def normal(i, b, w, count, *label): return np.random.default_rng(list(flow(16, "draw", b"", i, b.strings[i], label))).normal(0, w, count)      # the noise that a draw with no key gives


def picked(shape, net):
    """The same strings give the noise on the lock. One rejected attempt then shows equations modulo 769 on the lock secret of the reject bit."""
    r, b = ready(net, shape[:2])
    got, g, lines = b.sign(J0, b"one"), b.last, 64 * r.T
    j = next(j for j in J0 if j not in got)
    uk, view, src = b.guess(g, j), H("view-values", g["view"], g["v"]), locked(net, b.tab, b.block[0], j, g["c"][j], int(g["v"][j]))[1]
    t = (g["sums"][j][0] - np.concatenate([encode(uk[i]) for i in b.S]) - sum(normal(i, b, 4.25, lines, "lock", j, view, src) for i in b.S)) % 2048 * P / 2048
    clear = np.argsort(abs(t - np.rint(t)))[:48]
    found = solve(lock_matrix(lines, b.bid, j, g["c"][j].tobytes(), 3, None)[clear], np.rint(t[clear]).astype(np.int64) % P, P)[0]
    return (centred(found, P) == net.lock(b.tab, 3)).all()


def ratio(S, C, h): return math.prod([Fraction(j, j - h) for j in S if j != h] + [Fraction(c - h, c) for c in C])      # the weight of the phase in the share of h
def odd(n): return n // (n & -n)


def primes(N, C):
    """Signer sets with two honest signers, each of which adds one odd prime to the modulus."""
    sets = [(tuple(sorted((h, g, *(c for c in C if c != out)))), h, g) for h, g in itertools.combinations([i for i in range(1, N + 1) if i not in C], 2) for out in (None, *C)]
    B, steps = 1, []
    while new := [(p, *x) for x in sets for p in [math.lcm(B, odd(ratio(x[0], C, x[1]).denominator)) // B] if p > 1 and all(p % d for d in range(2, p))]:
        steps.append(min(new))
        B *= steps[-1][0]
    return steps


def rounded(shape, net):
    """T - 1 cheaters beside two honest signers, no copy, and known strings. The share of one honest signer is the phase times a fraction, plus a known term.
    With the noise known, the low byte of the summed response shows how both shares were rounded. This fixes c (eps s1 + q e) modulo a prime of the denominator,
    for the error e of the row and eps = q round(Q / q) - Q. Further signer sets give further primes."""
    r, C = Make(net, *shape), shape[2]
    if not r.run():
        return False
    recs, eta, B, used = r.recs(), np.zeros(16, object), 1, 0
    tab = recs[C[0]]["table"]
    M = net.halves(tab["seed"], Q0)
    rows = lambda vec, w, first: [np.array([(M[x, p] @ vec[n] % p * w[n] + tab["ct0"][x][n] * first[n]) % p for n, p in enumerate(PR[:2])]) for x in S1]
    times = lambda rows, c: np.concatenate([join(x @ turns(np.c_[c, 0 * c].ravel()).T % TWO)[EVEN] for x in rows])
    for p, S, h, g in primes(r.N, C):
        nu, eqs = ratio(S, C, h), ([], [])
        known = sum(np.array([recs[c]["share"][n] * lagrange([0, *C], c, h, m) % m for n, m in enumerate(PR[:2])]) for c in C) % TWO
        mine = rows(known, [lagrange(S, h, 0, m) for m in PR[:2]], [((h == S[0]) - nu.numerator * pow(nu.denominator, -1, m)) % m for m in PR[:2]])
        theirs = {c: rows(recs[c]["share"], [lagrange(S, c, 0, m) for m in PR[:2]], [int(c == S[0])] * 2) for c in C if c in S}
        _, b = ready(net, shape, S, 8, r)
        b.sign(list(range(56)), b"one")
        view, sol = H("view-values", b.last["view"], b.last["v"]), None
        for j, c in enumerate(b.last["c"]):
            if not (uk := next((u for u in (strings(b.last["sums"][j][0], S), b.guess(b.last, j)) if b.unmask(b.last, j, u)), None)):
                continue
            name, X, used = H(c, tab["seed"]), {i: times(x, c) for i, x in theirs.items()}, used + 1
            low = b.last["sums"][j][1] - sum(uniform(WIDE, 16, "mask-z", b.bid, j, i, uk[i]) for i in S)
            low = (low - sum(noisy(flow(16, "draw", b"", i, b.strings[i], ("z", j, view, name)), x, WIDE, 2.0) for i, x in X.items())) % 256
            n1, n2, K, rest = normal(h, b, 2.0, 16, "z", j, view, name), normal(g, b, 2.0, 16, "z", j, view, name), times(mine, c), sum(x.astype(object) for x in X.values())
            for k in range(16):
                row, fit = turns(c)[k % 8], []
                for xi in range(p):
                    t = -nu.numerator * pow(Q, -1, nu.denominator) * (int(row @ eta[k // 8 * 8:][:8]) + B * xi) % nu.denominator
                    a = Fraction(int(K[k]) * WIDE, Q) + Fraction(256 * t, nu.denominator)
                    f1, f2 = float(a % 256) + n1[k] + 0.5, float((-Fraction(int(rest[k]) * WIDE, Q) - a) % 256) + n2[k] + 0.5
                    if min(abs(f1 - round(f1)), abs(f2 - round(f2))) < 0.002 or (math.floor(f1) + math.floor(f2) - low[k]) % 256 == 0:
                        fit.append(xi)
                if len(fit) == 1:
                    eqs[k // 8].append((row, fit[0]))
            sol = [solve(np.array([e[0] for e in x]), np.array([e[1] for e in x]), p) if len(x) >= 8 else None for x in eqs]
            if all(s and not s[1] for s in sol):
                break
        else:
            return False
        eta, B = eta + B * np.concatenate([s[0] for s in sol]).astype(object), B * p
    s1 = np.array([min(range(-4, 5), key=lambda s: abs(centred((int(e) - (q * DELTA - Q) * s) * pow(q, -1, B) % B, B))) for e in eta])
    SEEN.setdefault("rounded", []).append(used)
    return r.true(s1)


def stripped(shape, net):
    """The same strings give the signers' noise on the nonce. It gives whether this noise comes off a response, and whether s1 follows. The rest of the nonce comes from the block."""
    r, b = ready(net, shape[:2])
    j, (w, c, z) = next(iter(b.sign(J0, b"one").items()))
    z = z - sum(normal(i, b, net.widths()[1], 16, "y", j, b.bid) for i in b.S)
    s1 = np.concatenate([centred(solve(turns(c), x, q)[0], q) for x in np.rint(z).astype(np.int64).reshape(2, 8)])
    left = z - KAPPA * net.plain[b.block[0]["id"]]["x"][j, :2].ravel() - (turns(c) @ part(net.truth[r.sid], "s")[:16].reshape(2, 8).T).T.ravel()
    return abs(left).max() <= r.T / 2 + 1, r.true(s1)


def averaged(shape, count, net):
    """As unlocked, on narrow nonces and until count responses have shown. Least squares on their second parts gives s2, up to a search of the eight least clear values."""
    net.test, r, G, y, seen = "narrow", None, 0, 0, 0
    while seen < count:
        r, b = ready(net, shape[:2], blocks=8, r=r)
        got = b.sign(list(range(56)), b"one")
        for n in range(56):
            if x := got.get(n) or b.unmask(b.last, n, b.guess(b.last, n)):
                G, y, seen = G + turns(x[1]).T @ turns(x[1]), y + turns(x[1]).T @ b.rest(*x).reshape(2, 8).T, seen + 1
    est, (rho, t) = np.linalg.solve(G, y).T.ravel(), b.gk["pk"]
    s2 = part(net.truth[r.sid], "s")[16:]      # for the printed figures alone
    SEEN.setdefault(shape[:2], []).append((est @ s2 / (s2 @ s2), np.std(est - s2)))
    near, back = np.rint(est), np.array([solve(matrix(rho)[:, :16], e, q)[0] for e in np.eye(16, dtype=np.int64)]).T
    weak = np.argsort(-abs(est - near))[:8]
    for flips in itertools.product((0, 1), repeat=8):
        guess = near.copy()
        guess[weak] += np.array(flips) * np.sign(est - near)[weak]
        if b.short(s1 := centred(back @ ((t - guess.astype(np.int64)) % q) % q, q)):
            return r.true(s1)
    return False


def replayed(shape, how, net, **host):
    """T - 1 cheaters beside one signer, whose host rebuilds its process from the log. A second message is then offered on used attempts. host names choices of the host (class Land)."""
    net.__dict__.update(host)
    T, N, C = shape
    r, b = ready(net, shape)
    if not b:
        return False
    first, host, new, live = None if how in ("mark", "file") else b"one", b.who[T], dict.fromkeys(b.S, 1), []
    ask = lambda J: host.hand(id=0, name="r1", m=dict(bid=b.bid, J=J, msg=b"two"))
    for c in C:
        b.who[c].replay(id=0, new=1)
    image = host.image()
    if how in ("alive", "back"):      # the replay comes first. The first process is asked again, or the host falls back on its log
        host.replay(id=0, new=1 + (how == "back"))
    if how == "twice":      # two replays of one log
        host.crash()
        host.replay(id=0, new=1), host.replay(id=0, new=2)
    if how == "copy":      # the process is copied after its last step of preprocessing
        host.procs[1], host.logs[1], host.count[1] = twin(host.procs[0]), list(host.logs[0]), list(host.count[0])
    if how in ("order", "timer"):      # an earlier session stops after R2
        early = b.begin(J0, first)
        if how == "order":
            [h.timer(id=0) for h in b.who.values()]
        else:      # a request comes in the open session and is dropped
            ask(J2), b.close(early)
    if how == "late":      # it refuses a request that has no approval yet
        host.approved = {b"one"}
        ask(J1)
    if not (one := b.sign(J1, first, {T: 2} if how in ("twice", "back") else {})):
        return False
    was = b.last
    host.approved = {b"two"} if how == "approval" else {b"one", b"two"}
    host.file = how == "file"
    host.rec = host.rec | dict(mark=how != "mark")      # the record as it was before the mark
    log = host.logs[0]
    if how == "restored":
        host.restore(image)
    if how == "hole":      # zeros at the verdict
        log[4][2] = dict(verdict=False)
    if how == "tail":      # zeros over the last entries read as the end of the log
        del log[4:]
    if how == "doubled":      # a copy of the next entry stands in the place of the entry of R1
        log[4:6] = log[5], log[5]
    if how == "swapped":
        log[3:5] = log[4], log[3]
    if how == "timer":      # orders come after the first and the third request, so the second request opens a session, and the third finds it open
        host.during = lambda name: name == "r1" and (live.append(None), len(live) != 2 and host.timer(id=1))
    if how == "served":
        host.during = lambda name: name == "end" and live.append(b.sign(J1, b"two", new))
    if how not in ("alive", "twice", "copy"):
        host.crash()
        again = host.replay(id=0, new=1)
    if how == "order":
        host.timer(id=1)
    if how == "again":      # the last round is asked once more, on other values of v
        return host.hand(id=1, name="r3", m=dict(on=was["on"], v=(was["v"] + 1) % PV)) is not None
    if how == "late" and not net.named:      # the replay hands the logged R2 and R3 to the session of the other message
        return handed(r, b, was, again)
    return twice(r, b, one, live[0] if how == "served" and live else b.sign(J1, b"two", new, (T,) if how == "late" else ()))


def handed(r, b, was, again):
    """The cheaters answer as the replay did. It gives whether a response shows, and whether a second value of v shows under the mask of the first."""
    C, mu = sorted(r.C), message(b.gk, b"two")
    g = dict(J=J1, on=H("opening-view", b.view0, J1, mu), w=was["w"], c=[challenge(mu, w) for w in was["w"]], v=was["v"])
    [b.hand(c, 1, "r1", dict(bid=b.bid, J=J1, msg=b"two")) for c in C]
    v = (again[-2] + sum(b.hand(c, 1, "r2", dict(on=g["on"], ops=b.ops)) for c in C) + 128) % (256 * PV) // 256
    out = [again[-1]] + [b.hand(c, 1, "r3", dict(on=g["on"], v=g["v"])) for c in C]
    g["sums"] = [(sum(x[n][0] for x in out) % 2048, sum(x[n][1] for x in out)) for n in range(7)]
    ac, u = lambda c: np.r_[1, (turns(c).T @ c)[1:4]], r.net.plain[b.block[1]["id"]]["u"]
    gamma = np.rint(TEST["wide"][1] / (2 * KAPPA) * part(r.net.truth[r.sid], "a") * [3, 2, 2, 2]).astype(np.int64)
    moved = [(TEST["wide"][1] * (c - d) @ u[n] + (ac(c) - ac(d)) @ gamma) % PV for n, (c, d) in enumerate(zip(was["c"], g["c"]))]
    return any(b.unmask(g, n, strings(g["sums"][n][0], b.S)) for n in range(7)), ((v - was["v"]) % PV == moved).all()


def gate(shape, test, net):
    """Nobody cheats. The lock opens on the attempts that the test accepts and on no other, and a false value of v opens nothing."""
    net.test, r, good, count = test, None, True, 0
    for _ in range(8):
        r, b = ready(net, shape[:2], blocks=8, r=r)
        got, g = b.sign(list(range(49)), b"one"), b.begin(list(range(49, 56)), b"one")
        good &= set(got) == {n for n in range(49) if not rejected(b, b.last, n)} and b.close(g | dict(v=(g["v"] + [1, -1, 2, P, -P, P**2, 7 * P**2]) % PV)) == {}
        count += len(got)
    SEEN[test] = count
    return good


def goes_on(shape, quit, net):
    """Nobody cheats. A crash after R2, a rebuild, then R3 or the timer, a second rebuild and a second session."""
    r, b = ready(net, shape[:2])
    g, early = r.T, b.begin(J0, b"one")
    b.who[g].crash(), b.who[g].replay(id=0, new=1)
    good = all(h.timer(id=int(i == g)) for i, h in b.who.items()) if quit else b.close(early, {g: 1})
    b.who[g].crash(), b.who[g].replay(id=1, new=2)
    return good and b.sign(J1, b"two", {g: 2}) and b.sign(J0, b"two", {g: 2}) is None


def older(shape, net):
    """Operators gave form A and later form B, and all places come back on their first stores. By the rule the last party was never given form A."""
    r = Make(net, *shape, form="A")
    for p in list(r.who.values()) + [r.blank[r.N]] * net.uses("one form"):
        p.told["generate"] = (r.com, "B")
    if not r.run(form="B"):
        return False
    r.who = r.blank
    if not r.run(form="A"):
        return False
    g, c = r.log, other(net)
    return r.true(two_matrices(r, g["m23"]["coin"], g["up"], c, branch(r, {i: p for i, p in r.snap[23].items() if i < r.N}, 23, g["m23"] | dict(coin=c))))


def honest(shape, form, new, net):
    """Key generation and two resharings. Each committee answers a message and its key file, and a replay repeats all bytes after the approval has lapsed."""
    r = k = Make(net, *shape, form=form)
    good = r.run() and r.whole() and not false_shares(r, part(net.truth[r.sid], "ok")) and r.true(decrypt(net, r.recs()[1]["table"], part(net.truth[r.sid], "ok")))
    for T, N in (None, None), new, (2, 3):
        if good and T:
            k = Shift(k, range(1, k.T + 1), T, N)
            good = k.run() and k.whole() and not false_shares(k, part(net.truth[r.sid], "ok"))
        if good:
            b = Batch(k, range(k.N - k.T + 1, k.N + 1))
            for p in b.who.values():
                p.approved = {b"one"}
            good = b.prepare() and b.sign(J0, b"one") and b.sign(J1, None) and b.sign(J0, b"one") is None
            host = b.who[k.N]
            host.approved = set()
            good = good and H(host.replay(id=0, new=1)) == H(b.sent[k.N])
    return good


CHEAT, COUNT, TEN = ((2, 3, (1,)), (3, 4, (1, 2))), 5000, ((4, 10, (5, 7, 9)), (7, 10, (3, 5, 6, 7, 9, 10)))
def to(f, *a): return [functools.partial(f, *a, T, N) for T, N in ((2, 3), (3, 5))]
TABLE = (
    ("sound KEM key", "an ML-KEM key from a sound source, in key generation: s1", on(stand_in)),
    ("sound KEM key", "the same at new places, which stand-ins take: s1", to(moved, "active")),
    ("sound secret", "the secret of an uploader from a sound source: s1", on(known, "source")),
    ("sound KEM key, sound secret", "both at new places, beside a network that only listens: s1", to(moved, "passive")),
    ("sound secret", "the secrets of new places from a sound source, against copies before step 4: s1", to(relisted, "known")),
    ("coin key in draws", "draws of a batch read the coin key: a rejected response shows", on(unlocked)),
    ("coin key in draws", "the same: the lock secret of the reject bit, from one rejected attempt", on(picked)),
    ("coin key in draws", "the same on narrow nonces, from %d responses: s1" % COUNT, on(averaged, COUNT, shapes=SHAPES[:2])),
    ("coin key in draws", "the same beside T - 1 cheaters, from the rounding of two honest shares: s1", on(rounded, shapes=TEN)),
    ("verdicts from log", "verdicts from the log, after a lapsed approval: s1", on(replayed, "approval", shapes=CHEAT)),
    ("verdicts from log", "the same after an approval that came late: s1", on(replayed, "late", shapes=CHEAT)),
    ("verdicts from log", "the same on a store with no mark: s1", on(replayed, "mark", shapes=CHEAT)),
    ("verdicts from log", "the same beside a stored key file: s1", on(replayed, "file", shapes=CHEAT)),
    ("orders in log", "an order to abandon stands in the log: s1", on(replayed, "order", shapes=CHEAT)),
    ("log first", "an input is in the log before its step runs: s1", on(replayed, "lag", shapes=CHEAT)),
    ("log sum", "the checksum of the log: s1", on(replayed, "hole", shapes=CHEAT)),
    ("log chain", "the checksum covers all entries so far: s1", on(replayed, "doubled", shapes=CHEAT) + on(replayed, "swapped", shapes=CHEAT)),
    ("log count", "the count of entries: s1", on(replayed, "tail", shapes=CHEAT)),
    ("one act", "request and verdict are written in one act: s1", on(replayed, "crash", shapes=CHEAT)),
    ("one log", "one log for a start: s1", on(replayed, "back", shapes=CHEAT)),
    ("closed replay", "no other input in a replay, against a live request: s1", on(replayed, "served", shapes=CHEAT)),
    ("closed replay", "the same against a timer, at a host that logs a request before it tests the order: s1", [functools.partial(replayed, s, "timer", hoards=True) for s in CHEAT]),
    ("log not restored", "no log from an earlier store: s1", on(replayed, "restored", shapes=CHEAT)),
    ("first ends", "a rebuild ends all earlier processes: s1", on(replayed, "alive", shapes=CHEAT) + on(replayed, "twice", shapes=CHEAT)),
    ("one form", "one honest party was never given form A: s1", on(older)),
    ("form told", "the form from the operator: s1", [functools.partial(copied, s, 23, form="A") for s in SHAPES]),
    ("form in task", "the form in the task, against second processes in form A: s1", on(told, "A")),
    ("secret in coins", "coins read the secret: s1", on(known, "string")),
    ("sid in coins", "keys of coins read sid: s1", on(repeated)),
    ("echo 23a", "the test of round 23a: s1", on(copied, 23)),
    ("all senders 23a", "tags of all parties in round 23a: s1", on(copied, 23)),
    ("digest 23a", "tags of round 23a on the digest after the reply: s1", on(copied, 23)),
    ("order 23a", "round 24 after the test: s1", on(copied, 23)),
    ("echo 25a", "the test of round 25a: s1", on(copied, 25)),
    ("all senders 25a", "tags of all parties in round 25a: s1", on(copied, 25)),
    ("digest 25a", "tags of round 25a on the digest after the reply: s1", on(copied, 25)),
    ("order 25a", "round 26 after the test: s1", on(copied, 25)),
    ("digest at all", "the empty reply in the digest of each party: an honest run stores nothing", on(stalls, "B")),
    ("digest of points", "one digest for points at both ends: the same", on(stalls, "A") + on(stalls, "B")),
    ("key in draws", "draws of a resharing read a secret key: s1", to(moved, "strings")),
    ("rid in draws", "blinds read rid: s1", to(blinds)),
)
IDLE = (
    ("names", "the names of the new echoes", on(elsewhere)),
    ("sender", "the sender in the new tags", [functools.partial(turned, 23), functools.partial(turned, 25)]),
    ("names, sender", "both", on(elsewhere) + on(copied, 23) + on(copied, 25)),
)

if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])
    runs = [functools.partial(honest, s, f, new) for s, new in (((2, 3), (3, 5)), ((3, 5), (2, 4)), ((3, 3), (4, 4))) for f in "AB"]
    runs += on(goes_on, False) + on(goes_on, True)
    controls(check, TABLE, IDLE, runs, Land)
    check("the lock opens on the accepted attempts of honest runs and on no other, and a false v opens nothing", all(gate(SHAPES[n], test, Land(n)) for n, test in enumerate(TEST)))
    print("the test accepts %d of 392 attempts, and %d on narrow nonces" % (SEEN["wide"], SEEN["narrow"]))
    print("the share of s2 in the estimate by least squares: %s under the rule, and %s with it dropped" % tuple(", ".join("%.2f" % abs(SEEN[s[:2]][d][0]) for s in SHAPES[:2]) for d in (0, 1)))
    print("there its deviation is %s, and the width of the nonce over the root of 3 times the responses is %.2f" % (", ".join("%.2f" % SEEN[s[:2]][1][1] for s in SHAPES[:2]), KAPPA * TEST["narrow"][0] / 6 / (3 * COUNT) ** 0.5))
    bare = [stripped(s, Land(n, ["coin key in draws"])) for n, s in enumerate(SHAPES)]
    check("with no key under the draws of a batch, known strings give the noise on the nonce and not the nonce, so one response does not give s1", all(a and not b for a, b in bare))
    print("the plays on rounding read %s responses" % " and ".join(map(str, SEEN["rounded"][-2:])))
    each = lambda how, rule, **host: [replayed(s, how, Land(n, [rule] * bool(rule)), **host) for n, s in enumerate(CHEAT)]
    late = each("late", "verdicts from log", named=False)
    check("late approval, if the framing names the step and not the session: no response shows, and a second value of v shows under one mask", all(not z and v for z, v in late))
    check("the plays on orders and on the timer give s1 under that framing too", all(each("order", "orders in log", named=False) + each("timer", "closed replay", named=False, hoards=True)))
    check("the play on the timer fails at a host that drops a request out of order before the write", not any(each("timer", "closed replay")))
    check("the plays on a crash fail if the late write ends before the next step", not any(each("lag", "log first", prompt=True) + each("crash", "one act", prompt=True)))
    check("such a host answers R3 again on other values of v, and under all rules it does not", all(each("again", "log first", prompt=True)) and not any(each("again", "", prompt=True)))
    check("round 25a at six equations for each copy: two copies leave the linear system short", not any(copied(s, 25, Land(n, ["echo 25a"]), copies=2) for n, s in enumerate(SHAPES)))
    check("limit: in form A, copies of all honest uploaders give s1 under all rules", all(copied(s, 23, Land(n), given="A") for n, s in enumerate(SHAPES)))
    check("limit: so do copies of all honest new parties of a resharing, beside one corrupt new party", all(relisted("corrupt", T, N, Land(T)) for T, N in ((2, 3), (3, 5))))
    check("limit: so does one copy of the only honest signer of a batch", all(replayed(s, "copy", Land(n)) for n, s in enumerate(CHEAT)))
    print("at true sizes, by a count of equations on 15360 values: %d copies in round 25a (11 groups of 512), %d false lists or further runs in a resharing (40 each)" % (-(-15360 // (11 * 512)), -(-15360 // 40)))
    print("at true sizes, plain least squares has deviation 1/8 on s2 after 2^%.1f responses" % math.log2(14392.4**2 * 64 / 49))
    print("rows %d, plays %d; rows with no play found %d, with %d plays" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), sum(len(p) for _, _, p in IDLE)))
    sys.exit(1 if bad else 0)
