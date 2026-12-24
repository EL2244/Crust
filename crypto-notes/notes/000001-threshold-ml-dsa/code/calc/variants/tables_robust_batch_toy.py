"""Batches of robust Frazil for large groups (proofs/tables-large-robust.md, sections 1 and 2) on real dealings from subkeys of pair keys.

Run:  python3 tables_robust_batch_toy.py   (about two minutes on two cores)

Real: dealing, places, both checks, MACs, locks, audit, replay, and the gate on ML-DSA-87. Ideal or small: pair keys and the key come from a seed, bytes that the text draws fresh are constants, an attempt holds x, mu and r only, and Commit is a small model.
A holder takes any run, so it tests neither the dealer nor the names that it has stored, and open tests its memory only.
1. Honest batches on sets of holders. 2. Each kind of lie ends in a name. 3. Random plays. 4. Moves of a lying coordinator, under all rules and with one dropped.
"""
import os
import sys

os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
from collections import Counter
from multiprocessing import Pool

from _robust_batch import *

bad, SETS = [], dict(a=(4, 1, range(4)), b=(4, 1, (0, 1, 3)), c=(7, 2, range(7)), d=(7, 2, (0, 1, 2, 4, 5, 6)), e=(7, 2, (0, 2, 3, 5, 6)), f=(10, 3, range(10)), g=(13, 4, range(13)), h=(13, 4, range(1, 12)))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def bend(x, rng):
    """One place of a message is changed."""
    x = x.copy()
    if x.size:
        at = tuple(int(rng.integers(n)) for n in x.shape)
        x[at] = x[at] ^ 1 if x.dtype == np.uint8 else x[at] + 1 + 2 * int(rng.integers(9))
    return x


def outcome(s, x):
    """'ready' with true outputs, a name or a late party among the cheaters, or a fault of the design."""
    if x is None:
        return "ready" if s.true() else "FALSE OUTPUT"
    cheats, pairs = [s.who[j] for j in s.cheats], [p for p in s.com.keys.shown if not set(p) & {s.who[j] for j in s.cheats}]
    return "KEY OF AN HONEST PAIR" if pairs else x.how + ": " + x.why if x.who and set(x.who) <= set(cheats) else "NOBODY" if not x.who else "HONEST PARTY " + x.how


def marked(s, j, step, key):
    """A cheater signs the mark of a false key."""
    K, (_, label, other) = s.com.keys, step
    m = K.mark(s.who[j], other, label, key)
    return m, K.sign(s.who[j], other, label, m)


class Unaudited(Robust):
    """Cheaters deal on false keys only the words that no audit shows."""

    def deal(s, r, name, G, p, n, label, shift=0):
        false, s.false = s.false, s.false if label in ("r", "beta 2", "mu 2") else {}
        out = super().deal(r, name, G, p, n, label, shift)
        s.false = false
        return out


def play(job):
    """kind: the first word of the messages in which the cheaters lie. after: what they do in the disputes that follow."""
    where, seed, kind, after, count, drop = job
    N, f, who = SETS[where]
    rng, M = np.random.default_rng(seed), len(who)
    cheats = sorted(rng.permutation(M)[:min(abs(count), f - (N - M))].tolist())      # holders that are left out are faulty too
    if count < 0:      # a cheater whose words are all used and who sits on the panel
        one = M - 1 if kind[:4] == "list" else seed % M if kind == "points of e" else 1
        cheats = sorted([one] + [j for j in rng.permutation(M).tolist() if j != one][:len(cheats) - 1])
    state, junk, first = dict(left=len(cheats), skip=int(rng.integers(3))), H("junk", seed), lambda n: n if isinstance(n, str) else n[0]
    false, before = {}, None

    def lie(name, j, x, s):
        if j not in cheats:
            return x
        word = first(name)
        if word == "opens":
            x = [s.true_key(j, l, name[1]) for l in range(M)] if after in ("true keys", "act on keys") else x
            return None if after == "no keys" else [junk if l == (j + 1) % M and after in ("false key", "false mark", "no gate") else k for l, k in enumerate(x)]
        if word == "claim":
            return None if after == "no mark" else marked(s, j, name, false.get((j, s.who.index(name[2]), name[1][0]), junk)) if after in ("false mark", "no gate", "own mark") else x
        if word == "gate":
            return None if after == "no gate" else junk if after == "false mark" else x
        if word == "shows macs":
            return None if after == "no keys" else [junk] * M if after in ("false key", "false mark", "no gate") else x
        if kind.startswith("own string") and name in ("notes", ("lock", 1), ("lock", 2)):      # a note and a first string of its own making, and then the second string of the code or one that fits
            two = H("own", seed, j)
            one = H("lock", s.rid, j, 2, two)
            return np.frombuffer(H("lock", s.rid, j, 1, one) if name == "notes" else one if name[1] == 1 else two, np.uint8) if name != ("lock", 2) or kind == "own strings" else x
        if word == kind.split(":")[0] and (":" not in kind or kind.split(":")[1] in repr(name)) and x.size and state["left"] and (word != "macs" or x.any()):
            if word in ("values", "e_u", "points of e") and not x.any():
                return x
            state["skip"] -= 1
            if state["skip"] < 0 or word not in ("kept", "values", "square", "bits", "level"):
                state["left"] -= 1
                if word == "macs":
                    x = x.copy(); x[(j + 1) % M, 0] ^= 1
                    return x
                if word == "list" and after != "silent":
                    x = x.copy(); x[:, rng.integers(x.shape[1])] += 1
                    return x
                return None if after == "silent" else x * 0 + 1 if word == "complains" else bend(x, rng)
        return x

    part = kind[-1]
    if kind.startswith("key toward"):      # a cheater deals and pads on a false subkey toward an honest party
        v = next(l for l in range(M) if l not in cheats)
        false[cheats[0], v, part] = junk
    if kind.startswith("term"):
        for a in range(3):
            false[cheats[0], next(l for l in range(M) if l not in cheats), "term", a] = junk
    if kind.startswith("no key"):      # cheaters deal on streams that their opened keys do not give, and later act on these keys
        false.update({(a, b, "a" if kind == "no key, a" else "x"): junk for a in cheats for b in cheats})

        def before(s):
            if kind == "no key, a":
                s.a[:, cheats] = stand_in(s, cheats)[:, cheats]
                return
            t = learn(s, "x", cheats)
            t.program(False)
            if kind == "no key, audit":
                for a in s.K[0]:
                    s.x[a][:, cheats], s.mu[a][:, cheats] = t.x[a][:, cheats], t.mu[a][:, cheats]
            else:
                s.beta2[:, cheats], s.mu2[:, cheats], s.r[:, :, cheats] = t.beta2[:, cheats], t.mu2[:, cheats], t.r[:, :, cheats]
            s.false = {}
    s = (Unaudited if kind == "no key, run" else Robust)(Committee(N, f, seed, drop), who, seed, 2, None, cheats, lie, false)
    return outcome(s, s.prepare(before))


def learn(s, part, known, lasting=None):
    """The coordinator's copy of a batch, on the subkeys of this part that these parties know. Other keys are junk."""
    K, junk = s.com.keys, H("unknown")
    key = lambda j, l, p: s.true_key(j, l, p) if p in part and (j in known or l in known and l != j) else junk
    if lasting is not None:
        key = lambda j, l, p: K.derive(lasting[j, l], s.who[j], s.who[l], s.label(p)) if lasting.get((j, l)) else junk
    t = Robust(s.com, s.who, s.seed, s.A, s.k, replay=(s, [{p: [key(j, l, p) for l in range(s.M)] for p in "ax"} for j in range(s.M)]))
    t.quiet = True
    return t


# ---- moves of a lying coordinator, among seven with holders 0 and 1 corrupt
C, HON = [0, 1], [2, 3, 4, 5, 6]


class Bent(Robust):
    """The last lists may be bent party by party, under MACs from subkeys that the coordinator was shown."""

    def last(s, mu, e, name):
        if name not in s.move:
            return super().last(mu, e, name)
        step, K, shown = "macs of " + name, s.com.keys, s.move[name](s)
        for v in HON:
            seen = {r: mm(np.c_[-e[r] % RINGS[r].mod, x[:, 0], x[:, v]], s.G(r).through(1, (0, v)), RINGS[r].mod).reshape(x.shape) for r, x in mu.items()}
            words = lambda j: H(*[x[:, j] for x in seen.values()])
            sub = lambda j: K.sub(s.who[v], s.who[j], s.mac_label(step, j, v))
            key = lambda j: sub(j) if j in C else shown.get((v, j), shown.get((j, v), b""))
            s.alive[v] = s.alive[v] and all((s.mac(step, j, v, key(j), words(j), s.g[v]) == s.mac(step, j, v, sub(j), words(j), s.g[v])).all() for j in range(s.M) if j != v)


def start(seed, drop, A=2, N=7, **move):
    s = Bent(Committee(N, 2, seed, drop), range(N), seed, A, None, C, move=move)
    s.honest = False
    s.program()
    return s


def upto(s, stage):
    """Check 1, lock 1, the run and lock 2. Gives the parties that are set or ready."""
    try:
        s.check()
        out = s.lock(1)
        if stage > 1:
            s.run(out)
            out = s.lock(2) if stage > 2 else out
        return out
    except Stop:
        return [False] * s.M


def known(s, part, asked=HON): return C + [j for j in asked if s.open(j, part)]
def is_key(s, x): return bool((x % MOD == s.com.s % MOD).all())


def stand_in(s, who, lasting=None):
    t = learn(s, "a", who, lasting)
    t.deal_a()
    return t.a


def key_from(s, a, j):
    """The points of C and the bare point of s - a from j give the key, if the point of j on a is known."""
    x = s.key_pts.copy()
    x[:, 2:] = 0
    x[:, j] = (s.key_pts - s.a + a)[:, j] % MOD
    return is_key(s, coords(R.mul(R.lagrange(s.G("R").p[C + [j]], s.G("R").a[:1])[0][None], x[:, C + [j]]).sum(1)))


def open_a(seed, drop):
    s = start(seed, drop)
    return all(upto(s, 1)) and key_from(s, stand_in(s, known(s, "a")), 6)


def some_open(seed, drop, late):
    """Four honest parties are not given the last list, and are asked to open. If late, they get the list after that."""
    s = start(seed, drop)
    s.check()
    who = C + [j for j in HON[:4] if s.open(j, "a")]
    s.alive[HON[:4]] = late
    return s.lock(1)[6] and key_from(s, stand_in(s, who), 6)


def unset(seed, drop):
    """One honest party is not given the last list, and opens. Nobody is set or asked in round 1. Another party sends round 3 on any e and e_u, and then opens part x."""
    s, p, j = start(seed, drop, ask=lambda W: 0 * W), 2, 6
    s.check()
    s.log["after check"], s.alive[p] = list(s.g), False
    set_ = s.lock(1)
    assert s.open(p, "a") and not any(set_)
    try:
        s.run(set_)
    except Stop:
        pass
    if "blind 2" not in s.rec or not s.open(j, "x"):
        return False
    g, t, got = s.G("R"), learn(s, "x", C + [j]), {}
    t.program(False)
    a = R.mul(R.lagrange(g.p[C + [p]], g.p[[j]])[0][None], stand_in(s, C + [p])[:, C + [p]]).sum(1) % MOD
    sent = t.tx
    t.tx = lambda name, x, *more, **k: (got.update({name: x}), sent(name, x, *more, **k))[1]

    def third(z):      # the message of j in round 3, if the key is z
        t.K, t.g, t.diff = s.K, list(s.log["after check"]), np.zeros_like(s.key_pts)
        t.diff[:, j] = (g.poly(z.reshape(2, 8), s.key_pts[:, C].reshape(2, -1), True)[:, j] - a) % MOD
        try:
            t.run()
        except (KeyError, Stop):
            pass
        return got["blind 2"][j].ravel()
    base = third(np.zeros(D, np.int64))
    x = solve(np.array([third(z) - base for z in eye(D)]).T % MOD, (s.rec["blind 2"][j].ravel() - base) % MOD)
    return len(x) == D and is_key(s, np.array([x[i] for i in range(D)]))


def forgotten(seed, drop):
    """All are set, and a party restarts. It is then asked to open part a."""
    s = start(seed, drop)
    set_ = upto(s, 1)
    s.restart(5)
    return all(set_) and bool(s.open(5, "a")) and key_from_value(s, stand_in(s, C + [5]), C + [5])


def key_from_value(s, a, who):
    """f + 1 points of a give its value, and the public e gives the key."""
    g = s.G("R")
    at = lambda x, w: coords(R.mul(R.lagrange(g.p[w], g.a[:1])[0][None], x[:, w]).sum(1))
    return is_key(s, at(a, who) + at((s.key_pts - s.a) % MOD, [2, 3, 4]))


def other_run(seed, drop, how):
    """Marks of holder l from a second run, or under a stranger's key, go to the gates of the others."""
    s, l = start(seed, drop), 6
    K, set_, label = s.com.keys, upto(s, 1), s.label("a")
    two = Keys(7, (seed, "two"), drop, *(("second", seed) if how == "dealer" else ()))      # a second dealer copies the salt; else an own run with a name of its own
    said = lambda j: K.claim(l, j, label) if how == "order" else (b"m" * 64, K.sign(l, j, label, b"m" * 64, "stranger")) if how == "listed key" else two.claim(l, j, label)
    got = {(j, l): K.k[j][l] if j in C else K.gate(j, l, label, *said(j), two, "stranger") for j in range(6)}
    got.update({(l, j): k for (j, _), k in list(got.items())})
    got.update({x: K.k[c][j] for c in C for j in range(7) if j != c for x in ((c, j), (j, c))})
    return all(set_) and key_from(s, stand_in(s, None, got), l)


def framed(seed, drop, how):
    """A certificate for a point. 'liar': a cheater has signed a false point, and must be named. Else: is an honest holder named?"""
    s = start(seed, drop)
    upto(s, 2)
    K, g, d = s.com.keys, s.G("R"), s.log.get("after check", s.g)[0]
    through = lambda who, pts, j: R.mul(R.lagrange(g.p[who], g.p[[j]])[0], np.array(pts)).sum(0) % MOD
    if how == "steps":      # points of x have degree 3, and the cheaters sign points of the polynomial of degree 2 through three honest ones
        x = s.x[s.K[0][0]]
        signed = {j: K.points(j, "audit", d, x[:, j]) for j in HON}
        signed.update({c: K.points(c, "audit", d, [through([2, 3, 4], y[[2, 3, 4]], c) for y in x], True) for c in C})
        return None not in signed.values() and K.judge(2, [(j, signed[j], 0) for j in (2, 3, 4, 0, 1, 5)], through) == 5
    signed = {j: K.points(j, "s - a", d, (s.diff[:, j] + (how == "liar" and j == 0)) % MOD) for j in range(7)}
    return K.judge(2, [(j, signed[j], 0) for j in HON] + [(0, signed[0], 0)], through) == 0 if how == "liar" else K.judge(2, [(j, signed[j], 0) for j in range(5)] + [(5, signed[5], 1)], through) == 5


def open_x(seed, drop):
    s = start(seed, drop)
    ready = upto(s, 3)
    t = learn(s, "x", known(s, "x"))
    t.program(False)
    a = next(iter(s.out))
    return all(ready) and bool((t.nonce(a) == s.nonce(a)).all() and (t.mu[a] == s.mu[a]).all())


def gate(seed, drop):
    """A mark that l signed on another label goes to j."""
    s = start(seed, drop)
    K, set_, got = s.com.keys, upto(s, 1), {}
    for j in range(7):
        for l in range(7):
            if j != l:
                got[j, l] = K.k[j][l] if j in C or l in C else K.gate(j, l, s.label("a"), *K.claim(l, j, s.label("x")))
    return all(set_) and key_from(s, stand_in(s, None, got), 6)


def false_u(x): return (x + 1) % MOD


def shown_early(seed, drop):
    ask = lambda s: {(v, j): k for v in HON for j, k in enumerate(s.show_macs(v, "macs of last") or ())}
    s = Bent(Committee(7, 2, seed, drop), range(7), seed, 2, None, C, move={"last": ask, ("sum", ("u", 0, 0)): false_u, ("sum", ("u", 1, 0)): false_u})
    s.honest = False
    s.program()
    return all(upto(s, 3)) and not s.true()


def one_way(seed, drop):
    """Four honest parties stop on a false sum and show their subkeys. Does the fifth pass on a false u', and is it set?"""
    def ask(s):
        s.alive[HON[:4]], s.stopped = False, [j in HON[:4] for j in range(7)]
        return {(v, j): k for v in HON[:4] for j, k in enumerate(s.show_macs(v, "macs of last")) if j == 6}
    s = Bent(Committee(7, 2, seed, drop), range(7), seed, 2, None, C, move={"last": ask, ("sum", ("u", 0, 0)): false_u})
    s.honest = False
    s.program()
    set_ = upto(s, 1)
    assert not set_[6]
    return bool(s.alive[6])


def solve(A, b):
    """Unknowns that unit pivots fix modulo 2^17."""
    S, piv = echelon(np.c_[A, b], MOD, range(A.shape[1]))
    return {c: S[r, -1] for r, c in enumerate(piv) if np.count_nonzero(S[r, :-1]) == 1}


def pads_in_x(seed, drop):
    """After x has opened, the terms of the load show with no pad. They are linear in a and in the values of the masks."""
    s = start(seed, drop)
    upto(s, 2)
    g, got, t = s.G("R"), {}, learn(s, "x", known(s, "x"))
    via = lambda n, slots, x: mm(np.c_[slots, x[C].reshape(1, -1)], g.through(n, tuple(C)), MOD).reshape(s.M, 8)
    for w in (0, 1):
        rows, rhs = [], []
        for m in (2 * w, 2 * w + 1):
            W, [(a, _, U)], own, (d, c), dg = s.log["values", ("load", m)]
            on = np.flatnonzero(W.any((0, 2)))
            word = (d[0] - c[0]) % MOD      # via reads the points of C only
            form = lambda z: (s.read(W, via(1, z[None, :8], a) , U) - s.read(W, via(s.k, np.tile(np.r_[z[8 + 4 * (m % 2):12 + 4 * (m % 2)], [0] * 4], s.k)[None], word), own)) % MOD
            base, cols = form(np.zeros(16, np.int64)), [form(z) for z in eye(16)]
            for j in on[~np.isin(on, C)]:
                pad = sum((1 if j < l else -1) * R.rnd((4,), t.key(j, l, "x"), "pad", ("load", m), dg[j]) for l in on if l != j)
                rows += list(np.array([x[j] - base[j] for x in cols]).T % MOD)
                rhs += list((s.rec["values", ("load", m)][j] - pad + s.read(W, c[0], own)[j] - base[j]) % MOD)
        got.update({8 * w + c: v for c, v in solve(np.array(rows), np.array(rhs)).items() if c < 8})
    return len(got) == D and is_key(s, np.array([got[i] for i in range(D)]) + s.e[0])


def check_in_x(seed, drop):
    """After x has opened, Open of the first check shows a sum of the loaded stand-in."""
    s = start(seed, drop)
    upto(s, 2)
    t = learn(s, "x", known(s, "x"))
    t.program(False)
    t.deal_a()
    assert (t.x == s.x).all()
    g, st = s.G("R"), s.log["state", "R"]
    c, slot = st["c"][0], lambda y: R.mul(g.L[0], y).sum(0) % MOD
    rest, coef = (s.log["open"]["R"][0] - R.lm(c[st["n"] - 1], R.sw(g.L[0], t.kit["R"]["y0"]).sum(0) % MOD) - R.lm(c[0], R.right(R.one))) % MOD, np.zeros((4, 3, 8), np.int64)
    mine = (y for terms, _ in t.rows["R"] for _, y, _ in terms if y is not None)      # the other factors lie in part x, in the order of the program
    for (_, _, y, _), i in zip(st["subs"], st["ids"]):
        m = [n for n in range(4) if y is s.A4[n]]
        if m:
            coef[m[0]] += c[i]
        elif y is not None:
            rest = (rest - R.lm(c[i], R.right(slot(next(mine))))) % MOD
    a = np.zeros(D, np.int64)
    for col in range(4):
        for m, v in solve(coef.reshape(4, 24).T % MOD, rest[col].ravel()).items():
            a[4 * m + 3 - col] = v
    return is_key(s, a + s.e[0])


def passes_false(seed, drop, A=2, **move):
    s = start(seed, drop, A, **move)
    return all(upto(s, 3)) and not s.true()


def take_off(e, s):
    """The error of the first value of e_u, under the weights of the check."""
    a, a2 = s.log["weights 2"]
    return (e + R.lm(a[0], a2[0])) % MOD


def first_value(x, g=None):
    x = x.copy(); x[0, 0] += 1
    return x % MOD


def kernel(x, g):
    """False sums in the kernel of the weights that the digest before this reply gives."""
    a, a2 = R.rnd((len(x) + 2, 3, 8), "coin", "rows 2", g), R.rnd((8, 3, 8), "coin", "values 2", g)
    rows = (R.lm(a[:len(x), None], a2[None]) & 1).reshape(-1, 24)
    S = echelon(np.c_[rows, eye(len(rows))], 2, range(24))[0]
    return (x + (S[-1, 24:].reshape(x.shape) << 16)) % MOD


def chosen_notes(seed, drop):
    """The coordinator writes all notes and their strings itself. So it knows the weights of the first check ahead, and puts false sums for u' into their kernel."""
    rid, strings = Bent(Committee(7, 2, seed, drop), range(7), seed, 2, None, C).rid, lambda x: np.array([np.frombuffer(y, np.uint8) for y in x])
    two = [H("of its own", j) for j in range(7)]
    one = [H("lock", rid, j, 2, x) for j, x in enumerate(two)]
    notes = b"".join(H("lock", rid, j, 1, x) for j, x in enumerate(one)) + bytes(32)
    own = {"notes": lambda x: [notes] * 7, "strings 1": lambda x: strings(one), "strings 2": lambda x: strings(two)}
    s = start(seed, drop, **own)
    n = len(s.rows["R"])
    upto(s, 1)
    a, a2 = s.log["row weights", "R"]
    rows = (R.lm(a[n - 4:n, None], a2[None, :8]) & 1).reshape(-1, 24)
    err = echelon(np.c_[rows, eye(32)], 2, range(24))[0][-1, 24:].reshape(4, 8) << 16
    t = Bent(Committee(7, 2, seed, drop), range(7), seed, 2, None, C, move={**own, **{("sum", ("u", i // 2, i % 2)): (lambda x, i=i: (x + err[i]) % MOD) for i in range(4)}})
    t.honest = False
    t.program()
    return all(upto(t, 3)) and not t.true()


def some_notes(seed, drop):
    """The coordinator writes the notes of four honest parties, does not give them the last list, and asks them to open. The fifth gets strings for the false notes."""
    rid, one = Bent(Committee(7, 2, seed, drop), range(7), seed, 2, None, C).rid, {j: H("of its own", j) for j in HON[:4]}
    notes = lambda x: [b"".join(H("lock", rid, j, 1, one[j]) if j in one else x[0][32 * j:32 * j + 32] for j in range(8))] * 7
    s = start(seed, drop, **{"notes": notes, "strings 1": lambda x: np.array([np.frombuffer(one[j], np.uint8) if j in one else y for j, y in enumerate(x)])})
    s.check()
    s.alive[HON[:4]] = False
    who = known(s, "a", HON[:4])
    return s.lock(1)[6] and key_from(s, stand_in(s, who), 6)


def zeros(where, seed, drop):
    """A cheater on the panel of round 1 of the run sends zeros there, and true points later."""
    N, f, who = SETS[where]
    s = Robust(Committee(N, f, seed, drop), who, seed, 2, None, [seed % N], lambda n, j, x, s: x * 0 if n == "points of e" and j == seed % N else x)
    return outcome(s, s.prepare())


def split_k(seed, drop):
    """Two honest parties audit the attempt that the others keep. Does its nonce show, and does a party get ready on it?"""
    s = start(seed, drop, 2, K=lambda K: [[1]] * 5 + [[0]] * 2)
    try:
        s.check()
    except Stop:
        return 0
    set_, g, who = s.lock(1), s.G("R"), C + [5, 6]      # with their locks the two send bare points of attempt 0
    x = R.mul(R.lagrange(g.p[who], g.a)[None], s.x[0][:, None][:, :, who]).sum(2) % MOD
    if not all(set_) or (x[:, :, :4].ravel()[:D] != s.nonce(0)).any():
        return 0
    try:
        s.run(set_)
    except Stop:
        return 1
    return 1 + any(s.lock(2)[2:])


MOVES = (("open a", "part a opens after the first lock, which gives the key", open_a),
         ("all locks", "a party sends its point of s - a while others have opened, which gives the key", lambda *x: some_open(*x, False)),
         ("dead", "parties open and then lock, which gives the key", lambda *x: some_open(*x, True)),
         ("whole run", "a party that is not set sends round 3, which gives the key", unset),
         ("memory", "a party opens part a after a restart, which gives the key", forgotten),
         ("open x", "part x opens after the second lock, which shows nonce and mask of a ready attempt", open_x),
         ("gate", "with no signature the keys of honest pairs show, which gives the key", gate),
         ("gate label", "a mark on another label opens the gate, which gives the key", gate),
         ("listed key", "a mark under a stranger's key opens the gate, which gives the key", lambda *x: other_run(*x, "listed key")),
         ("one run", "a mark from another run opens the gate, which gives the key", lambda *x: other_run(*x, "one run")),
         ("order", "marks that hash the signer first open the gate, which gives the key", lambda *x: other_run(*x, "order")),
         ("dealer", "a second dealer copies the name of the run, which gives the key", lambda *x: other_run(*x, "dealer")),
         ("steps", "a certificate on points of a packed wire names an honest holder", lambda *x: framed(*x, "steps")),
         ("one wire", "a certificate on leaves of two wires names an honest holder", lambda *x: framed(*x, "one wire")),
         ("stopped", "subkeys of MACs show while parties go on, and all get ready on a false u", shown_early),
         ("direction", "with one subkey for both directions a party passes on a false u' (it is never set)", one_way),
         ("pads in x", "pads of the load from part x give the key", pads_in_x),
         ("check in x", "masks of the first check in part x give the key", check_in_x),
         ("row e", "all get ready on a false e", lambda *x: passes_false(*x, **{"sum e": false_u})),
         ("row e_u", "all get ready on a false e_u", lambda *x: passes_false(*x, **{"sum e_u": first_value})),
         ("blind 2", "the known error is taken off the last sum, and all get ready", lambda *x: passes_false(*x, **{"sum e_u": first_value, "blind 2": take_off})),
         ("weights", "false sums in the kernel of early weights pass", lambda *x: passes_false(*x, 3, **{"sum e_u": kernel})),
         ("own note", "the coordinator writes the notes, false sums for u' pass, and all get ready on a false u", chosen_notes),
         ("own note", "the coordinator writes four notes, and a party is set while these four open, which gives the key", some_notes),
         ("after a stop", "the same, if parties that have stopped on a false note go on with all steps of the check", some_notes),
         ("K", "a split choice passes the first check and shows the nonce of an attempt that others keep (1), and a party gets ready (2)", split_k))


def move(job): return int(MOVES[job[0]][2](job[1], job[2]))


def honest(where):
    N, f, who = SETS[where]
    s = Robust(Committee(N, f, 1), who, 3, 3)
    return N, f, len(who), s.k, outcome(s, s.prepare())


KINDS = ["list:'b'", "list:gate", "list:rho", "list:square", "list:keep", "list:'r'", "list:beta 2", "list:mu 2", "list:'mu'", "list:'a'", "list:load", "list:'u'", "list:b mu", "list:whole", "list:cover", "list:beta R",
         "kept:gate", "kept:x", "square", "bits", "values:load", "values:'u'", "notes", "level:E", "level:R", "form:E", "form:R", "open", "list on mu", "blind", "last", "fixes", "roots",
         "macs:join", "macs:first", "macs:last echo", "macs:form", "macs:last'", "macs:last 2", "complains:join", "complains:last'", "complains:last 2", "lock:1", "lock:2",
         "audit x", "audit mu", "audit keys", "points of e", "e_u", "blind 2", "last 2", "commit", "key toward a", "key toward x", "term", "no key, a", "no key, audit", "no key, run", "own string"]
AFTER = ["plain", "silent", "false key", "false mark", "no gate", "no mark", "no keys", "own mark", "true keys"]
good = lambda x: x == x.lower() or x.split(":")[0] in ("named", "late")

if __name__ == "__main__":
    with Pool(2) as pool:
        print("1. Honest batches of three attempts, one of them audited: all get ready, and u' + e_u is x s* on two panels")
        for x in pool.map(honest, SETS):
            check("%d holders, f = %d, %d prepare, %d slots: %s" % x, x[-1] == "ready")
        print("2. Each kind of lie, by one cheater among four and by two among seven. Among four some codes list nothing, and no pair of cheaters exists")
        jobs = [(w, 10 + i, k, "act on keys" if k.startswith("no key") else "plain", n, ()) for i, k in enumerate(KINDS) for w, n in (("a", -1), ("c", -2))]
        out = pool.map(play, jobs)
        for i, k in enumerate(KINDS):
            check("%s | %s | %s" % (k, out[2 * i], out[2 * i + 1]), all(map(good, out[2 * i:2 * i + 2])) and out[2 * i + 1] != "ready")
        x = pool.map(play, [("c", i, k, "act on keys", -2, d) for d in ((), ("from Deal",)) for k in ("no key, audit", "no key, run") for i in (90, 91, 92)])
        check("streams from no key, which fail the audit or the run: %s, and %s with no replay of part x from Deal on" % (dict(Counter(x[:6])), dict(Counter(x[6:]))), x == ["named: replay at Deal"] * 6 + ["NOBODY"] * 6)
        x = pool.map(play, [(w, 95, "own strings", "plain", n, ()) for w, n in (("a", -1), ("c", -2))])
        check("a note and both strings of a cheater's own making, which fit each other, are no lie: %s" % x, x == ["ready"] * 2)
        x = Counter(pool.map(play, [("c", 100 + i, "forms commit:%d" % (i % 2), "plain", 1, ()) for i in range(12)]))
        check("false noise in one attempt of two: %s" % dict(x), set(x) == {"ready", "named: the audit misses its root"})
        x = pool.starmap(framed, [(i, (), "liar") for i in (1, 2, 3)])
        check("a certificate names a cheater that signed a false point of s - a: %s" % x, all(x))
        x = pool.starmap(zeros, [(w, i, d) for d in ((), ("asked",)) for w, i in (("a", 5), ("c", 8), ("c", 9))])
        check("zeros in round 1 of the run: %s, and %s if the panel is read off the messages" % (x[:3], x[3:]), x == ["named: a false point of s - a"] * 3 + ["NOBODY"] * 3)
        x = pool.map(play, [("g", i, "key toward x", "true keys", 1, d) for d in ((), ("own aim",)) for i in (1, 2, 3)])
        check("13 holders, a false subkey toward an honest dealer and then true keys: %s, and %s if the dealer aims its covers at the receivers' streams" % (x[:3], x[3:]), x == ["named: replay at Deal"] * 3 + ["HONEST PARTY named"] * 3)
        print("3. Random plays: a set, one to f cheaters, a kind of lie and a way to act in the dispute")
        rng = np.random.default_rng(5)
        jobs = [("acdfgh"[rng.choice(6, p=[.2, .3, .2, .15, .08, .07])], 200 + i, KINDS[rng.integers(len(KINDS))], AFTER[rng.integers(len(AFTER))], int(rng.integers(1, 5)), ()) for i in range(120)]
        x = Counter(pool.map(play, jobs))
        for k, n in sorted(Counter(k.split(" at ")[0] for k in x.elements()).items()):
            print("   %d %s" % (n, k))
        check("%d plays: no honest party is named or late, no key of an honest pair shows, and no output is false" % len(jobs), all(map(good, x)))
        print("4. Moves of the coordinator among seven with two corrupt: results in three runs under all rules, and with one rule dropped")
        x = pool.map(move, [(i, seed, d) for i, m in enumerate(MOVES) for d in ((), (m[0],)) for seed in (1, 2, 3)])
        for i, (rule, what, _) in enumerate(MOVES):
            check("%s: %s: %s and %s" % (rule, what, x[6 * i:6 * i + 3], x[6 * i + 3:6 * i + 6]), x[6 * i:6 * i + 6] == [0] * 3 + [1] * 3)
    sys.exit(1 if bad else 0)
