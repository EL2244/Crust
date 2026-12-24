"""Moves of a cheater and the network against the stores of glaze_vole_inputs.py. A move reads the state of cheaters and what was sent, and its result is compared with the honest state."""
from _glaze_vole_stores import *

EPS = np.array([1, 0], I8)


def play(f, *a):
    def run(net):
        try:
            return bool(f(net, *a))
        except Stop:
            return False
    return run


def both(f, *a): return [play(f, bad, *a) for bad in (1, 2)]
def one(f, *a): return [play(f, *a)]
def tries(w, j, name, **msg): return getattr(w.p[j], name)(**msg)
def job(w, a, b, role, number): return w.p[a].chains[b].jobs[role, number]
def seal(w, a, b, *x): return w.p[a].seal(w.p[a].chains[b], b, *x)
def peek(w, a, b, word, msg=None): return w.p[a].unseal(w.p[a].chains[b], b, msg or w.msg, word)[1]
def inv(x): return pow(int(x) % P, -1, P)


def solve(A, y):
    """The one solution modulo P, or None."""
    M, n = np.concatenate([np.array(A, I8) % P, np.array(y, I8)[:, None] % P], 1), len(A[0])
    for c in range(n):
        at = np.flatnonzero(M[c:, c])
        if not len(at):
            return None
        M[[c, c + at[0]]] = M[[c + at[0], c]]
        M[c] = M[c] * inv(M[c, c]) % P
        M = (M - np.outer(M[:, c] * (np.arange(len(M)) != c), M[c])) % P
    return M[:n, n]


def pair(net, bad, whole=True, holds=False):
    """Two parties after the set-up, or before the first run that the cheater grows or holds."""
    w = Wire(net, 2, (bad,))
    if whole:
        w.setup(1, 2)
    else:
        w.named(1, 2), w.base(1, 2)
        (bad == 1) != holds and w.run(1, 2)
    return w, w.p[bad], 3 - bad


# Runs. A lie on one row puts one digit of the key into one of the holder's two strings.
def lie(rows, seed=None, x=None):
    def bend(z, run):
        z = z.copy()
        for b, row in enumerate(rows):
            z[slice(b, b + 1) if b else slice(1, None), row] ^= 1
        for b in range(1, NT) if seed else ():
            e = bar(x.weights(run.tw, seed), z[b] ^ z[0])
            z[b, USED:] ^= np.array([e[t // DP] >> t % DP & 1 for t in range(NW * DP)], U8)
        return z
    return bend


def side(run, b, row): return int(run.y[row]) ^ (b == 0)
def shifted(run, b, row, v): return out(run.tw, row, run.r[:, row] ^ np.array([v * (t == b) for t in range(NT)], U8))


def key_by_start(w, bad, number):
    x, h, run = w.p[bad], 3 - bad, job(w, bad, 3 - bad, "chooser", number)
    key = job(w, h, bad, "holder", number).key
    x.lie["delta"] = lambda d: np.array([sum((int(run.y[b]) ^ side(run, b, b)) << b for b in range(NT)), 0])
    n = w.start(h, bad, until="test")
    sums, j = peek(w, bad, h, "test")[1], job(w, bad, h, "chooser", n)
    chi = x.chis(j.tw, j.seed)
    got = [next((v for v in range(16) if (below(UNDER + E, j.tw("column", b), shifted(run, b, b, v))[0] @ chi % P == sums[b]).all()), -1) for b in range(NT)]
    return got == key.tolist()


def false_rows(net, bad, how):
    w, x, h = pair(net, bad, False)
    number = (x.chains[h].runs + 1, -1)
    if how == "seed":
        asked = w.ask(h, "seed", to=bad, number=number)
        x.lie["columns"] = lie(range(NT), peek(w, bad, h, "answer", asked)[0], x)
        w.ask(h, "prune", msg=w.ask(bad, "grow", to=h))
        w.ask(h, "check", msg=w.ask(bad, "answer", msg=asked))
    elif how == "again":
        w.run(1, 2, until="answer")
        asked, run = w.msg, job(w, bad, h, "chooser", number)
        y = columns(run.tw, run.leaves)[1]
        run.z = lie(range(NT), peek(w, bad, h, "answer")[0], x)(run.z, run)
        w.ask(h, "prune", msg=seal(w, bad, h, "prune", number, run.trees, np.packbits(y[1:] ^ run.z[1:], axis=1)))
        w.ask(h, "check", msg=w.ask(bad, "answer", msg=asked))
    else:
        x.lie["columns"] = lie(range(NT))
        w.run(1, 2, until="answer" if how == "early" else None)
    return key_by_start(w, bad, number)


def early_trees(net, bad):
    w, x, h = pair(net, bad, False)
    at = SLOTS * SLOT
    x.lie["columns"] = lie([at + DP * b for b in range(NT)])
    number = w.run(1, 2, until="answer")
    run, data = job(w, bad, h, "chooser", number), peek(w, bad, h, "prune", w.ask(h, "grow", to=bad))[0]
    tw, got = x.tweak(x.chains[h], h, bad, "run", number[0] + 1), []
    for b in range(NT):
        rows = range(at + DP * b, at + DP * b + DP)
        choice, seeds = [side(run, b, rows[0])] + list(run.y[rows[1:]]), x.known(run, rows[1:])
        got.append(next((v for v in range(16) if prune(tw, b, data, choice, [shifted(run, b, rows[0], v)] + seeds)[2]), -1))
    return got == job(w, h, bad, "holder", number).key.tolist()


def tried_digits(net, bad):
    w, x, h = pair(net, bad, False)
    def bend(z, run):
        z = z.copy()
        z[1:4, 0] ^= 1
        return z
    x.lie["columns"] = bend
    number = w.run(1, 2, until="check")
    run, key = job(w, bad, h, "chooser", number), job(w, h, bad, "holder", number).key
    a, z = bar(run.w, run.y), np.array([bar(run.w, r) for r in run.r])
    for v in range(16 ** 3):
        guess, t = [v >> 8, v >> 4 & 15, v & 15], z.copy()
        for b, g in enumerate(guess, 1):
            t[b] ^= MUL[run.w[:, 0], g]
        if tries(w, h, "check", msg=seal(w, bad, h, "check", number, a, t)):
            return guess == key[1:4].tolist()
        if bad not in w.p[h].chains:
            return False


def bent_tree(net, bad):
    w, x, h = pair(net, bad, False)
    x.lie["trees"] = lambda data, run: b"".join(xr(data[t:t + W], bytes([1] * W)) if t % TREE == 0 else data[t:t + W] for t in range(0, len(data), W))
    w.run(1, 2)
    return True


def many_seeds(net, bad):
    w, x, h = pair(net, bad, False, True)
    number = w.run(1, 2, until="check")
    run, pivots = job(w, h, bad, "chooser", number), {}
    for t in range(10):
        seed = job(w, bad, h, "holder", number).seed if t == 0 else bytes([t] * W)
        msg = w.msg if t == 0 else w.ask(h, "answer", msg=seal(w, bad, h, "answer", number, seed))
        a, ws = peek(w, bad, h, "check", msg)[0], x.weights(job(w, bad, h, "holder", number).tw, seed)
        for r in range(NW):
            for i in range(DP):
                row = int.from_bytes(np.packbits(ws[r] >> i & 1, bitorder="little").tobytes(), "little") << 1 | int(a[r]) >> i & 1
                while row > 1 and row.bit_length() in pivots:
                    row ^= pivots[row.bit_length()]
                if row > 1:
                    pivots[row.bit_length()] = row
    y = 0
    for top in sorted(pivots):
        y |= ((bin(pivots[top] >> 1 & y).count("1") + pivots[top]) & 1) << top - 2
    return len(pivots) == ROWS and [y >> t & 1 for t in range(ROWS)] == run.y.tolist()


def parities(net, bad):
    w, x, h = pair(net, bad)
    number = (bad, -1)
    run = job(w, h, bad, "chooser", number)
    sent = next(m for j, s, _, m in w.seen if (j, s) == (h, "answer"))
    return (peek(w, bad, h, "check", sent)[0] == bar(run.w[:, :USED], run.y[:USED])).all()


def both_seeds(net, how):
    w = Wire(net, 2, (1,))
    w.p[1].lie["both"] = lambda x: how == "keys"
    w.named(1, 2), w.base(1, 2)
    number = w.run(1, 2, until="seed")
    base, run, data = job(w, 1, 2, "holder", (0, 0)), job(w, 1, 2, "holder", number), w.p[1].chains[2].heard[0]
    seeds = base.both[0] if base.both else [base.seeds[0]] * 2
    nodes = {c: xr(data[c * W:][:W], hs(W, run.tw("pad", 0, 0, c), seeds[c])) for c in (0, 1)}
    for l in range(1, DP):
        nodes = {2 * t + c: hs(2 * W, run.tw("node", 0, l, t), y)[c * W:c * W + W] for t, y in nodes.items() for c in (0, 1)}
    return (columns(run.tw, [nodes])[1][0] == job(w, 2, 1, "chooser", number).y).all()


def equal_trees(net):
    w, x, h = pair(net, 2, False)
    x.lie["roots"] = lambda r: r[:1] * NT
    run = job(w, 2, 1, "chooser", w.run(1, 2))
    a, b = next(((a, b) for a in range(BITS) for b in range(BITS) if a != b and (run.r[:, a] == run.r[:, b]).all()), (0, 1))
    x.lie["delta"] = lambda d: np.array([1 << b, 0])
    n = w.start(1, 2)
    j = job(w, 2, 1, "chooser", n)
    r = [below(UNDER + E, j.tw("column", i), j.seeds[i])[0] for i in (a, b)]
    return ((j.c[a] + j.c[b] - r[0] + r[1]) * inv(2) % P == job(w, 1, 2, "holder", n).u).all()


def both_roles(net):
    w = Wire(net, 2, (2,))
    w.named(1, 2), w.base(1, 2)
    w.ask(2, "base3", msg=w.ask(1, "base2", msg=w.ask(2, "base1", to=1)))
    w.ask(1, "answer", msg=w.ask(2, "seed", to=1, number=w.ask(1, "grow", to=2)["step"][1]))
    w.p[2].chains[1].runs, w.p[2].lie["columns"] = 0, lie(range(NT))
    w.ask(1, "prune", msg=w.ask(2, "grow", to=1))
    return key_by_start(w, 2, (1, -1))


def early_choices(net, bad, how):
    """The cheater holds a run that the other party has not answered, and asks it to take a slot or to prune on its rows."""
    w, x, h = pair(net, bad, False, True)
    w.run(1, 2, until="answer")
    if how == "slot":
        n = w.start(bad, h, until="cols")
        return (x.chains[h].heard[0] == keybits(job(w, h, bad, "chooser", n).delta)).all()
    number = w.run(1, 2)
    return not job(w, h, bad, "holder", number).key.any()


# Starts.
def false_columns(net, bad, how):
    w, x, h = pair(net, bad)
    err = net.rng.integers(1, P, (COLS, UNDER + E))
    def fit(cols, j, seed):
        chi = x.chis(j.tw, seed)
        err[:, UNDER:] = -(err[:, :UNDER] @ chi[:UNDER]) % P
        return (cols + err) % P
    if how == "plain":
        x.lie["u columns"] = lambda cols, j: (cols + err) % P
        n = w.start(bad, h)
    elif how == "seed":
        n = w.start(bad, h, until="first")
        first, asked = w.msg, w.ask(h, "toss", to=bad, number=n)
        x.lie["u columns"] = lambda cols, j: fit(cols, j, peek(w, bad, h, "sums", asked)[0])
        w.ask(h, "cols", msg=w.ask(bad, "first", msg=first))
        w.ask(h, "test", msg=w.ask(bad, "sums", msg=asked))
    else:
        n = w.start(bad, h, until="sums")
        j = job(w, bad, h, "holder", n)
        w.ask(h, "cols", msg=seal(w, bad, h, "cols", n, (j.r[:, 0] - j.r[:, 1] + fit(j.cols, j, peek(w, bad, h, "sums")[0])) % P))
        w.walk(w.rest("start", bad, h, "sums"), None, w.msg, n)
    return not true(w, bad, h)


def tried_bits(net, bad):
    w, x, h = pair(net, bad)
    x.lie["u columns"] = lambda cols, j: (cols + (np.arange(COLS)[:, None] < 10) * (np.arange(UNDER + E) == 0)) % P
    n = w.start(bad, h, until="test")
    j, delta = job(w, bad, h, "holder", n), job(w, h, bad, "chooser", n).delta
    for v in range(1024):
        guess = np.array([v >> t & 1 for t in range(10)] + [0] * (COLS - 10))
        if tries(w, h, "test", msg=seal(w, bad, h, "test", n, dot(j.chi, j.u), (j.r[:, 0] @ j.chi + guess[:, None] * j.chi[0]) % P)):
            return v == delta[0] % 1024
        if bad not in w.p[h].chains:
            return False


def bit_by_bit(net, bad):
    w, x, h = pair(net, bad)
    got = []
    for i in range(COLS):
        x.lie["u columns"] = lambda cols, j: (cols + (np.arange(COLS)[:, None] == i) * (np.arange(UNDER + E) == 0)) % P
        n = w.start(bad, h, until="test")
        delta = job(w, h, bad, "chooser", n).delta
        got.append(tries(w, h, "test", msg=w.msg) is None)
        if bad not in w.p[h].chains:
            return False
    return (keybits(delta) == got).all()


def start_answers(net, bad, how):
    w, x, h = pair(net, bad)
    n = w.start(h, bad, until="test")
    j, u = job(w, bad, h, "chooser", n), job(w, h, bad, "holder", n).u
    chi, a = x.chis(j.tw, j.seed), peek(w, bad, h, "test")[0]
    if how == "masks":
        return (a == dot(chi[:UNDER], u[:UNDER])).all()
    if how == "equal":
        return (kmul(a, kinv(chi.sum(0) % P)) == [u[0], 0]).all()
    A, y = list(chi.T), list(a)
    for t in range(14):
        A += list(x.chis(j.tw, bytes([t] * W)).T)
        y += list(peek(w, bad, h, "test", w.ask(h, "sums", msg=seal(w, bad, h, "sums", n, bytes([t] * W))))[0])
    got = solve(A, y)
    return got is not None and (got == u).all()


def slot_twice(net, bad):
    w, x, h = pair(net, bad)
    x.lie["delta"] = lambda d: np.array([0, 0])
    n = w.start(h, bad)
    c = job(w, bad, h, "chooser", n).c
    x.lie["delta"] = lambda d: np.array([2, 0])
    w.start(h, bad, slot=n)
    d = job(w, bad, h, "chooser", n).c
    return ((c[1] + d[1] - c[0] + d[0]) * inv(2) % P == job(w, h, bad, "holder", n).u).all()


def counted(net, bad):
    w, x, h = pair(net, bad)
    n = w.start(bad, h)
    j, key = job(w, bad, h, "holder", n), keybits(w.p[h].chains[bad].theirs[n].delta)
    count = [[below(UNDER + E, j.tw("column", i), y)[1] for y in p] for i, p in enumerate(j.seeds)]
    got = {i: c.index(t) for i, (c, t) in enumerate(zip(count, net.counts[-1] if net.counts else ())) if c[0] != c[1]}
    return len(got) >= 8 and all(key[i] == b for i, b in got.items())


def known_bytes(net, bad):
    w, x, h = pair(net, bad)
    n = w.start(bad, h)
    tw = job(w, bad, h, "holder", n).tw
    guess = [[int(below(1, (flow(32, "known", h, t), tw("draw"), h, "key", b))[0][0]) for b in range(E)] for t in range(20)]
    return w.p[h].chains[bad].theirs[n].delta.tolist() in guess


# Batches. A false sum shows the place of each tree in the values V.
def false_sum(x): x.lie["sums"] = lambda m, j: (m[0], m[1], (m[2] + EPS) % P)
def places(j, seen): return [next((l for l, c in enumerate(w) if (c == (a - b) % P).all()), -1) for w, a, b in zip(j.chi, j.V, seen)]


def read(w, h, bad, store, **more):
    """A batch on false sums, which stalls after the values V. Gives its number and the places."""
    false_sum(w.p[bad])
    n = w.batch(h, bad, store, until="compare", **more)
    del w.p[bad].lie["sums"]
    return n, places(job(w, bad, h, "holder", n), peek(w, bad, h, "compare")[0])


def stocked(net, bad, prover):
    w, x, h = pair(net, bad)
    store = w.start(prover, 3 - prover)
    w.batch(prover, 3 - prover, store)
    return w, x, h, store


def ended(w, h, bad, n, got):
    j = job(w, h, bad, "chooser", n)
    return w.p[h].chains[bad].mine[j.store].steps[n].ended and list(got) == list(j.alpha)


def fitted(net, bad, how):
    w, x, h = pair(net, bad)
    store = w.start(h, bad)
    false_sum(x)
    n = w.batch(h, bad, store, until="bound" if how == "early" else "compare")
    j = job(w, bad, h, "holder", n)
    seen = peek(w, bad, h, "compare", w.ask(h, "values", to=bad, number=n) if how == "early" else None)[0]
    how == "salt" or w.ask(h, "bound", msg=seal(w, bad, h, "bound", n, hs(W, j.tw("commit"), j.salt, blob(seen))))
    w.ask(h, "opened", msg=seal(w, bad, h, "opened", n, j.salt))
    return ended(w, h, bad, n, places(j, seen))


def fit(chi, a, alpha, star, d):
    """The place that fits two batches on the same positions."""
    for l, c in enumerate(chi):
        u, v = (a - c) % P, (star + d * c) % P
        if u[0] and v[0] * inv(u[0]) * u[1] % P == v[1]:
            return l
    return -1


def after_stall(net, bad, how):
    w, x, h, store = stocked(net, bad, 3 - bad)
    disk = w.p[h].save()
    n, got = read(w, h, bad, store)
    a = job(w, bad, h, "holder", n)
    w.p[h].restart(disk) if how == "restart" else how == "late" or w.ask(h, "drop", to=bad, number=n)
    if how == "dropped":
        w.ask(h, "opened", msg=seal(w, bad, h, "opened", n, a.salt))
        return ended(w, h, bad, n, got)
    m = w.batch(h, bad, store)
    b = job(w, bad, h, "holder", m)
    if how == "positions":
        got = [fit(b.chi[t], a.chi[t][got[t]], got[t], a.star[t] - b.star[t], b.d[t] - a.d[t]) for t in range(TREES)]
    if how == "restart":
        side = (a.bits ^ sides(got) ^ b.bits).reshape(TREES, DEPTH)
        got = [sum((1 - int(e)) << DEPTH - 1 - l for l, e in enumerate(r)) for r in side]
    return ended(w, h, bad, m, got)


def open_outputs(net, bad):
    w, x, h = pair(net, bad)
    store = w.start(h, bad)
    n, alpha = read(w, h, bad, store)
    a = job(w, bad, h, "holder", n)
    M = np.array([fold(x.map(a, a.hseed), noisy(alpha, np.eye(TREES, dtype=I8)[t])) for t in range(TREES)]).T
    keys = x.chains[h].theirs[store].steps[n]
    keys.k = (keys.k - scal(M.sum(1), EPS)) % P      # the keys follow the false sums
    n, got = read(w, h, bad, store)
    b = job(w, bad, h, "holder", n)
    rows = [(b.chi[t][got[t], e] * M[3 * t] - M[3 * t + 1 + e], b.star[t, e] - b.chi[t][got[t], e] * b.d[t]) for t in range(TREES) for e in range(E)]
    live = M[:UNDER].any(0)      # a place under the identity block touches one position only
    u = (M[:, live] @ solve([r[live] for r, _ in rows], [y for _, y in rows]) % P)[UNDER:2 * UNDER].reshape(TREES, 1 + E)
    n = w.batch(h, bad, store)
    c = job(w, bad, h, "holder", n)
    want = [(c.star[t] + u[t, 1:]) * inv(c.d[t] + u[t, 0]) % P for t in range(TREES)]
    got = [next((l for l, y in enumerate(c.chi[t]) if (y == want[t]).all()), -1) for t in range(TREES)]
    return sum(a == b for a, b in zip(got, job(w, h, bad, "chooser", n).alpha)) >= TREES - 1


def seeds_twice(net, bad):
    w, x, h = pair(net, bad)
    n = w.batch(h, bad, w.start(h, bad), until="pledge")
    tw, a = job(w, bad, h, "holder", n).tw, peek(w, bad, h, "commit")
    w.msg = w.ask(h, "seeds", to=bad, number=n)
    w.walk(w.rest("batch", h, bad, "pledge"), None, w.msg, n)
    b = job(w, bad, h, "holder", n)
    return ended(w, h, bad, n, [ratio(c - d, s - t) for c, d, s, t in zip(x.chi(tw, a[0]), b.chi, a[2], b.star)])


def ratio(chi, star): return next((l for l, c in enumerate(chi) if (c[0] * star[1] - c[1] * star[0]) % P == 0), -1)


def named_slot(net, bad):
    w, x, h = pair(net, bad)
    n = w.start(bad, h, until="cols")
    first, delta = x.chains[h].heard[0], job(w, h, bad, "chooser", n).delta
    w.walk(w.rest("start", bad, h, "cols"), None, w.msg, n)
    m, got = read(w, h, bad, w.start(h, bad), slot=n)
    return ((job(w, bad, h, "holder", m).bits ^ sides(got))[:COLS] ^ first == keybits(delta)).all()


def chosen(w, bad, h):
    """A cheater fixes noise and seeds of its next batch ahead. Gives places, values and the weights at these places."""
    x, c = w.p[bad], w.p[bad].chains[h]
    number = next((k[1][0], y.slot) for k, y in c.jobs.items() if k[0] == "chooser" and k[1][1] == -1 and y.slot < SLOTS)
    alpha, beta = list(range(TREES)), list(range(5, 5 + TREES))
    x.lie.update({"noise": lambda n: (alpha, beta), "batch seeds": lambda s: (bytes(W), bytes(W))})
    return alpha, beta, [y[a] for y, a in zip(x.chi(x.tweak(c, bad, h, "batch", number), bytes(W)), alpha)]


def open_start(net, bad):
    w, x, h = pair(net, bad)
    chi, err = chosen(w, bad, h)[2], np.zeros((COLS, UNDER + E), I8)
    for t in range(TREES):
        err[t, 3 * t:3 * t + 3] = 1, *chi[t]
    x.lie["u columns"] = lambda cols, j: (cols + err) % P
    w.batch(bad, h, w.start(bad, h, until="toss"))
    return not true(w, bad, h)


def other_store(net, bad):
    w, x, h = pair(net, bad)
    _, beta, chi = chosen(w, bad, h)
    x.lie["u"] = lambda u, j: np.array([y for b, c in zip(beta, chi) for y in (b, *(b * c % P))] + [0] * E)
    a = w.start(bad, h)
    del x.lie["u"]
    old = x.chains[h].mine[a].steps[a]
    x.lie["positions"] = lambda p, c: (np.array([[*a, t] for t in range(UNDER)]), old.u, old.m)
    w.batch(bad, h, w.start(bad, h))
    return not true(w, bad, h)


def other_names(net, bad, how):
    """Trees on the outputs of a batch that would fail its test, on positions named before, or on shared positions. No strong move: the judge asks only for false keys."""
    w = Wire(net, 2, (bad,), "shared")
    x, h = w.p[bad], 3 - bad
    w.setup(1, 2)
    store = w.start(bad, h)
    x.lie["star"] = lambda s, j: (s + EPS * (how == "open")) % P
    n = w.batch(bad, h, store, until="compare" if how == "open" else None)
    del x.lie["star"]
    if how == "shared":
        n = x.shared[w.shared(bad, {h: store})].toward[h].number
    n = store if how == "again" else n
    old = x.chains[h].mine[store].steps[n]
    x.lie["positions"] = lambda p, c: (np.array([[*n, t] for t in range(UNDER)]), old.u[:UNDER], old.m[:UNDER])
    w.batch(bad, h, store)
    return not true(w, bad, h)


def read_key(net, bad, how):
    w, x, h = pair(net, bad)
    store = w.start(bad, h)
    delta = w.p[h].chains[bad].theirs[store].delta
    if how == "star":
        x.lie["star"] = lambda s, j: (s + EPS) % P
        n = w.batch(bad, h, store, until="opened")
        got = peek(w, bad, h, "opened")
        return len(got) > 1 and ((job(w, bad, h, "chooser", n).V[0] - got[1][0]) % P == delta).all()
    x.lie["noise"] = lambda n: ([60 if how == "beyond" else 0, 40] + n[0][2:], n[1])
    j = job(w, bad, h, "chooser", w.batch(bad, h, store, until="seeds"))
    got = j.got[2][0] + j.v[0][:SIZE[0]].sum(0) - j.m[0, 0] if how == "beyond" else j.v[1][0] - j.v[0][0]
    return (got * inv(j.beta[0]) % P == delta).all()


def last_level(net, bad):
    w, x, h = pair(net, bad)
    x.lie["sums"] = lambda m, j: setattr(j, "parts", m) or m
    n = w.batch(h, bad, w.start(h, bad), until="trees")
    j = job(w, bad, h, "holder", n)
    for v in range(2 ** TREES):
        last = j.parts[1].copy()
        for b in range(TREES):
            e = v >> b & 1
            last[b, e] = x.padded(j.tw, b, e, j.seeds[b * DEPTH + DEPTH - 1][e], np.array([P, P]) + 1, 1)
        if tries(w, h, "trees", msg=seal(w, bad, h, "trees", n, j.parts[0], last, j.parts[2])):
            w.walk(w.rest("batch", h, bad, "seeds"), None, None, n)
            return all(a % 2 == v >> b & 1 for b, a in enumerate(job(w, h, bad, "chooser", n).alpha))


def weights_first(net, bad):
    """With the weights in hand, false sums for one tree fit the places 0, 2 and 5, each with other keys. The cheater stalls each batch whose values V miss its commitment.
    A guess of one place opens under all rules too, so the judge counts the places that fit."""
    w, x, h = pair(net, bad)
    store, first = w.start(h, bad), (np.arange(TREES) == 0)[:, None]
    for t in range(150):
        x.lie.clear()
        t % 3 or w.batch(h, bad, store)      # a true batch gives the positions for the next ones
        x.lie["sums"] = lambda m, j: setattr(j, "parts", m) or m
        n = w.batch(h, bad, store, until="trees")
        j, asked = job(w, bad, h, "holder", n), w.ask(h, "seeds", to=bad, number=n)
        c, last = x.chi(j.tw, peek(w, bad, h, "commit", asked)[0])[0], j.parts[1].copy()
        odd = kmul(c[0] - c[2], kinv((c[1] - c[0] - c[3] + c[2]) % P))
        move = (kmul(odd, c[1] - c[0]) - c[0]) % P
        d = [kmul(move + c[5], kinv((c[4] - c[5]) % P)), odd]      # added to the sums of the even and of the odd leaves
        last[0] = (last[0] + d) % P
        w.ask(h, "trees", msg=seal(w, bad, h, "trees", n, j.parts[0], last, (j.parts[2] + EPS * first) % P))
        x.lie["V'"] = lambda V, _: (V + move * first) % P
        w.walk(w.rest("batch", h, bad, "pledge"), "compare", asked, n)
        if (peek(w, bad, h, "compare")[0] != (j.V + move * first) % P).any():
            w.ask(h, "drop", to=bad, number=n)
            continue
        w.walk(w.rest("batch", h, bad, "compare"), None, w.msg, n)
        at, p = np.arange(SIZE[0])[:, None], job(w, h, bad, "chooser", n)
        keys = [(j.v[0][:SIZE[0]] + (at == l ^ 1) * d[1 - l % 2] - (at == l) * (EPS + d[1 - l % 2])) % P for l in range(SIZE[0])]      # the keys that fit a prover at l
        fits = {y.tobytes() for y in keys if ((dot(c, y) - j.Y[0] - j.V[0] - move) % P == 0).all()}
        held = (p.v[0][:SIZE[0]] + (at == p.alpha[0]) * p.beta[0] * j.delta) % P
        return w.p[h].chains[bad].mine[store].steps[n].ended and len(fits) == 3 and held.tobytes() in fits


def wide_values(net, bad):
    """Values above P. No strong move: they reduce to the true ones."""
    w, x, h = pair(net, bad)
    x.lie["star"] = lambda s, j: s + P
    w.batch(bad, h, w.start(bad, h))
    return not true(w, bad, h)


def skipped(net, bad):
    w, x, h = pair(net, bad)
    n = w.start(bad, h, until="toss")
    w.ask(h, "test", msg=seal(w, bad, h, "test", n, np.zeros(E, I8), np.zeros((COLS, E), I8)))
    return True


# Links.
def links(net, how):
    w = Wire(net, 2)
    if how == "number":
        w.named(1, 2), w.base(1, 2), w.run(1, 2)
        w.ask(1, "grow", to=2, num=1)
    elif how == "direction":
        w.setup(1, 2)
    else:
        x, y = w.ask(1, "open", to=2), w.ask(2, "open", to=1)
        for t in range(2):
            if t and how == "own":
                w.ask(1, "open", to=2), w.ask(2, "open", to=1)
            w.ask(1, "call", to=2, value=y, own=x), w.ask(2, "call", to=1, value=x, own=y)
            w.base(1, 2)
    return net.twice()


def bent(net, at):
    w = Wire(net, 2)
    w.setup(1, 2)
    n = w.start(1, 2, until="cols")
    ct, at8 = w.msg["ct"], 8 * (UNDER + E) * at
    w.ask(2, "cols", msg=dict(w.msg, ct=ct[:at8] + bytes([ct[at8] ^ 1]) + ct[at8 + 1:]))
    delta = job(w, 2, 1, "chooser", n).delta
    w.walk(w.rest("start", 1, 2, "toss"), "test", None, n)
    return (tries(w, 2, "test", msg=w.msg) is None) == keybits(delta)[at]


def moved(net, how):
    w = Wire(net, 2)
    w.setup(1, 2)
    store = w.start(1, 2)
    w.batch(1, 2, store)
    a = w.batch(1, 2, store, until="bound")
    first = w.msg
    b = w.batch(1, 2, store, until="bound")
    w.ask(1, "bound", msg=first if how == "again" else dict(first, step=("bound", b)))
    how == "again" and w.ask(1, "bound", msg=first)
    w.walk(w.rest("batch", 1, 2, "values"), None, None, b)
    return net.twice() or not true(w, 1, 2)


# Shared batches of the honest prover 1.
def three(net, bad):
    w = Wire(net, 3, bad, "shared")
    stores = {}
    for j in (2, 3):
        w.setup(1, j)
        stores[j] = w.start(1, j)
        w.batch(1, j, stores[j])
    return w, stores


def shared_noise(net, how):
    w, st = three(net, (2,))
    name = w.ask(1, "share")
    close = lambda: w.ask(1, "close", name=name)
    w.batch(1, 3, st[3], name=name)
    if how == "late":
        close()
        n, got = read(w, 1, 2, st[2], name=name)
    elif how == "open":
        false_sum(w.p[2])
        n = w.batch(1, 2, st[2], until="values", name=name)
        close()
        got = places(job(w, 2, 1, "holder", n), peek(w, 2, 1, "compare", w.ask(1, "values", to=2, number=n))[0])
    else:
        n, got = read(w, 1, 2, st[2], name=name)
        how == "again" and w.batch(1, 2, st[2], name=name)
        how == "set-up" and w.ask(1, "open", to=2)
        how == "fail" and tries(w, 1, "opened", msg=seal(w, 2, 1, "opened", n, bytes(W)))
        close()
    return w.p[1].shared[name].closed and got == w.p[1].shared[name].noise[0]


def two_verifiers(net, how):
    w, st = three(net, (2, 3))
    how == "positions" and w.shared(1, st)
    x = w.p[1].shared[w.shared(1, st)]
    a, b = (job(w, j, 1, "holder", x.toward[j].number) for j in (2, 3))
    return [ratio(c - d, s - t) for c, d, s, t in zip(a.chi, b.chi, a.star, b.star)] == x.noise[0]


def name_again(net):
    w = Wire(net, 2, (1,), "shared")
    w.setup(1, 2)
    store = w.start(1, 2)
    w.batch(1, 2, store)
    name = w.shared(1, {2: store})
    old, w.p[1].lie["name"] = w.p[2].chains[1].names[name], lambda x: name
    w.shared(1, {2: store})
    return w.p[2].chains[1].names[name] != old


def honest(count, form):
    def run(net):
        w = Wire(net, count, (), form)
        for a in w.p:
            for b in w.p:
                a < b and w.setup(a, b)
        for a in w.p:
            st = {b: w.start(a, b) for b in w.p if b != a}
            for b in st:
                [w.batch(a, b, st[b]) for _ in range(3)]
                w.ask(a, "drop", to=b, number=w.batch(a, b, st[b], until="opened"))
                w.batch(a, b, st[b])
            if form == "shared":
                x = w.p[a].shared[w.shared(a, st)]
                if any(((y.m + scal(x.u, w.p[b].chains[a].theirs[y.store].delta) - w.p[b].chains[a].theirs[y.store].steps[y.number].k) % P).any() for b, y in x.toward.items()):
                    return False
        return all(true(w, a, b) for a in w.p for b in w.p if a != b) and not net.refused and not net.twice()
    return run


TABLE = [
    ("unseen bytes", "A, unseen bytes in steps 1 to 3: Delta shows", both(known_bytes)),
    ("draw index", "A, a draw names its index: the choices of a run show", one(both_seeds, "equal")), ("draw index", "A, the same: the values of a start show", both(start_answers, "equal")),
    ("counts hidden", "A, no count of rejected values shows: bits of Delta show", both(counted)), ("restart", "A, a restart ends each chain: the places of a batch show", both(after_stall, "restart")),
    ("own value", "A, the own value in the label: a pad serves twice", one(links, "own")), ("value once", "A, it serves one label: the same", one(links, "once")),
    ("number", "A, the number from the own count: the same", one(links, "number")), ("direction", "A, the direction: the same", one(links, "direction")),
    ("tag", "A, the tag on a link: a verdict shows a bit of Delta", [play(bent, t) for t in range(4)]),
    ("tweaks", "B, tweaks: the values of a start show", one(equal_trees)), ("fresh roots, tweaks", "B, fresh roots and tweaks together: Delta shows", both(read_key, "roots")),
    ("once", "B, corrections of a run once: its key shows", both(false_rows, "again")), ("once", "B, corrections of a start once: a store ends on false columns", both(false_columns, "again")),
    ("once", "B, seeds of a batch once: its places show", both(seeds_twice)),
    ("base proof", "B, the proof of the base transfers: the choices of a run show", one(both_seeds, "keys")),
    ("trees wait", "B, the next trees follow the end of a run: its key shows", both(early_trees)), ("seed waits", "B, the seed of a run follows the corrections: the same", both(false_rows, "seed")),
    ("run check", "B, the check of a run by columns: the same", both(false_rows, "whole")), ("holder ended", "B, a slot of a run that has ended: the same", both(false_rows, "early")),
    ("answer once", "B, one answer in a run: its choices show", both(many_seeds)), ("run masks", "B, masks of a run: parities of the choices show", both(parities)),
    ("ends", "B, a failed check ends the chain: 12 bits of a key show", both(tried_digits)), ("ends", "B, the same: 10 bits of Delta show", both(tried_bits)),
    ("ends, new key", "B, this end and a new Delta for each start: Delta shows", both(bit_by_bit)),
    ("slot once", "B, the chooser takes the next slot: Delta shows", both(named_slot)), ("number unused", "B, the holder takes a slot once: the values of a start show", both(slot_twice)),
    ("start seed waits", "B, the seed of a start follows the corrections: a store ends on false columns", both(false_columns, "seed")),
    ("column test", "B, the test of each column: the same", both(false_columns, "plain")),
    ("start once", "B, one answer in a start: its values show", both(start_answers, "again")), ("start masks", "B, masks of a start: a sum of its values shows", both(start_answers, "masks")),
    ("new noise", "B, new noise after a stall: the places of a batch show", both(after_stall, "noise")), ("new positions", "B, new positions after a stall: the same", both(after_stall, "positions")),
    ("steps ended", "B, positions from steps that have ended at the prover: seven places or more show", both(open_outputs)),
    ("store ended", "B, a start that has ended at the verifier: a batch ends on false columns", both(open_start)), ("one store", "B, one store: a batch ends under the key of another", both(other_store)),
    ("all leaves", "B, the sum over all leaves: Delta shows", both(read_key, "beyond")), ("last pads", "B, no verdict at the last level: a bit of each place shows", both(last_level)),
    ("seeds wait", "B, the seeds of a batch follow the sums: a batch ends on sums that fit three places with unlike keys", both(weights_first)),
    ("V waits", "B, the values follow the commitment: the places of a batch show", both(fitted, "early")), ("commit once", "B, one commitment: the same", both(fitted, "again")),
    ("opening", "B, the opening fits: the same", both(fitted, "salt")), ("V equal, hide values", "B, equal values, and only the salt leaves: Delta shows", both(read_key, "star")),
    ("add open", "E, no verifier joins after the close: the places of a shared batch show", one(shared_noise, "late")), ("add once", "E, once for each verifier: the same", one(shared_noise, "again")),
    ("close ends", "E, the close ends all other runs: the same", one(shared_noise, "open")), ("all opened", "E, all that got values have opened: the same", one(shared_noise, "silent")),
    ("ended counts", "E, also a verifier whose chain has ended: the same", one(shared_noise, "set-up")),
    ("private under trees", "E, private positions under trees: the same", one(two_verifiers, "positions")), ("name new", "E, a name is new on its chain: it points to a later batch", one(name_again)),
]
IDLE = [
    ("number once", "each number once at the receiver", one(moved, "again")), ("tag step", "the step in the tag", one(moved, "step")), ("form", "ranges of values on a link", both(wide_values)),
    ("roles", "roles from the numbers", one(both_roles)), ("order", "the order of messages alone", both(skipped)), ("open job", "the refusal of late messages for a dropped batch", both(after_stall, "dropped")),
    ("trees", "the check of the trees", both(bent_tree)), ("choices ended", "the end of the run before, at the next holder", both(early_choices, "prune")),
    ("chooser ended", "the end of a run at the chooser", both(early_choices, "slot")), ("new key", "a new Delta alone", both(bit_by_bit)), ("fresh roots", "fresh roots alone", both(read_key, "roots")),
    ("positions ended", "ended batches under trees, at the verifier", both(other_names, "open")), ("never named", "new names under trees, at the verifier", both(other_names, "again")),
    ("private names", "private names under trees, at the verifier", both(other_names, "shared")),
    ("hide values", "the hidden values alone", both(read_key, "star")),
    ("new weights", "new weights for each verifier", one(two_verifiers, "weights")), ("fail drops", "the drop at a failed opening", one(shared_noise, "fail")),
]
HONEST = [honest(2, "pairwise"), honest(3, "pairwise"), honest(3, "shared")]
