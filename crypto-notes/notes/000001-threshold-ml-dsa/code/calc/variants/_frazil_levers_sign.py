"""Parts 4 and 5 of frazil_levers_toy.py, which runs this text."""
print("4. Signing")


def magnitudes(tab, count, k=17, g=64, d=5):
    """The rule of part 1 in the clear."""
    part, level = FL.shallow(tab, k), lambda n, hi: np.minimum(rng.geometric(0.5, n), hi) - 1
    rows, below = np.array(list(part["rows"].values())), np.array(list(part["deep"].values()))
    G = level(count, k + 1)
    m, deep = rows[np.minimum(G, k - 1), rng.integers(0, rows.shape[1], count), rng.integers(0, 2, count)].reshape(-1, g), (G == k).reshape(-1, g)
    coins = np.concatenate([below[level(len(m) * d, len(below)), rng.integers(0, below.shape[1], len(m) * d)].reshape(-1, d), np.zeros((len(m), 1), int)], 1)
    return np.where(deep, np.take_along_axis(coins, np.minimum(deep.cumsum(1) - deep, d), 1), m).ravel()


def split(total, count, m):
    a = rng.integers(0, m, (count, len(total)))
    a[-1] = (total - a[:-1].sum(0)) % m
    return a


class Attempt:
    def __init__(a, C, K, whole=True, bits=8, same=True):
        n = C.n + 1
        a.x = (2 * np.concatenate([magnitudes(T1, 1280), magnitudes(T2, 1536)]) + 1) * (1 - 2 * rng.integers(0, 2, 2816))      # twice the nonce
        r = rng.integers(0, 2 ** n, (C.pieces, 256))
        e = (K.u(a.x - (not whole)) - r.sum(0)) % 2 ** n      # the control leaves out the constant 1
        coin = rng.integers(0, 2 ** n, r.shape) if C.form == 2 else 2 ** (n - 1) + 0 * r
        a.u = (scaled(r, 2 ** n, C.m0, coin).sum(0) + scaled(e, 2 ** n, C.m0, 2 ** (n - 1) + 0 * e)) % C.m0
        if C.form == 2:
            g = rng.integers(0, C.P, (C.pieces, 128))
            e = (C.g * K.gam - g.sum(0)) % C.P
            a.gam, a.kit = (scaled(g, C.P, C.m0, rng.integers(0, C.P, g.shape)).sum(0) + scaled(e, C.P, C.m0, C.P // 2 + 0 * e)) % C.m0, kit(C)
        else:
            a.gam = C.g * K.gam % C.P
        a1, a2 = split(C.k1 * a.x[:1280], C.T1, 2 ** n), split(C.k2 * a.x[1280:], C.T2, 2 ** (n - 1))
        a.mu = rng.integers(0, Q, 1280)
        m1, m2 = split(a.mu, C.T1, Q), split(K.A.times(a.mu), C.T2, Q)
        y = np.rint(Q * a1 / 2 ** n + rng.normal(0, C.V1 ** .5, a1.shape)).astype(np.int64)
        yp = np.rint(Q * a2 / 2 ** (n - 1) + rng.normal(0, C.V2 ** .5, a2.shape)).astype(np.int64)
        a.e = cut_sum(y - m1, bits)[0]
        a.w, a.wide = rd((cut_sum(yp + m2, C.r)[0] + K.A.times(a.e if same else (y - m1).sum(0) % Q)) % Q), centre((a.mu + a.e) % Q, Q).std()      # the control reads the whole terms in w

    def T(a, C, c, w): return (int(c @ a.u) + sum(int(i) * int(j) for i, j in zip(w, a.gam))) % C.m0


def kit(C):
    m = rng.integers(0, C.m0, C.pieces)
    rho, o, (lo, hi) = int(scaled(m, C.m0, 2 ** RING, rng.integers(0, C.m0, m.shape)).sum()), int(rng.integers(2 ** RING)), C.coin(rng)
    e = (o - lo - rho) % 2 ** RING
    return (int(m.sum()) + (C.m0 * e + 2 ** (RING - 1) >> RING)) % C.m0, C.bits_of(o, hi)


def sign(C, name, count, bits=8):
    K, pool, ok, refused, tests, passed, gap = Key(rng), [], 0, 0, 0, 0, 0
    for i in range(count):
        msg, done = b"m%d" % i, False
        mu = message_representative(K.pk, msg)
        while not done:
            pool += [Attempt(C, K, bits=bits) for _ in range(9 - len(pool))]
            order, pool, coin = pool, [], rng.bytes(64)
            for j, a in enumerate(order):
                pub, w1, ct, c, w = K.pick(mu, a.w, coin + bytes([j]))
                r, verdict = a.kit if C.form == 2 else kit(C)
                v, nu = (a.T(C, c, w) + r) % C.m0, times(c, K.s)
                gap = max(gap, abs(((a.T(C, c, w) / C.m0 + C.theta(a.x / 2, nu) / C.L + .5) % 1 - .5) * C.L))
                tests += 1
                if verdict[C.first(v) if C.form == 3 else C.arc(C.walk(v))]:
                    passed += 1
                    sig = K.finish(msg, (a.mu + nu[:1280]) % Q + a.e + pub, w1, ct, c)
                    ok, refused, done, pool = ok + bool(sig), refused + (sig is False), bool(sig), order[j + 1:]
                    break
    b = Attempt(C, K, whole=False)
    pub, w1, ct, c, w = K.pick(mu, b.w, coin)
    off = abs(((b.T(C, c, w) / C.m0 + C.theta(b.x / 2, times(c, K.s)) / C.L + .5) % 1 - .5) * C.L)
    check(f"{name}: {ok} of {count} verify, {refused} refused; terms of {bits} bits, width {a.wide:.0f}, test {passed / tests:.3f}, format {count / passed:.3f}; "
          f"T meets theta within 2^{log2(gap):.1f} nat (margin 2^{log2(C.margin):.1f}); control, with no constant in u: 2^{log2(off):.1f}", ok == count and not refused and gap < C.margin < off and count / passed > 0.92 and abs(passed / tests - (0.584 if C.form == 3 else 0.497)) < 4 * sqrt(.25 / tests))


sign(Consts(3, 1, 2, 3, 4, 11), "3 of 4, three rounds", 300)
sign(Consts(3, 3, 5, 7, 120, 11), "7 of 10, three rounds", 300)
sign(Consts(2, 4, 7, 9, 715, 12, primes=SMALL), "9 of 13, two rounds on row 2", 200)
sign(Consts(3, 1, 2, 3, 4, 11), "3 of 4, three rounds", 100, 6)
C, K, got = Consts(3, 1, 2, 3, 4, 11), Key(rng), []
for same in (True, False):
    got.append(0)
    for i in range(30):      # with no test
        a = Attempt(C, K, same=same)
        pub, w1, ct, c, w = K.pick(message_representative(K.pk, b"m"), a.w, rng.bytes(65))
        got[-1] += bool(K.finish(b"m", (a.mu + times(c, K.s)[:1280]) % Q + a.e + pub, w1, ct, c))
check(f"one e in the commitment and in the response: {got[0]} of 30 have the format; control, the whole terms in the commitment: {got[1]} of 30", got[0] > 24 and got[1] == 0)

print("5. The index first, among four holders with one cheater")
import _moulin_tables_points as MP      # noqa: E402


class Late(MP.Party):
    def body(s, L, i, parts):
        """The body of the parent with eight zero bytes in front of the point, under the lock. It is cut behind them, and the rest is kept back."""
        d, ch, head, k1, n = L["d"], L["ch"], MP.ser(parts), s.keys(L["pos"][i][1] or L["pos"][i][0])[1], tag(s.W)
        whole = super().body(L, i, parts)
        locked = under(bytes(n) + under(under(whole, "body", d, i, ch)[len(head):], "lock", d, i, s.j, k1), "lock", d, i, s.j, k1)
        whole = under(head + locked, "body", d, i, ch)
        L.setdefault("rest", {})[i] = whole[len(head) + n:] if "chain" not in s.W.drop else locked[n:]
        return whole[:len(head) + n]

    def respond(s, coin, i, key):
        if coin not in s.lists:
            return None
        out = s.lists[coin]["rest"][i]
        return out if s.reclaim(coin, i, key) else s.close(coin) if "close" not in s.W.drop else None      # a false showing closes the list


class Asks(MP.Coordinator):
    points = made = 0

    def response(c, R, i, keys):
        d, got = R["bodies"][i]["d"], R["opened"][i]
        if any(x != MP.flow(len(x), "lock", d, i, j, keys[j]) for j, (_, x) in got.items()):
            return None
        R["rounds"], R["shown"], sent = R["rounds"] + 1, True, {j: c.W.p[j].respond(R["coin"], i, keys[j]) for j in got}
        if None in sent.values():
            return None
        c.points, R["opened"][i] = c.points + 1, {j: (None, under(c.point(R, i, j, x, keys[j]), "lock", d, i, j, keys[j])) for j, x in sent.items()}
        return super().response(R, i, keys)

    def point(c, R, i, j, rest, key):
        """The bytes of the point, from the rest of both streams."""
        d, sent = R["bodies"][i]["d"], len(R["bodies"][i]["of"][j])
        rest = rest if "chain" in c.W.drop else under(bytes(sent) + rest, "body", d, i, R["ch"][j])[sent:]
        return under(bytes(tag(c.W)) + rest, "lock", d, i, j, key)[tag(c.W):]

    def sign(c, S_, msg, pool, width=2, size=5):
        rounds, three = 0, c.W.form == 3
        while True:
            c.made += size - len(pool)
            pool = pool + c.prepare(size - len(pool))
            R, at, hit = c.start(S_, msg, pool), 0, None
            assert not three or c.step(R, width)
            while at < size and "shown" not in R:
                assert c.step(R, min(width, size - R["at"]))
                while at in R["bodies"] and "shown" not in R:
                    hit, at = at if c.open(R, at) else None, at + 1
            rounds += R["rounds"]
            pool = [(a, k if i >= R["at"] or not k else c.W.new("kit")) for i, (a, k) in enumerate(pool) if hit is not None and i > hit]
            sig = c.W.K.finish(msg, R["z"][hit], *c.pick(R, hit)[1:4]) if hit is not None else None
            assert sig is not False      # the stock verifier refuses nothing that has the format
            if sig:
                return rounds, pool


under, tag = lambda x, *key: MP.xor(x, MP.flow(len(x), *key)), lambda W: 8 * ("tag" not in W.drop)


def world(form, drop, seed):
    W = MP.World(form, 4, 1, 3, {1}, seed, drop, KEY)
    for p in W.p.values():
        p.__class__, p.approved = Late, {b"m%d" % i for i in range(99)}
    return W, Asks(W)


def honest(form, drop, count):
    W, c = world(form, drop, 3)
    pool, rounds = [], 0
    for i in range(count):
        r, pool = c.sign(tuple(j for j in W.all if j != 1 + i % 4), b"m%d" % i, pool)
        rounds += r
    return (c.made - len(pool)) / count, rounds / count, c.points / count


def equations(W, new, old, dc):
    """What the point of one more party under a second challenge shows of s1, beside a release and the points of the cheater."""
    m, rest = 0, (new[1] - old) % Q
    for t, at in enumerate(W.lanes):
        l = MP.lagrange(at, W.lanes, Q, new[0])
        m = (m + rotations(dc)[t::2] * (l * MP.lagrange(at, (at, 1), Q, new[0]) % Q)) % Q
        rest = (rest - times_q(dc, W.p[1].lanes[t])[t::2] * (l * MP.lagrange(1, (at, 1), Q, new[0]) % Q)) % Q
    return m, rest.reshape(5, 128).T


found = lambda eq: int((centre(solve(*(np.concatenate(x) for x in zip(*eq))).T.ravel(), Q) == KEY.s[:1280]).sum())


def dead(drop, seed):
    """True coins only. The first position of a list passes, one signer is shown its key and frees the second attempt, which passes in another list. The other signer then responds at the dead position."""
    W, c = world(2, drop, seed)
    eq, SB, SA = [], (1, 2, 3), (1, 2, 4)
    while len(eq) < 2:
        B = c.start(SB, b"m0", c.prepare(2))
        assert c.step(B, 2)
        got, c.response = {j: c.unwrap(B, 0, j) for j in SB}, lambda R, i, keys: R.update(k1=keys)      # reads the keys and shows nothing yet
        c.open(B, 0)
        del c.response
        if any(x != MP.flow(len(x), "lock", B["bodies"][0]["d"], 0, j, B["k1"][j]) for j, (_, x) in got.items()):
            for j in (2, 3):
                W.p[j].close(B["coin"])
            continue
        assert W.p[2].respond(B["coin"], 0, B["k1"][2]) is not None
        A = c.start(SA, b"m1", B["pos"][1:])
        if not (A and c.step(A, 1) and c.open(A, 0)):
            W.p[3].close(B["coin"])
            continue
        old, key = sum(MP.lagrange(j, SA, Q, 3) * p % Q for j, p in A["points"].items()) % Q, A["keys"][0][3]
        new = np.frombuffer(c.point(B, 1, 3, W.p[3].respond(B["coin"], 1, key), key), np.int64) % Q      # the showing is accepted
        eq.append(equations(W, (3, new), old, c.pick(B, 1)[3] - c.pick(A, 0)[3]))
    return found(eq)


def absent(drop, seed):
    """An answered attempt is listed at the absent party on a false coin, and the party is shown its accept key, which the bundles have shown."""
    W, c = world(2, drop, seed)
    eq, S0 = [], (1, 2, 3)
    while len(eq) < 2:
        R = c.start(S0, b"m0", c.prepare(1))
        if not (c.step(R, 1) and c.open(R, 0)):
            continue
        old, key = sum(MP.lagrange(j, S0, Q, 4) * p % Q for j, p in R["points"].items()) % Q, R["keys"][0][4]
        R2 = c.start((1, 2, 4), b"m1", R["pos"], only=(4,))
        c.step(R2, 1)
        new = np.frombuffer(c.point(R2, 0, 4, W.p[4].respond(R2["coin"], 0, key), key), np.int64) % Q
        eq.append(equations(W, (4, new), old, c.pick(R2, 0)[3] - c.pick(R, 0)[3]))
    return found(eq)


def told(form, drop=(), count=24):
    """With no zero bytes, on lists of two positions. In two rounds a coordinator that holds no keys of a signer takes the keys of the first position for reject keys and tests the form of the next body.
    In three rounds, at 256 bits, each string of 32 bytes is a term, so it has no such test. In both forms it then shows its keys for accept keys. After a false showing it goes on
    at the second position, and then it lists the second attempt again. Gives the refused positions, those at which the test tells b, and for true and for false showings how many there are,
    how many give a response, how many responses come from the second position, and after how many the new list is taken."""
    W, c = world(form, ("tag",) + drop, 4)
    refused, right, after = 0, 0, {True: [0] * 4, False: [0] * 4}
    for _ in range(count):
        R = c.start((1, 2, 3), b"m0", c.prepare(2))
        assert c.step(R, 2) and (form == 2 or c.step(R, 0))
        c.response = lambda R, i, keys: R.update(k1=keys, at0=dict(R["ch"]))      # reads the keys and shows nothing yet
        c.open(R, 0)
        del c.response
        b = W.p[2].keys(R["pos"][0][1] or R["pos"][0][0])[1] == R["k1"][2]      # the judge
        refused, right = refused + (not b), right + (form == 2 and b != all(0 <= x.min() and x.max() < 64 for j in R["S"] for x in c.unwrap(R, 1, j)[0]))
        R["ch"], at1 = R["at0"], R["ch"]
        z = c.response(R, 0, R["k1"])
        R["ch"] = at1
        second = z is None and c.open(R, 1)
        again = c.start((1, 2, 3), b"m1", [(R["pos"][1][0], W.new("kit") if form == 3 else None)])
        after[b] = [x + y for x, y in zip(after[b], (1, z is not None, bool(second), again is not None))]
    return refused, right, after[True], after[False]


KEY = Key(np.random.default_rng(77))
for form, count in ((3, 16), (2, 8)):
    x = honest(form, (), count)
    check(f"a key of {form} rounds, signer sets that change: {count} of {count} verify; %.2f attempts, %.2f rounds and %.2f points for a signature" % x, x[0] < 3 and x[2] < 1.3)
y = honest(3, ("tag",), 16)
check("control: with no zero bytes, in three rounds, a coordinator that shows at the first position of lists of five takes %.2f attempts and %.2f rounds" % y[:2], y[0] > 3)
x, y, fits = told(2), told(3), log2(prod(SMALL)) - 32 + 2 * sum(ceil(256 / log2(p)) * log2(p) - 264 for p in SMALL)
check(f"with no zero bytes the form of the next body tells b in two rounds, at {x[1]} of 24 positions, {x[0]} of them refused (in the bytes of specs/frazil.md, section 7, a body under a false chain has this form with chance 2^{fits:.0f})", x[1] == 24 and 0 < x[0] < 24)
z = told(2, ("close",))[3], told(3, ("close",))[3]
check(f"a false showing spends the list: showings, responses, responses from the second position and new lists on its attempt are {x[2]} and {y[2]} on true keys in two and three rounds, and {x[3]} and {y[3]} on false ones; "
      f"control, if a false showing closes nothing, {z[0]} and {z[1]}", all(r[2][0] == r[2][1] == r[2][3] > 0 and r[3][0] and r[3][1:] == [0, 0, 0] for r in (x, y)) and min(r[2] for r in z) > 2)
x, y = ([absent(drop, seed) for seed in (1, 2, 3)] for drop in ((), ("chain",)))
check(f"a key of two rounds, Respond at an absent party on a false coin: coefficients of s1 from two releases {x}; control, with the point under its lock only {y}", max(x) < 9 and y == [1280] * 3)
x, y, z = ([dead(drop, seed) for seed in (1, 2, 3)] for drop in ((), ("chain",), ("reject key",)))
check(f"the same key, Respond at a dead position on true coins: {x}; controls, with the point under its lock only {y}, and with no reject key in the chain {z}", max(x) < 9 and y == z == [1280] * 3)
