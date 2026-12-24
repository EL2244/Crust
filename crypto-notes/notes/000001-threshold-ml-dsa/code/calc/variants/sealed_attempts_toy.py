"""Sealed attempts: a dealer, parties with seeds, marks and records, a store, and attacks on dropped rules.

Run: python3 sealed_attempts_toy.py   (about two minutes)
Real: ML-DSA-65, slots, tables and sums at p = 397, J = 21 and words of 23 values, tags, digests, marks and records.
Ideal: the channel for seeds, and the streams, which come from a generator keyed by seed and attempt. Tables and registers are variables.
Left out: the last number, requests of several attempts and the tests on encodings.
All parties are honest, and a play reads messages, the store and t, which the model of the proof publishes. The plays on false sums
are counted on the attempts that fail, and one of them is told the windows.
A key counts as found if it signs a new message for OpenSSL's verifier. The last play is on the form with Shamir shares
(ideas/test-hidden/sealed-attempts.md, Limits), with eight corrupt parties, on its last step and with an ideal verdict.
"""
import hashlib
import sys

import numpy as np
from _fips204 import *
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

p, WORD, J, M20 = 397, 23, 21, 1 << 20
SHIFTS = np.arange(-BETA, BETA + 1)
enc = lambda x: x if isinstance(x, bytes) else x.astype("<i8").tobytes() if isinstance(x, np.ndarray) else repr(x).encode()
G = lambda *a, n=32: hashlib.shake_256(b"".join(len(enc(x)).to_bytes(4, "little") + enc(x) for x in a)).digest(n)
gen = lambda *a: np.random.default_rng(list(G(*a)))
xor = lambda *a: np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in a]).tobytes()
low = lambda r: centre(r % Q - high_bits(r) * 2 * G2)
mulq = lambda c, v: intt(ntt(c) * ntt(v) % Q)
row = lambda s, i: np.concatenate([-s, s])[256 + i - np.arange(256)]
unpack4 = lambda b: np.stack([np.frombuffer(b, np.uint8) & 15, np.frombuffer(b, np.uint8) >> 4], 1).reshape(K, 256).astype(np.int64)


def times(c, v):
    """c v over the integers."""
    both = np.concatenate([-v, v], axis=-1)
    return sum(c[i] * both[..., 256 - i:512 - i] for i in np.flatnonzero(c))


def solve(A, y, m):
    """The solution of A x = y modulo the prime m, or None below full column rank."""
    a = np.concatenate([A % m, y[:, None] % m], axis=1)
    for c in range(A.shape[1]):
        r = np.flatnonzero(a[c:, c])
        if not len(r):
            return None
        a[[c, c + r[0]]] = a[[c + r[0], c]]
        a[c] = a[c] * pow(int(a[c, c]), -1, m) % m
        f = a[:, c].copy()
        f[c] = 0
        a = (a - f[:, None] * a[c]) % m
    return a[:A.shape[1], -1]


def accepts(pk, msg, tilde, z, w1, t1, A):
    near = (intt(mat(A, ntt(z))) - mulq(sample_in_ball(tilde), t1 << D)) % Q
    h = high_bits(near) != w1
    if np.abs(z).max() >= G1 - BETA or h.sum() > OMEGA:
        return False
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(tilde, z, h), msg)
        return True
    except Exception:
        return False


class Key:
    def __init__(o, label):
        g = gen("key", label)
        o.rho, o.s = g.bytes(32), g.integers(-4, 5, (L + K, 256))
        o.A = expand_a(o.rho)
        o.t = (intt(mat(o.A, ntt(o.s[:L]))) + o.s[L:]) % Q
        o.t1 = power2round(o.t)[0]
        o.pk = pk_encode(o.rho, o.t1)

    def forged_by(o, s1):
        """The judge: s1 and the public key alone sign a new message."""
        if s1 is None or np.abs(s1).max() > 100:
            return False
        g, mu = gen("forge"), message_rep(o.pk, b"never approved")
        for _ in range(200):
            y = g.integers(-G1 // 2, G1 // 2, (L, 256))
            w1 = high_bits(intt(mat(o.A, ntt(y))))
            tilde = challenge(mu, w1)
            if accepts(o.pk, b"never approved", tilde, y + times(sample_in_ball(tilde), s1), w1, o.t1, o.A):
                return True
        return False


def values(seed, name, a):
    g = gen(seed, name, a)
    return dict(k=g.bytes(32), a=g.integers(0, p, (J, 256)), r=g.integers(0, p, J), D=g.integers(0, p, (J, WORD)), u=g.integers(0, p, (256, WORD)),
                u0=g.integers(0, p, WORD), y=g.integers(0, M20, (L, 256)), tab=g.integers(0, p, (J, p, WORD), dtype=np.int16))


key_share = lambda seed, name: gen(seed, name, "key").integers(0, M20, (L, 256))


class Dealer:
    def __init__(o, key, T, number=1, drop=()):
        o.key, o.name, o.drop, o.dealt, o.true = key, (key.pk, number, T), drop, set(), {}
        o.seeds = [G("seed", key.s, o.name, i) for i in range(T)]
        o.header = (key.s[:L] - sum(key_share(x, o.name) for x in o.seeds)) % M20

    def deal(o, a, fault=0):
        """The entry of attempt a. A fault changes the dealer's draws and leaves the seeds alone."""
        need(a not in o.dealt or "one entry" in o.drop, "dealt before")
        o.dealt.add(a)
        g, s = gen("draws", o.key.s, o.name, a, fault), o.key.s
        while True:
            y = G1 - g.integers(0, M20, (L, 256))
            w = intt(mat(o.key.A, ntt(y)))
            near = [(row(s[i], j), np.abs(y[i, j] + SHIFTS) < G1 - BETA) for i, j in zip(*np.nonzero(np.abs(y) >= G1 - 2 * BETA))]
            near += [(row(s[L + i], j), np.abs(low(w[i, j] - SHIFTS)) < G2 - BETA) for i, j in zip(*np.nonzero(np.abs(low(w)) >= G2 - 2 * BETA))]
            if len(near) <= J:
                break
        near = near[:1] if "all slots, first kept" in o.drop else near
        near = sorted(near, key=lambda n: n[1].sum())[:1] if "all slots, narrowest kept" in o.drop else near
        near += [(np.zeros(256, np.int64), np.ones(len(SHIFTS), bool))] * (J - len(near))
        near = [near[j] for j in g.permutation(J)]
        X = [values(x, o.name, a) for x in o.seeds]
        S = lambda n, m=p: sum(x[n].astype(np.int64) for x in X) % m
        rows, r, Dl, pieces, tab = np.array([n[0] for n in near]) % p, S("r"), S("D"), g.integers(0, p, (J, WORD)), g.integers(0, p, (J, p, WORD))
        for j in range(J):
            tab[j, (SHIFTS[near[j][1]] + r[j]) % p] = pieces[j]
        k, kappa = xor(*[x["k"] for x in X]), pieces.sum(0) % p
        ct = xor(pack(high_bits(w), 4), G("pad", k, o.name, a, n=768))
        o.true[a] = dict(y=y, w=w, r=r, passes=[n[1] for n in near])
        return dict(ct=ct, digest=G("release", o.name, a, kappa), open=[G("open", x, o.name, a, k, ct) for x in o.seeds],
                    release=[G("release", x, o.name, a, kappa) for x in o.seeds], a=(rows - S("a")) % p, u=(rows.T @ Dl - S("u")) % p,
                    u0=(r @ Dl - S("u0")) % p, tab=(tab - S("tab")) % p, y=(y - S("y", M20)) % M20, D=0 * Dl, r=0 * r)

    def standard(o, a, c):
        """The judge's view: the verdict of the two norm tests, and z."""
        z = o.true[a]["y"] + times(c, o.key.s[:L])
        return np.abs(z).max() < G1 - BETA and np.abs(low(o.true[a]["w"] - times(c, o.key.s[L:]))).max() < G2 - BETA, z


class Refuse(Exception):
    pass


def need(holds, why):
    if not holds:
        raise Refuse(why)


def verdict(x, c, v, check=True):
    """The sum of step 3 on the values x, for one list v or for an array of lists."""
    out = x["tab"][np.arange(J), v].sum(axis=-2, dtype=np.int64)
    return (out + (c @ x["u"] + x["u0"] - v @ x["D"] if check else 0)) % p


class Party:
    """approved holds pairs of a name and a message."""

    def __init__(o, drop=()):
        o.drop, o.seed, o.mark, o.record, o.approved = drop, {}, {}, None, []

    def take(o, name, seed):
        need(name not in o.mark or "seed once" in o.drop, "name held")
        o.seed[name], o.mark[name] = seed, 0

    def open(o, name, msg, a):
        need(any(m == msg and (n == name or "approval names the set" in o.drop) for n, m in o.approved), "approval")
        need(a >= o.mark[name], "mark")
        o.mark[name] = a + 1
        o.record = dict(name=name, a=a, mu=message_rep(name[0], msg), step=1, x=values(o.seed[name], name, a))
        return o.record["x"]["k"]

    def test(o, holds, why):
        """A refusal ends the request."""
        o.record = o.record if holds else None
        need(holds, why)

    def step(o, last):
        r = o.record
        o.test(r is not None and (r["step"] == last or "step 3 once" in o.drop and (last, r["step"]) == (2, 3)), "step")
        r["step"] = last + 1
        return r

    def shifts(o, k, ct, tag):
        r = o.step(1)
        o.test(tag == G("open", o.seed[r["name"]], r["name"], r["a"], k, ct), "tag")
        r["c"] = sample_in_ball(challenge(r["mu"], unpack4(xor(ct, G("pad", k, r["name"], r["a"], n=768)))))
        return (r["x"]["a"] @ r["c"] + r["x"]["r"]) % p

    def verdict(o, v):
        o.test(v.ndim == 1 or "step 3 once" in o.drop, "step")  # an array of lists stands for as many calls
        r = o.step(2)
        return verdict(r["x"], r["c"], v, "check" not in o.drop)

    def respond(o, kappa, tag, a=None):
        r = o.step(3)
        a = a if a is not None and "attempt from the record" in o.drop else r["a"]
        o.test(tag == G("release", o.seed[r["name"]], r["name"], a, kappa), "tag")
        return (values(o.seed[r["name"]], r["name"], a)["y"] + times(r["c"], key_share(o.seed[r["name"]], r["name"]))) % M20


class World:
    """One set of T honest parties and a coordinator that holds the store."""

    def __init__(o, label, T, drop=()):
        o.key = Key(label)
        o.dealer, o.drop, o.next = Dealer(o.key, T, drop=drop), drop, 0
        o.name, o.parties = o.dealer.name, [Party(drop) for _ in range(T)]
        for party, seed in zip(o.parties, o.dealer.seeds):
            party.take(o.name, seed)
            party.approved += [(o.name, b"m"), (o.name, b"n")]

    def start(o, msg=b"m", again=None):
        """Steps 1 and 2 on a new attempt, or on an old one. Gives the attempt, its entry, c~, c, w1 and the true sums."""
        a, e = again or (o.next, o.dealer.deal(o.next))
        o.next += again is None
        k = xor(*[x.open(o.name, msg, a) for x in o.parties])
        w1 = unpack4(xor(e["ct"], G("pad", k, o.name, a, n=768)))
        tilde = challenge(message_rep(o.key.pk, msg), w1)
        c = sample_in_ball(tilde)
        v = (sum(x.shifts(k, e["ct"], t) for x, t in zip(o.parties, e["open"])) + e["a"] @ c) % p
        return a, e, tilde, c, w1, v

    def sum(o, e, c, v):
        return (sum(x.verdict(v) for x in o.parties) + verdict(e, c, v, "check" not in o.drop)) % p

    def opens(o, a, e, kappa):
        return G("release", o.name, a, kappa) == e["digest"]

    def z(o, e, c, kappa, a=None):
        return centre(sum(x.respond(kappa, t, a) for x, t in zip(o.parties, e["release"])) + e["y"] + times(c, o.dealer.header), M20)


def divide(z, c):
    return centre(intt(ntt(z) * np.array([pow(int(x), -1, Q) for x in ntt(c)]) % Q))


def show(text, play, drop):
    """Runs a play under all rules, where it must gain nothing, and with the rule dropped, where it must gain."""
    out = []
    for d in ((), drop):
        try:
            out.append(play(d) or "nothing")
        except Refuse as why:
            out.append(f"refused ({why})")
    print(f"{text}\n   all rules: {out[0]}\n   dropped ({', '.join(drop)}): {out[1]}", flush=True)
    if not out[0].startswith(("nothing", "refused")) or out[1].startswith(("nothing", "refused")):
        sys.exit("unexpected results")


def verdicts(drop, count=60):
    W, signed, apart = World("verdicts", 17, drop), 0, 0
    for _ in range(count):
        a, e, tilde, c, w1, v = W.start()
        kappa = W.sum(e, c, v)
        apart += W.opens(a, e, kappa) != W.dealer.standard(a, c)[0]
        signed += W.opens(a, e, kappa) and accepts(W.key.pk, b"m", tilde, W.z(e, c, kappa), w1, W.key.t1, W.key.A)
    return f"{apart or 'nothing: 0'} of {count} verdicts are not those of the two norm tests; {signed} signatures"


def false_sums(drop, told):
    """On attempts that fail, the coordinator returns false sums. Told, it moves each failing slot into its window. Else it
    lowers or raises all sums by 40."""
    W, failed, read = World("false sums", 3, drop), 0, 0
    for n in range(150):
        a, e, _, c, _, v = W.start()
        passes, z = W.dealer.standard(a, c)
        r, window = W.dealer.true[a]["r"], W.dealer.true[a]["passes"]
        if passes or not all(w.any() for w in window):
            continue
        inside = lambda j: window[j][centre(v[j] - r[j], p) + BETA]
        lie = np.array([v[j] if inside(j) else (r[j] + SHIFTS[window[j]][0]) % p for j in range(J)]) if told else (v + 40 * (-1)**n) % p
        kappa, failed = W.sum(e, c, lie), failed + 1
        read += W.opens(a, e, kappa) and bool((W.z(e, c, kappa) == centre(z, M20)).all())
    return read and f"{read} of {failed} rejected responses left"


def two_answers(drop):
    W, failed, read = World("two answers", 3, drop), 0, 0
    for n in range(150):
        a, e, _, c, _, v = W.start()
        passes, z = W.dealer.standard(a, c)
        move = 40 * (-1)**n
        first, second = W.sum(e, c, (v - move) % p), W.sum(e, c, (v - move - 1) % p)
        kappa = (first - move * (second - first)) % p
        failed += not passes
        read += not passes and W.opens(a, e, kappa) and bool((W.z(e, c, kappa) == centre(z, M20)).all())
    return read and f"{read} of {failed} rejected responses left"


def many_answers(drop):
    """Each sum runs through all 397 values. Second differences show each window, so the release key, and with z and t
    the place and the exact shift of each near coefficient. Shifts are equations on five polynomials of s2, and t gives s1."""
    W, found = World("many answers", 2, drop), [[] for _ in range(K)]
    for count in range(1, 1200):
        a, e, _, c, w1, v = W.start()
        lists = np.tile(v, (J, p, 1))
        lists[np.arange(J), :, np.arange(J)] = np.arange(p)
        sums = W.sum(e, c, lists.reshape(-1, J)).reshape(J, p, WORD)
        step = (np.roll(sums, -1, axis=1) - sums) % p
        flat = [(step[j] == np.roll(step[j], 1, axis=0)).all(axis=1) for j in range(J)]  # x - 1, x and x + 1 lie in the window
        if not all(f.any() for f in flat):
            continue
        inside = np.array([np.flatnonzero(f)[0] for f in flat])
        delta = np.array([-step[j, inside[j]] % p for j in range(J)])
        kappa = (W.sum(e, c, inside) - (v - inside) @ delta) % p
        need(W.opens(a, e, kappa), "no release key")
        z = W.z(e, c, kappa)
        rest = centre((intt(mat(W.key.A, ntt(z))) - mulq(c, W.key.t) - w1 * 2 * G2) % Q)  # LowBits(w) less the shift
        for j, f in enumerate(flat):
            size, start, fits = f.sum() + 2, np.flatnonzero(f & ~np.roll(f, 1))[0] - 1, []
            for sign, r in ((1, start + size - 1 - BETA), (-1, start + BETA)):  # the window ends at the shift beta, or starts at -beta
                shift = int(centre(np.array(v[j] - r), p))
                fits += [(i, k, shift) for i, k in np.argwhere(rest == sign * (G2 - size) - shift)]
                fits += [None for _ in np.argwhere((z + sign * (G1 - size) - shift) % M20 == 0)]
            if size < 2 * BETA + 1 and len(fits) == 1 and fits[0]:
                found[fits[0][0]].append((row(c, fits[0][1]), fits[0][2]))
        full = sorted(range(K), key=lambda i: -len(found[i]))[:L]
        if count % 20 == 0 and len(found[full[-1]]) >= 260:
            s2 = [centre(solve(np.array([x[0] for x in found[i][:260]]), np.array([x[1] for x in found[i][:260]]), Q)) for i in full]
            right = ntt(W.key.t[full] - np.array(s2))
            s1 = centre(intt(np.array([solve(W.key.A[full][:, :, k], right[:, k], Q) for k in range(256)]).T))
            return W.key.forged_by(s1) and f"the key after {count} attempts, with {J * p + 1} answers on each and t in full"


def signed(drop):
    W = World("twice", 3, drop)
    while True:
        a, e, _, c, _, v = W.start()
        kappa = W.sum(e, c, v)
        if W.opens(a, e, kappa):
            return W, a, e, c, kappa, W.z(e, c, kappa)


def seed_again(drop):
    W, a, e, c, kappa, z = signed(drop)
    for party, seed in zip(W.parties, W.dealer.seeds):  # the network delivers the recorded seeds once more
        party.take(W.name, seed)
    _, _, _, c2, _, v2 = W.start(b"n", (a, e))
    W.sum(e, c2, v2)
    return W.key.forged_by(divide(z - W.z(e, c2, kappa), c - c2)) and "the key"


def old_attempt(drop):
    W, a, e, c, kappa, z = signed(drop)
    _, e2, _, c2, _, v2 = W.start(b"n")
    W.sum(e2, c2, v2)
    return W.key.forged_by(divide(z - W.z(e, c2, kappa, a), c - c2)) and "the key"


def two_entries(drop):
    """A reader of the store subtracts the rows of two entries. Beside a dummy slot the difference is a rotated polynomial
    of the key. The judge compares what the reader lists with the key, up to rotation. No forgery is played."""
    W, seen = World("two entries", 3, drop), {}
    turns = lambda s: [times(np.eye(256, dtype=np.int64)[i], s) * sign for sign in (1, -1) for i in range(256)]
    true = {min(tuple(x) for x in turns(s)) for s in W.key.s}
    for a in range(60):
        first, second = W.dealer.deal(a), W.dealer.deal(a, fault=1)
        for d in centre(first["a"] - second["a"], p):
            if d.any() and np.abs(d).max() <= 4:
                s = np.concatenate([d[:1], -d[:0:-1]])
                seen[min(tuple(x) for x in turns(s))] = s
        if true <= set(seen):
            return f"all 11 polynomials of the key, each up to a power of X, from {a + 1} attempts that were dealt twice"


def elsewhere(drop):
    W, other = World("elsewhere", 3, drop), Dealer(Key("another key"), 3)
    for party, seed in zip(W.parties, other.seeds):
        party.take(other.name, seed)
        party.approved = [(other.name, b"x")]
    for _ in range(30):
        a, e, tilde, c, w1, v = W.start(b"x")
        kappa = W.sum(e, c, v)
        if W.opens(a, e, kappa) and accepts(W.key.pk, b"x", tilde, W.z(e, c, kappa), w1, W.key.t1, W.key.A):
            return "a signature under a key for which nobody approved the message"


def shamir(drop, T=17, N=25):
    """Parties 1 to 8 are corrupt. A set of 17 signs m on an attempt. The eight parties outside it approve n, are named in a
    set with nine of the others, are shown the release key, and answer. A second attempt leaves out eight others."""
    key, g = Key("shamir"), gen("shamir")
    share = lambda x: (lambda c: {i: sum(a * pow(i, d, Q) % Q for d, a in enumerate(c)) % Q for i in range(1, N + 1)})([x % Q] + [g.integers(0, Q, x.shape) for _ in range(T - 1)])
    weight = lambda i, S, at: int(np.prod([(at - j) * pow(i - j, -1, Q) % Q for j in S if j != i], dtype=object) % Q)
    pair = lambda i, j, *label: gen("pair", min(i, j), max(i, j), *label).integers(0, Q, (L, 256)) * (1 if i < j else -1)
    s, known = share(key.s[:L]), {}

    def reply(i, y, c, S, label):
        mask = 0 if "masks" in drop else sum(pair(i, j, S, *label) for j in S if j != i)
        return (weight(i, S, 0) * ((y[i] + mulq(c, s[i])) % Q) + mask) % Q

    def bare(i, x, S, label):
        """What the adversary makes of a reply: it removes the weight and the masks of corrupt parties."""
        mask = 0 if "masks" in drop else sum(pair(i, j, S, *label) for j in S if j <= 8)
        return (x - mask) * pow(weight(i, S, 0), -1, Q) % Q

    for a, S in enumerate((list(range(1, 18)), list(range(1, 9)) + list(range(17, 26)))):
        y, c, c2 = share(g.integers(-G1 + 1, G1, (L, 256))), sample_in_ball(G(a, "m", n=48)), sample_in_ball(G(a, "n", n=48))
        points = {i: (y[i] + mulq(c, s[i])) % Q if i <= 8 else bare(i, reply(i, y, c, S, (a, "m")), S, (a, "m")) for i in S}
        out = [i for i in range(1, N + 1) if i not in S]
        named = sorted(out + list(range(1, 9)) + [S[-1]])
        for i in out:
            first = sum(weight(j, S, i) * points[j] % Q for j in S) % Q
            known[i] = divide(first - bare(i, reply(i, y, c2, named, (a, "n")), named, (a, "n")), c - c2) % Q
    true = sum(bool((known[i] == s[i]).all()) for i in known)
    known.update({i: s[i] for i in range(1, 9)})
    S = sorted(known)[:T]
    forged = key.forged_by(centre(sum(weight(i, S, 0) * known[i] % Q for i in S) % Q))
    return (true or forged) and f"{true} honest shares from two attempts{', and the key' if forged else ''}"


show("a slot for each near coefficient, at T = 17", verdicts, ("all slots, first kept",))
show("the same", verdicts, ("all slots, narrowest kept",))
show("false sums that move the failing slots into their windows, which the play is told", lambda d: false_sums(d, True), ("check",))
show("false sums with no knowledge of the windows", lambda d: false_sums(d, False), ("check",))
show("two answers to step 3", two_answers, ("step 3 once",))
show("many answers to step 3", many_answers, ("step 3 once",))
show("a seed arrives again, and one attempt runs on two messages", seed_again, ("seed once",))
show("step 4 takes the attempt from the coordinator", old_attempt, ("attempt from the record",))
show("two entries for one attempt", two_entries, ("one entry",))
show("an approval under another key of the same parties", elsewhere, ("approval names the set",))
show("Shamir shares at 17 of 25, eight corrupt", shamir, ("masks",))
