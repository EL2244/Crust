"""Nunatak's key generation under copies: parties take messages and make the tests of each step (proofs/nunatak-resets.md, section 5).

Run: python3 nunatak_copies_inputs.py
Models: three parties with their callers as objects that can be copied, all ten steps, real tags, pads, digests, openings and echoes, proofs of one level over F_q, and a disk that takes one share for each tr.
KEM and signatures are ideal. The key has four values, and a value travels in 24 bits, so each has a second form.
Coins have 23 bits, so under all rules one chain of proof 1 can pass a false statement with chance 32/q, about 2^-18. The play on two chains hashes 2^13 of them and tests 2^24 pairs. It needs these small coins and shows no move on coins of 253 bits.
Not modelled: the test of an encapsulation key, import, loads, reports and signing. nunatak_copies_full.py runs five levels over the field of q^11 elements on keys of ML-DSA-65.
A play reads only messages and the state of the corrupt party. A judge also reads what honest parties store.
"""
from itertools import permutations, product

from _nunatak_copies_plays import *


def found(r, xc): return bool((lift((r.p[0].x[1] + r.p[0].x[2] + xc) % 3) == r.key()).all())


def redeal(r, o=None, st=None):
    """The corrupt dealer deals again, and a copy of the second signer answers."""
    d, y = twin(r.snap[2][0]), twin(r.snap[2][2])
    out = d.deal(st if st is not None else pack(o))
    return d, out, y.r3(m={0: out[2], 1: r.inp[3][2]["m"][1]})


def flipped(net):
    """The dealer flips one bit of d1 and of d2 on the way, and fits its finals to those of the signers."""
    def change(r, k, inp):
        d, flip = r.p[0], lambda f: (f[0][:32] + bytes([f[0][32] ^ 1]) + f[0][33:], f[1])
        fit = lambda f: pack([1, (int(f[0]) - int(f[1])) % Q, f[2]])
        if k == 3:
            inp[2]["m"][1] = flip(inp[2]["m"][1])
        if k == 4 and 0 in r.out[3][2]:
            inp[1]["m"][2] = flip(inp[1]["m"][2])
            inp[2]["m"][0] = d.frame(2, 3, fit(raw(d.unpad(inp[0]["m"], 2, 3, 64 + FINAL)[64:])), 1)
        if k == 5 and r.out[4][1]:
            inp[1]["m"][0] = d.frame(1, 4, fit(raw(d.unpad(inp[0]["m"], 1, 4, FINAL))), 2)
    for _ in range(8):
        r = Run(net, bad={0}, change=lambda r, k, inp: None if None in r.out.get(k - 1, []) else change(r, k, inp))
        if shifted(r, 1, 2):
            return True


def one_pad(net):
    """A copy of the second signer gets another dealing. The XOR of two frames is read against each pair of digits."""
    r = Run(net, bad={0})
    d, _, m = redeal(r, net.rng.integers(0, Q, 4 * C))
    seen, xc, e = raw(xor(m[1][0], r.out[3][2][1][0])[32:32 + 3 * C]), np.zeros(2 * C, np.int64), r.p[0]
    for g in product(range(3), repeat=2):
        f = lambda o: arr((np.tile(W, C) * o % Q * coef(np.tile(g, C)) % Q).reshape(C, 4).sum(1) - e.s[1])
        xc.reshape(C, 2)[(f(e.o2) ^ f(d.o2)) == seen] = g
    return found(r, xc)


def equal(net, what):
    """Copies of the second signer get dealt values that keep d2 exactly on a guessed digit. The dealer compares digests, or frames."""
    r, xc = Run(net, bad={0}), np.full(2 * C, 2)
    look = lambda d, m: d.unpad({2: m[0]}, 2, 3, 64 + FINAL)[:32] if what == "digests" else m[1][0][32:32 + 3 * C]
    for e, g in product(range(2 * C), (0, 1)):
        o = r.p[0].o2.copy()
        o[2 * e:2 * e + 2] += ELL[g, 2], -ELL[g, 1]
        d, _, m = redeal(r, o % Q)
        xc[e] = g if look(d, m) == look(r.p[0], r.out[3][2]) else xc[e]
    return found(r, xc)


def finals(net, how):
    """Copies of both signers are led onto 17 chains of proof 2, by false dealings or by other forms of the true one."""
    r, zs, vs = Run(net, bad={0}), [], []
    for n in range(1, SLOTS[2] + 2):
        o = r.p[0].o2
        d, out, m = redeal(r, st=pack(o + Q * (n >> np.arange(4 * C) & 1)) if how == "forms" else pack((o + n) % Q))
        x = twin(r.snap[2][1])
        if m is None or x.r3(m={0: out[1]}) is None or (f := x.r4(m={2: m[1]})) is None:
            return False
        f = raw(d.unpad({1: f[0]}, 1, 4, FINAL))
        zs.append(int(f[2])), vs.append(f[0])
    v = arr([mix(lag(tuple(zs), c), arr(vs)) for c in range(1, SLOTS[2] + 1)]).reshape(-1, 2)
    return found(r, np.array([next((g for g in range(3) if (arr(ELL[g, 1:]) == w).all()), 0) for w in v]))


def other_salt(net):
    """The first signer is corrupt and sends a copy of the second another digest of its dealing."""
    r = Run(net, bad={1})
    e, n = twin(r.snap[2][1]), SLOTS[2]
    e.lie = dict(delta=bytes(32))
    m = twin(r.snap[2][2]).r3(m={0: r.inp[3][2]["m"][0], 1: e.deal()[2]})
    G, wt = [], []
    for y, f in ((e, m[1]), (twin(r.snap[2][1]), r.out[3][2][1])):
        y.dg[0] = 0
        d2, M, _ = y.signer({2: f}, 2, 3, 2, FINAL)
        G.append(raw(M)), wt.append(np.repeat(weights(y.sid, [digest(y.salt(2), y.sid, 2, 0, d2)], 2), 4))
    dg, dw, v = arr(G[0] - G[1]), arr(wt[0] - wt[1]), np.append(e.mask(2), e.v(2))
    if not dw.all():
        return False
    u = [int(dg[c]) * inv(v[c]) % Q for c in range(1, n)]      # weighted differences at the nodes below n, and the last one from node n + 1
    w = lag(tuple(range(n + 1)), n + 1)
    u.append((int(dg[n]) * inv(at(v, n + 1)) - int(mix(w[1:n], arr(u)))) * inv(w[n]) % Q)
    o = arr([x * inv(dw[i] * W[i % 4]) % Q for i, x in enumerate(u)] + e.o1).reshape(-1, 2)
    return bool((lift((o[:, 0] + 2 * o[:, 1] + e.x[0]) % 3) == r.key()).all())


def false_value(net, who, how="plain"):
    """A corrupt prover sends a false value."""
    good, skip, change = [i for i in range(3) if i != who], (), None
    lie = {who: dict(o=arr([1] + [0] * (4 * C - 1))) if who == 0 else dict(d=arr([5] + [0] * (C - 1)))}
    if how == "skip":
        skip = {(4, 0), (5, 0), (4, 2)}

        def change(r, k, inp):
            if k == 5:
                inp[1]["m"][0] = bytes(FINAL), b""
    if how == "coins":      # true digests go beside the message, and the shift lies in the kernel of their weights
        lie = None

        def change(r, k, inp):
            e = r.p[1]
            if k == 3:
                w = weights(e.sid, [e.mine[:32]], 1)
                e.d1 = arr(e.d1 + [w[1], -w[0], 0, 0])
                inp[2]["m"][1], inp[2]["dg"] = e.frame(2, 2, e.delta[1] + pack(e.d1) + e.M), e.mine
    if how == "meet":      # 4,096 chains for each verifier, and one pair meets the test

        def change(r, k, inp):
            e, n = r.p[1], 4096
            if k == 3:
                st, a = pack(e.d1), e.streams(1)
                Ms, dgs = [pack([i]) + e.M[3:] for i in range(n)], [e.mine[:32] + H(i) for i in range(n)]
                A = np.array([side(1, e.sid, [g[:32], g[32:]], e.u(1), -e.s[2], a[0], a[1:], True) for g in dgs])
                B = np.array([side(1, e.sid, [e.mine[:32], digest(e.salt(1), e.sid, 1, 1, M)], e.v(1), -e.d1, e.mask(1), raw(M), False) for M in Ms])
                hit = np.argwhere((A[:, :1] * B[:, 0] - A[:, 1:2] - B[:, 1]) % Q == 0)
                lag.cache_clear()
                i, j = hit[0] if len(hit) else (0, 0)
                inp[0]["m"][1], inp[2]["m"][1] = e.frame(0, 2, dgs[i]), e.frame(2, 2, e.delta[1] + st + Ms[j])
    return shifted(Run(net, bad={who}, lie=lie, skip=skip, change=change), *good)


def hashed(net):
    """The dealer deals a false value to copies of both signers. The keyed hash of t from the copy of the second signer then shows one digit."""
    r, xc = Run(net, bad={0}), np.zeros(2 * C, np.int64)
    D = r.p[0]
    true = raw(D.unpad(r.inp[8][0]["m"], 1, 7, 6))
    for e in range(2 * C):
        o = D.o2.copy()
        o[2 * e:2 * e + 2] += 1, 2
        d, x, y = (twin(z) for z in r.snap[2])
        out = d.deal(pack(o % Q))
        y.r3(m={0: out[2], 1: r.inp[3][2]["m"][1]})
        if y.r4(m={0: r.out[3][0][2], 1: x.r3(m={0: out[1]})[2]}) is None:
            return False
        y.r5(m={}), y.r6(m={1: r.out[5][1][2]})
        h = d.unpad({2: y.r7(m={0: r.out[6][0][2]})[0]}, 2, 7, 32)
        moved = lambda g: arr((np.arange(C) == e // 2) * W[2 * (e % 2)] * (ELL[g, 1] + 2 * ELL[g, 2]))
        hit = [g for g in range(3) if h == H("open", D.one(1, "open", 0, "t"), pack(arr(true + image(D.rho, moved(g)))))]
        if len(hit) != 1:
            return False
        xc[e] = hit[0]
    return found(r, xc)


def led(net, p, at):
    """The prover of proof p, a signer, leads a copy of the dealer and a copy of the other signer onto a false chain. The copy that at names goes on beside the true process of the other party.
    True if these two store a shifted key, or if the copy of the dealer sends the cheater other bytes than in the true run."""
    bad, good, shift = p, 3 - p, arr([5] + [0] * (C - 1))
    r = Run(net, bad={bad}, stop=7)
    o, e, d, y = r.out, twin(r.snap[2][bad]), twin(r.snap[p + 1][0]), twin(r.snap[p + 1][good])
    e.lie = dict(d=shift)
    if p == 1:
        out = e.deal()
        fd, fy = d.r3(m={1: out[0]}), y.r3(m={0: o[2][0][2], 1: out[2]})
        sent = [d.r4(m={2: fy[0]})] if at == "D" else [y.r4(m={0: fd[2], 1: o[3][1][2]})]
        if sent[0] is None:
            return False
        sent.append(d.r5(m={1: o[4][1][0]}) if at == "D" else y.r5(m={}))
    else:
        out = e.r3(**r.inp[3][2])
        fd, fy = d.r4(m={2: out[0]}), y.r4(m={2: out[1]})
        sent = [d.r5(m={1: fy[0]}) if at == "D" else y.r5(m={0: fd[1]})]
    if None in sent:
        return False
    c = r.p[bad]
    if at == "D":
        y, m7 = r.p[good], o[7][good]
        sent += [d.r6(**r.inp[6][0]), d.r7(m={})]
        if any(x.get(bad) != o[8 - len(sent) + k][0].get(bad) for k, x in enumerate(sent)):
            return True
    else:
        d, c.s[0] = r.p[0], arr(c.s[0] + shift)
        y.r6(m={bad: o[5][bad][good]})
        m7 = y.r7(m={0: o[6][0][good]})
    c7 = {j: c.frame(j, 7, c.opening(j, "t")) for j in c.peers}
    c8, d8, y8 = c.r8(m={good: m7[bad]}), d.r8(m={bad: c7[0], good: m7[0]}), y.r8(m={bad: c7[good]})
    if None in (d8, y8):
        return False
    d.r9(m={bad: c8[0], good: y8[0]}), y.r9(m={bad: c8[good], 0: d8[good]})
    return whole(d, y) is not None and bool((whole(d, y) != r.key()).any())


def false_opening(net, kind):
    """Party 1 is corrupt and lies to party 0, which takes the value of its missing piece from it."""
    lie = {("rho", 0): bytes(32)} if kind == "rho" else {("t", 0): pack([1, 2])} if kind == "t" else dict(seal=bytes(32))

    def change(r, k, inp):      # the hash toward party 2 fits the value that party 0 forms under the false matrix
        e = r.p[1]
        if kind == "rho" and k == 8 and r.out[7][1]:
            e.lie["t", 2] = pack(image(xor(e.rho, e.one(0, "rho")), e.s[2]))
            inp[2]["m"][1] = e.frame(2, 7, e.opening(2, "t"))
    r = Run(net, bad={1}, lie={1: lie}, roles=(2, 1, 0), change=change)
    x = r.p[0].stored
    if not x or kind == "seal":
        return bool(x) and x["seal"] != r.p[2].seal(0)
    return x["rho"] != r.p[2].rho or bool((x["t"] != image(x["rho"], r.key())).any())


def swapped(net):
    """Party 2 is corrupt and second signer. Both honest parties start again on their old draws with the other two roles swapped. True if hidden digits show, all of them right."""
    a = Run(net, bad={2}, roles=(0, 1, 2))
    e, f = a.p[2], Run(net, bad={2}, roles=(1, 0, 2), who=a.who, draws=a.draws).p[2]
    d = arr(e.o2 - f.o2).reshape(-1, 2)
    hits = [[g for g in range(3) if (arr(hot(np.array([(g + e.x[1][i]) % 3])) - hot(np.array([(g + f.x[0][i]) % 3]))) == d[i]).all()] for i in range(2 * C)]
    seen = [(h[0], a.p[0].x[2][i]) for i, h in enumerate(hits) if len(h) == 1]
    return bool(seen) and all(x == y for x, y in seen)


def honest(roles):
    def run(net):
        r = Run(net, roles=roles)
        s, copies = whole(*r.p), all(H(getattr(r.snap[k - 1][i], "r%d" % k)(**r.inp[k][i])) == H(r.out[k][i]) for k in range(1, 10) for i in range(3))
        return s is not None and (s == r.key()).all() and all((x.t == image(x.rho, s)).all() for x in r.p) and copies and not net.refused
    return run


def P(f, *a): return lambda net: f(net, *a)


TABLE = [("lasting", "the seed hashes the lasting secret: the key, with nobody corrupt", [known]), ("ids in seed", "the seed hashes the list: the share of an honest place is stored under a list of strangers", [P(strangers, "start")]),
         ("same list", "round 1 takes this list: the same", [P(strangers, "later")]), ("own place", "the own key stands at the own number: an honest host stores the share of the cheater's place under the true list", [P(two_places, "place")]),
         ("own place", "the same test: two copies of one host store two shares under the true list", [P(two_places, "copies")]),
         ("own place, one share", "this test and one share for each tr: one disk takes both", [P(two_places, "host")]),
         ("distinct", "three distinct keys: a key is stored that one identity holds whole", [P(two_places, "twice")]), ("coins key", "coins hash the peer's key: the key", [same_coins]),
         ("auth", "round 1 is authenticated: a party stores a key that the adversary knows", [P(played, "unsigned")]), ("whole", "the ciphertexts are covered: the same", [P(played, "ciphertext")]),
         ("run digest", "the run digest is the own one: the same", [P(played, "key")]), ("sid keys", "the name hashes keys and ciphertexts: the key", [dealers]),
         ("roles in sid", "the name hashes the roles: digits of the hidden piece show", [swapped]),
         ("pair reads sid", "pair keys read the name: two keys are stored under one pair key", [reused]),
         ("tag", "the tag holds: a shifted key is stored", [flipped]), ("pad reads tag", "the pad reads the tag: the key", [one_pad]),
         ("held in salt", "the salt reads the dealing: the key", [P(equal, "digests")]), ("salt apart", "proof 2 reads nothing from the first signer: the key", [other_salt]),
         ("range", "values lie below q, where the digest of the dealing reads the bytes as they came: the key", [P(finals, "forms")]), ("test 0 at E1", "the first signer tests proof 0 before its final leaves: the key", [P(finals, "false")]),
         ("test 0 at E2", "the second signer tests proof 0 before it opens: the key", [hashed]),
         ("digests formed", "the second verifier forms the digests: a shifted key is stored", [P(false_value, 1, "coins")]),
         ("chain in tag, last point", "both comparisons of coins: the same", [P(false_value, 1, "meet")]), ("order", "rounds come in order: the same", [P(false_value, 1, "skip")]),
         ("test 1 at E2", "the second signer tests proof 1: the same", [P(led, 1, "signer")]), ("test 2 at E1", "the first signer tests proof 2: the same", [P(led, 2, "signer")]),
         ("test 0 at E1, test 0 at E2", "both tests of proof 0, with no copy: the same", [P(false_value, 0)]), ("test 1 at D, test 1 at E2", "both tests of proof 1, with no copy: the same", [P(false_value, 1)]),
         ("test 2 at D, test 2 at E1", "both tests of proof 2, with no copy: the same", [P(false_value, 2)]),
         ("open rho, echo", "the keyed hash of rho and the echo: a false public key is stored", [P(false_opening, "rho")]), ("open t, echo", "the keyed hash of t and the echo: the same", [P(false_opening, "t")]),
         ("piece hash", "two equal piece hashes: a false hash is stored", [P(false_opening, "seal")]),
         ("one share", "one share for each tr: the disk of a host of the true list also takes the share of the cheater's place", [P(passed_off, "before")])]
IDLE = [("own place", "the own number alone, for two shares on one disk", [P(two_places, "host")]), ("number", "the number in the head", [P(reflected, 2)]), ("place", "round and sender in the key of a tag", [P(reflected, 5)]), ("held in tag", "the digest of the dealing in tags", [P(equal, "frames")]),
        ("chain in tag", "the chain in a tag alone", [P(false_value, 1, "meet")]), ("last point", "the last points alone", [P(false_value, 1, "meet")])]
IDLE += [("test %d at D" % p, "the test of proof %d at D alone" % p, [P(false_value, p), P(led, p, "D")]) for p in (1, 2)]
IDLE += [("open rho", "the keyed hash of rho alone", [P(false_opening, "rho")]), ("open t", "the keyed hash of t alone", [P(false_opening, "t")]), ("echo", "the echo alone", [P(false_opening, "rho"), P(false_opening, "t")])]
check = lambda text, ok: print("ok  " if ok else "FAIL", text)
controls(check, TABLE, IDLE, [honest(r) for r in permutations(range(3))], Links)
check("open under all rules: an outsider on a list of strangers stores the share of the cheater's place", passed_off(Links(), "outsider"))
check("open under all rules: a host of the true list stores it first, and then refuses its own share", passed_off(Links(), "after"))
check("open under all rules: a copy of this host stores it beside the share of the host, so one identity holds all three pieces", passed_off(Links(), "copy"))
