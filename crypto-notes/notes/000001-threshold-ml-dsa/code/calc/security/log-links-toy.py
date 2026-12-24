"""Toy runs for proofs/gyre-async-links.md. Each test has a control that must come out the other way.

Run: python3 log-links-toy.py
The KEM is Diffie-Hellman in a small group, in which no adversary here takes logarithms. As in ML-KEM, the receiver learns
the coin of a ciphertext. One ciphertext in WEAK shows its secret, which raises the advantage against one ciphertext by
1/WEAK. Signatures are ideal. A dealing is a Shamir sharing of one value modulo q, sent as records.
"""
import hashlib
import random

Q, P, G, WEAK = 8380417, 2 ** 61 - 1, 37, 2 ** 8
N, F, FP = 7, 2, 4  # at T = 5 stored shares have degree f+ = 4
rnd = random.Random(1)
fresh = lambda n=32: rnd.randbytes(n)


def H(use, *xs, n=32):
    h = hashlib.shake_256(use.encode() + b"\0")
    for x in xs:
        x = x if isinstance(x, bytes) else repr(x).encode()
        h.update(len(x).to_bytes(4, "little") + x)
    return h.digest(n)


xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
num = lambda b: int.from_bytes(b, "little")
keygen = lambda seed: (pow(G, num(seed) % (P - 1), P), num(seed) % (P - 1))


def encaps(ek, m, weak=True):
    r = num(H("coins", m, ek)) % (P - 1)
    s = pow(ek, r, P)
    ct = (pow(G, r, P), s if weak and r // 2 % WEAK == 0 else None, xor(m, H("wrap", s)))
    return ct, H("secret", s, ct)


decaps = lambda dk, ct: H("secret", pow(ct[0], dk, P), ct)
coin = lambda dk, ct: xor(ct[2], H("wrap", pow(ct[0], dk, P)))


def lasting(seeds, i, j, weak=True, names=True):
    """Card and capsule of the pair i < j, from the link seeds alone."""
    ek, dk = keygen(H("key", i, j, seeds[i]))
    ct, k = encaps(ek, H("coin", i, j, seeds[j], ek) if names else H("coin", seeds[j]), weak)
    assert decaps(dk, ct) == k
    return ek, ct, k


def fields(way, count, head, without):
    return 0 if without == "direction" else way, count, 0 if without == "head" else head


def seal(link, way, count, head, body, siv=True, without=None):
    tag = H("tag", link, *fields(way, count, head, without), body)
    return head, tag, xor(body, H("pad", link, *fields(way, count, head, without), tag if siv else 0, n=len(body)))


def take(link, way, count, record, without=None):
    head, tag, c = record
    body = xor(c, H("pad", link, *fields(way, count, head, without), tag, n=len(c)))
    return body if H("tag", link, *fields(way, count, head, without), body) == tag else None


def at0(points):
    out = 0
    for x, y in points.items():
        w = 1
        for u in points:
            if u != x:
                w = w * u * pow(u - x, -1, Q) % Q
        out = (out + w * y) % Q
    return out


def deal(secret, degree=F):
    c = [secret] + [rnd.randrange(Q) for _ in range(degree)]
    return {j: sum(a * pow(j, k, Q) for k, a in enumerate(c)) % Q for j in range(1, N + 1)}


enc = lambda v: v.to_bytes(3, "little")


def dial(seeds, i, j, mixed, tests, swap):
    """Rules 5 and 7 between the dialer i and the listener j. With swap, the network puts its own key in place of the
    listener's. Gives the string on which each end sends, or None, what shows of the link, and the network's own secret."""
    ek, ct, k = lasting(seeds, i, j, weak=False)
    nu = (fresh(), fresh())
    if not mixed:
        return (i, j, ct, k, nu), (i, j, ct, k, nu), (ek, ct, nu), None
    ek2, dk2 = keygen(fresh())
    zero = seal((i, j, ct, k, nu, ek2), 1, 0, "", b"")
    got, own = keygen(fresh()) if swap else (ek2, None)
    if tests and take((i, j, ct, k, nu, got), 1, 0, zero) is None:
        return None, None, None, None
    ct2, k2 = encaps(got, fresh(), False)
    low, high = (i, j, ct, k, nu, got, ct2, k2), (i, j, ct, k, nu, ek2, ct2, decaps(dk2, ct2))
    opened = take(high, 0, 0, seal(low, 0, 0, "", b"")) is not None  # the listener sends after the dialer's record 0
    return low, high if opened else None, (ek, ct, nu, got, ct2), decaps(own, ct2) if swap else None


def late(read, mixed, tests=True, swap=False):
    """Nobody is corrupt. Each disk holds a link seed and a share of the key, which its party deals in a session. A frame
    goes again on the next link until it is taken. The network records all links, and later reads some disks."""
    seeds, key = {i: fresh(64) for i in range(1, N + 1)}, rnd.randrange(Q)
    share, log = deal(key, FP), []
    pts = {i: deal(share[i]) for i in share}
    for i in range(1, N + 1):
        for j in range(i + 1, N + 1):
            for now in ([True] if swap else []) + [False]:
                low, high, shown, own = dial(seeds, i, j, mixed, tests, now)
                for way, string, a, b in ((0, low, i, j), (1, high, j, i)):
                    if string:
                        log.append((i, j, shown, own, way, seal(string, way, 1, "deal", enc(pts[a][b]))))
    disks, points = {i: (seeds[i], share[i]) for i in read}, {i: {} for i in share}
    for i, j, (ek, ct, nu, *more), own, way, record in log:  # from here on, the log and the disks alone
        if i in disks or j in disks:
            k = (decaps(keygen(H("key", i, j, disks[i][0]))[1], ct) if i in disks
                 else encaps(ek, H("coin", i, j, disks[j][0], ek), False)[1])
            body = take((i, j, ct, k, nu, *more, own or fresh()) if more else (i, j, ct, k, nu), way, 1, record)
            if body:
                points[j if way else i][i if way else j] = num(body)
    known = {i: at0(p) for i, p in points.items() if len(p) > F} | {i: d[1] for i, d in disks.items()}
    return at0(known) == key


print("1. Disks read after a recorded session, 50 runs each, shares of degree f+ = %d" % FP)
some = lambda n: lambda: rnd.sample(range(1, N + 1), n)
last = lambda: range(N - F, N + 1)
for name, read, args in (("plain form, f + 1 disks", some(F + 1), (False,)), ("plain form, f disks", some(F), (False,)),
                         ("mixed form, f + 1 disks", some(F + 1), (True,)), ("mixed form, f+ disks", some(FP), (True,)),
                         ("mixed form, f+ + 1 disks, by their shares", some(FP + 1), (True,)),
                         ("mixed form, a key of the network, f + 1 listeners' disks", last, (True, True, True)),
                         ("the same, the dialer sends before it tests record 0", last, (True, False, True))):
    print("   %s: the key in %d" % (name, sum(late(read(), *args) for _ in range(50))))

print("2. Two copies of one memory send two bodies under one link string, count and head, 50 runs")
for name, siv in (("pad reads the tag", True), ("control, pad does not read it", False)):
    hits = 0
    for _ in range(50):
        link, a, b = fresh(), fresh(), fresh()
        hits += xor(seal(link, 0, 1, "x", a, siv)[2], seal(link, 0, 1, "x", b, siv)[2]) == xor(a, b)
    print("   %s: the difference shows in %d" % (name, hits))
link, a, b = fresh(), (fresh(), fresh()), (fresh(), fresh())
whole = [seal(link, 0, 1, "x", m[0] + m[1]) for m in (a, b)]
mix = ("x", whole[0][1], whole[0][2][:32] + whole[1][2][32:])
cut = [take(link, 0, 1, seal(link, 0, 1, "x", a[0])), take(link, 0, 2, seal(link, 0, 2, "x", b[1]))]
print("   a message spliced from both: one record %s; control, a record for each piece %s"
      % ("passes" if take(link, 0, 1, mix) else "fails", "passes" if cut == [a[0], b[1]] else "fails"))

print("3. Single rules")
link, body = fresh(), fresh()
for name, without in (("tag and pad cover direction and head", None), ("control, neither covers the direction", "direction"),
                      ("control, neither covers the head", "head")):
    r = seal(link, 0, 1, "x", body, without=without)
    print("   %s: reflected %s, renamed %s" % (name, "passes" if take(link, 1, 1, r, without) else "fails",
                                               "passes" if take(link, 0, 1, ("y",) + r[1:], without) else "fails"))
for name, names in (("coins read both names and the key", True), ("control, one coin for all peers", False)):
    seeds = {i: fresh(64) for i in (1, 2, 3)}  # 3 encapsulates to honest 1 and to corrupt 2
    ek1, ct1, k1 = lasting(seeds, 1, 3, False, names)
    m2 = coin(keygen(H("key", 2, 3, seeds[2]))[1], lasting(seeds, 2, 3, False, names)[1])
    print("   %s: the corrupt peer %s the honest pair's secret" % (name, "gets" if encaps(ek1, m2, False)[1] == k1 else "misses"))
for name, whole in (("the capsule's signature covers the ciphertext", True), ("control, it covers the key alone", False)):
    seeds = {i: fresh(64) for i in (1, 2)}
    ek, ct, k = lasting(seeds, 1, 2, False)
    signed = {(1, 2, ek, ct if whole else 0)}  # the texts that party 2 has signed
    ct2, k2 = encaps(ek, fresh(), False)  # the network's own ciphertext, under the recorded signature
    taken = (1, 2, ek, ct2 if whole else 0) in signed and decaps(keygen(H("key", 1, 2, seeds[1]))[1], ct2) == k2
    print("   %s: the low end %s a secret of the network" % (name, "takes" if taken else "refuses"))
