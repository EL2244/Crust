#!/usr/bin/env python3
"""A fault in the vouch of Nilas shows s1 of the identity key (security/randomness-faults.md).

Run: python3 randomness-nilas-vouch-fault.py      (under a minute)
Nilas at 2 of 3 runs on its reference program, on one list. Party 2 is honest, and a fault strikes the signing loop of its vouch, at each pass
unless a line says otherwise. Party 1 and the coordinator are corrupt and read vouches alone. In part 1 they certify a key of their own, for dates
after those of the run. The judge is the verifier of the specification, whose signatures the package cryptography checks, on a message that nobody
approved. In part 2 they have line 6 of Finish repeated, as the specification allows.
"""
from _faults_pieces import *

SIGN, SEEDS, SENT = N.MLDSA_Sign, 5, []
N.MLDSA_Verify = lambda pk, m, sig, ctx: stock_verifies(pk, ctx, m, sig)


def nonce(seed, mu, kappa): return N.GAMMA1 - N.unpack(b"".join(N.H(N.H(seed + mu, 64) + le(kappa + r, 2), 640) for r in range(5)), 20)


def faulty(fault, verifies):
    """The loop of the reference for party 2, with a fault, and with a test of the vouch before it leaves."""
    def signs(sk, m, ctx, rnd):
        if sk is not nilas_list()[0][2]:
            return SIGN(sk, m, ctx, rnd)
        mu = N.mu_of(N.H(sk.pk, 64), ctx, m)
        for kappa in range(0, 65536 - 5, 5):
            y = nonce(bytes(64) if fault == "K and rnd read as zero" else sk.key + rnd, mu, kappa) * (fault != "a nonce of zero")
            w = N.matvec(N.ExpandA(sk.pk[:32]), y)
            c = N.SampleInBall(ctilde := N.H(mu + N.pack(N.HighBits(w), 4), 48))
            v, skips = N.mul(c, sk.s1), fault == "the sum skips the nonce" or fault == "the same, at the first pass alone" and kappa == 0
            if fault == "low bit":
                v[0, 0] &= ~1
            z, r, ct0 = y * (not skips) + v, w - N.mul(c, sk.s2), N.mul(c, sk.t0)
            h = (N.HighBits(r + ct0) != N.HighBits(r)).astype(np.int64)
            if N.size(z) < N.GAMMA1 - N.BETA and N.size(N.LowBits(r)) < N.GAMMA2 - N.BETA and N.size(ct0) < N.GAMMA2 and h.sum() <= N.OMEGA:
                sig = N.sigEncode(ctilde, z, h)
                N.need(not verifies or N.MLDSA_Verify(sk.pk, m, sig, ctx), "the vouch does not verify")
                SENT.append((mu, sig))
                return sig
    return signs


def from_s1(pk, s1, m, ctx, rng):
    """A signature from s1 and the public key alone."""
    A, t1, mu = M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, m, ctx)
    for _ in range(100):
        y = rng.integers(-2**18, 2**18, (5, 256))
        w1 = M.high(M.apply(A, y))
        ct, c = M.challenge(mu, w1)
        if sig := M.finish(A, t1, w1, ct, c, y + M.zmul(c, s1)):
            return sig


def own_key(rng):
    """A key on the matrix of the deployment."""
    s = rng.integers(-4, 5, (11, 256))
    t1, t0 = N.Power2Round(N.matvec(N.ExpandA(N.rho()), s[:5]) + s[5:])
    return Obj(pk=N.rho() + N.pack(t1, 10), key=rng.bytes(32), s1=s[:5], s2=s[5:], t0=t0)


def forged(seed, fault, verifies):
    """The move tries the nonce zero and the nonces of a seed of zeros. If no short s1 results, it sends the vouch that it has seen."""
    SENT.clear()
    N.MLDSA_Sign = faulty(fault, verifies)
    try:
        g = Nilas(seed)
    except N.Abort as e:
        assert "does not verify" in str(e)
        return False
    (mu, seen), own = SENT[0], own_key(g.rng)
    ctilde, z, _ = M.sig_decode(seen)
    tries = (M.divide(z - y, M.sample_in_ball(ctilde)) for y in [0] + [nonce(bytes(64), mu, 5 * k) for k in range(40)])
    s1 = next((x for x in tries if np.abs(x).max() <= 4), None)
    head = bytes([2]) + g.S + own.pk + le(901, 8) + le(1000, 8) + b"\0"
    vouch = seen if s1 is None else from_s1(g.lst.key[2], s1, g.lst.lid + head, N.VOUCH, g.rng)
    try:
        pk, terms = N.CheckCertificate(g.lst, head + SIGN(g.p[1].sk, g.lst.lid + head, N.VOUCH, bytes(32)) + vouch)
    except N.Abort:
        return False
    return N.Verify(pk, terms, 950, b"", b"never approved", SIGN(own, b"never approved", b"", bytes(32)))


def repeated(fault, stop):
    """Each vouch that leaves says that the bit was 0. It gives requests, vouches, and whether the one solution modulo 2 is the first polynomial of s1."""
    sk, rng, signs, rows, failed, left = nilas_list()[0][2], np.random.default_rng(0), faulty(fault, True), {}, 0, 0
    for asked in range(1, 701):
        if stop and failed >= STOP or len(rows) == 255:
            break
        try:
            x = int("".join(map(str, row(M.sample_in_ball(signs(sk, b"one statement", N.VOUCH, rng.bytes(32))[:48])) % 2)), 2)
        except N.Abort:
            failed += 1
            continue
        left += 1
        while x and x.bit_length() in rows:
            x ^= rows[x.bit_length()]
        rows.update({x.bit_length(): x} if x else {})
    found = sum(1 << top - 1 for top in set(range(1, 257)) - set(rows))
    for top in sorted(rows):
        found |= bin(rows[top] & found).count("1") % 2 << top - 1
    return asked - 1, left, found == int("".join(map(str, sk.s1[0] % 2)), 2)


bad = False
print("Part 1. Runs in which a forgery passes under the list, of %d: as specified, and with the vouch verified before it leaves." % SEEDS)
for fault, wanted in (("the sum skips the nonce", (SEEDS, 0)), ("the same, at the first pass alone", None), ("a nonce of zero", (SEEDS, SEEDS)), ("K and rnd read as zero", (SEEDS, SEEDS)),
                      ("control, no fault", (0, 0))):
    n = tuple(sum(forged(seed, fault, verifies) for seed in range(SEEDS)) for verifies in (False, True))
    wrong = n != wanted if wanted else not n[0] or n[1]
    bad |= wrong
    print("%s%s: %d and %d" % ("UNEXPECTED " * wrong, fault, *n), flush=True)
print("Part 2. The low bit of the first coefficient of c s1 is stuck at 0, and each vouch is verified before it leaves.")
for fault, stop, name in (("low bit", False, "no stop"), ("low bit", True, "control, a stop after %d failures" % STOP), ("", False, "control, no fault")):
    asked, left, found = repeated(fault, stop)
    wrong = found != (name == "no stop")
    bad |= wrong
    print("%s%s: %d requests, %d vouches, %s" % ("UNEXPECTED " * wrong, name, asked, left, "the first polynomial of s1 modulo 2" if found else "no polynomial"), flush=True)
sys.exit(int(bad))
