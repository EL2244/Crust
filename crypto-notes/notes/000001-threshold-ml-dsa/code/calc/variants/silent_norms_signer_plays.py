"""Three attacks on the signer of proofs/silent-norms.md, each with one rule dropped.

Run:  python3 silent_norms_signer_plays.py          (needs numpy, numba and cryptography; about a minute)

Parts 1 and 3 run the parties of silent_norms_inputs.py, which take messages at full size. Shares, indices, bands, tags under one residue, the key test and the six steps
on a message are real there. Adders, the proofs of a batch, transfers, links and the deal are ideal. Part 2 runs on values: it forms the value that a prover opens in the key test,
over the field of q^9 elements, and nothing else of this test or of the batch on which it runs. The adversary reads messages, public values and the state of corrupt parties. Only the judges read the key,
the honest share or the true nonce.
"""
import sys

from numba import njit

from _silent_norms_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


@njit
def power(a, e, p):
    r = np.uint64(1)
    while e:
        if e & 1:
            r = r * a % p
        a, e = a * a % p, e >> 1
    return r


@njit
def solve(M, n, modulus):
    """Rows of n coefficients and further columns of values, modulo a prime. Gives the number of rows after which the unknowns are fixed (0 if they are not),
    whether two rows contradict each other, and the unknowns."""
    p, m = np.uint64(modulus), M.shape[1]
    top, held, rank, fixed, clash = np.zeros((n, m), np.uint32), np.zeros(n, np.bool_), 0, 0, False
    for r in range(len(M)):
        row, lead = M[r].astype(np.uint64), -1
        for c in range(n):
            f = row[c] % p
            if f and not held[c]:
                lead = c
                break
            if f:
                g = np.uint64(np.uint32(p - f))
                for k in range(c + 1, m):                 # up to n products of two residues stay under 2^64
                    row[k] += g * np.uint64(top[c, k])
        if lead < 0:
            clash = clash or (row[n:] % p).any()
            continue
        f = power(row[lead] % p, modulus - 2, p)
        top[lead, lead:] = row[lead:] % p * f % p
        held[lead], rank = True, rank + 1
        if rank == n:
            fixed = r + 1
    x = np.zeros((n, m - n), np.uint64)
    for c in range(n - 1, -1, -1):
        acc = top[c, n:].astype(np.uint64)
        for k in range(c + 1, n):
            acc += (p - np.uint64(top[c, k])) * x[k]
        x[c] = acc % p
    return fixed, clash, x.astype(np.int64)


product = lambda xs: reduce(lambda a, b: a * b, xs, Fraction(1))
residue = lambda f: f.numerator * inv(f.denominator) % Q


def forge(rng, rec, s1):
    """A signature on a message that nobody approved, from the public values of a record and a value for s1."""
    key = Box(A=rec["A"], t=rec["t"], s=np.concatenate([s1, centre(rec["t"] - apply(rec["A"], s1))]))
    tries = (stock(key, mu_of(rec["pk"], b"", b"not approved"), rng.integers(1 - G1, G1 + 1, (L, 256))) for _ in range(200))
    return verifies(rec["pk"], next(filter(None, tries), None), b"", b"not approved")


# ---------- 1. A session on fewer than T parties ----------

def modulo(net, ps, kid, C, S, p):
    """Party 1 releases once on the set S. Its share is a s + known, from the shares of C, so the release shows y + f c s1 with y in a range of q/8 and a fraction f.
    The arc of length q/p in which this value lies gives c s1 modulo the denominator p of f. Gives s1 modulo p and the number of attempts."""
    r = Session(net, ps, kid, S)
    r.approve()
    count = [0]
    out = r.ready() and r.until(lambda o: count.__setitem__(0, count[0] + 1) or o.released, 80)
    if not out:
        return None, count[0]
    ses, (b, i) = ps[S[1]].ses[r.name], out.att
    a, lam = ses["att"][out.att], product(Fraction(x, x - 1) for x in S if x != 1)
    at = lambda j: product(Fraction(1 - x, j - x) for x in (0,) + C if x != j)
    known = sum(residue(at(j)) * ps[j].store[0]["share"][:L] % Q for j in C) % Q
    v = (out.rounds[4][1] - out.rounds[6][1]) * inv(8) + sum(ps[j].ctxs[b]["v"]["Y"][i] for j in S if j != 1) - 2 * G * r.g[b][i] - ses["P"].c0 - residue(lam) * times(a["chat"], known)
    arc = (2 * (v % Q) * p + Q) // (2 * Q)
    c, k = sample_in_ball(a["ct"]), np.arange(256)
    rows = np.where(k[:, None] >= k[None], 1, -1) * c[(k[:, None] - k[None]) % 256]
    fixed, _, x = solve(np.concatenate([rows, (-Q * arc * pow((lam * at(0)).numerator, -1, p)).T], 1) % p, 256, p)
    return x.T if fixed else None, count[0]


def short_sets(seed, drop, sets):
    net = Ideal(seed, drop)
    ps, kid = born(net, 5, 3, (3, 5))
    (five, n5), (three_, n3) = (modulo(net, ps, kid, (3, 5), S, p) for S, p in zip(sets, (5, 3)))
    if five is None or three_ is None:
        return None, False, n5 + n3, {x[2] for x in net.refused}
    s1 = centre(6 * five + 10 * three_, 15)
    return int((s1 == net.key.s[:L]).sum()), forge(net.rng, ps[3].store[0], s1), n5 + n3, set()


def part1():
    print("1. A key of 3 of 5, parties 3 and 5 corrupt. One release of party 1 on each of two sets, for three keys")
    short, whole_ = ((1, 3), (1, 5)), ((1, 3, 5), (1, 3, 5))
    got = [short_sets(k, ("size",), short) for k in range(3)]
    check(f"no test of the size of S, sets {short[0]} and {short[1]}: {[x[0] for x in got]} of 1280 values of s1 are right after two releases ({[x[2] for x in got]} attempts), "
          f"and a forgery passes the verifier in {sum(x[1] for x in got)} of 3", all(x[0] == 1280 and x[1] for x in got))
    got = [short_sets(k, (), short) for k in range(3)]
    check(f"all rules, the same requests: {sum(x[2] for x in got)} attempts, and party 1 refuses to join by its test of the {' '.join(set.union(*(x[3] for x in got)))}", all(x[0] is None and x[3] == {"size"} for x in got))
    got = [short_sets(k, (), whole_) for k in range(3)]
    check(f"all rules, the same steps on the set {whole_[0]}: {[x[0] for x in got]} values are right, and a forgery passes in {sum(x[1] for x in got)} of 3", all(x[0] < 200 and not x[1] for x in got))


# ---------- 2. A key test that keeps nu across stalls ----------

CUBE = next(a for a in range(2, 99) if pow(a, (Q - 1) // 3, Q) != 1)      # no cube, and 9 does not divide q - 1, so X^9 - CUBE is irreducible


class Prover:
    """It holds the share, nine values to an element, and its pad. A run opens the sum under chi, plus pad and nu."""

    def __init__(s, rng, share, fresh):
        s.rng, s.share, s.pad, s.nu, s.fresh = rng, np.append(share.ravel(), 0).reshape(313, 9), rng.integers(0, Q, 9), rng.integers(0, Q, 9), fresh

    def run(s, chi):
        if s.fresh:
            s.nu = s.rng.integers(0, Q, 9)
        full = np.zeros(18, np.int64)
        for i in range(9):
            full[i:i + 9] += (chi[:, i, None] * s.share % Q).sum(0)
        return (full[:9] + CUBE * full[9:] + s.pad + s.nu) % Q


def stalls(fresh, runs, image):
    """A key of 2 of 3. Party 3 reads the opened value of party 1 and falls silent, in each run."""
    rng = np.random.default_rng(runs)
    key = stock_key(rng)
    slope = rng.integers(0, Q, key.s.shape)
    share = {j: (key.s + j * slope) % Q for j in (1, 3)}
    t1, prover = (apply(key.A, share[1][:L]) + share[1][L:]) % Q, Prover(rng, share[1], fresh)
    chi = rng.integers(0, Q, (runs, 313, 9))
    y = np.concatenate([prover.run(x) for x in chi])
    k, j = np.indices((9, 9))
    rows = (chi[:, :, (k - j) % 9] * np.where(k >= j, 1, CUBE) % Q).transpose(0, 2, 1, 3).reshape(9 * runs, -1)[:, :2816]      # nine equations for a run
    if image:                                            # put the image less A s1 for s2
        flip = lambda v: np.concatenate([v[..., :1], -v[..., :0:-1]], -1) % Q
        low = rows[:, 1280:].reshape(-1, K, 256)
        y = (y - (low.reshape(len(y), -1) * t1.ravel() % Q).sum(1)) % Q
        hat = ntt(flip(low))
        back = flip(intt(np.stack([(key.A[:, i] * hat % Q).sum(1) % Q for i in range(L)], 1)))
        rows = (rows[:, :1280] - back.reshape(len(y), -1)) % Q
    n = rows.shape[1] + 9
    fixed, clash, x = solve(np.concatenate([rows, np.tile(np.eye(9, dtype=np.int64), (runs, 1)), y[:, None]], 1), n, Q)
    s1 = centre((3 * x[:1280, 0].reshape(L, 256) - share[3][:L]) * inv(2))
    right = bool((x[:n - 9, 0] == share[1].ravel()[:n - 9]).all())
    return ceil(fixed, 9), clash, right, right and forge(rng, dict(A=key.A, t=key.t, pk=key.pk), s1)


def part2():
    print("2. Runs of the key test that stall after the opening under chi, solved by linear algebra alone")
    for image, runs, name in ((True, 144, "with the public image of the share"), (False, 314, "without the image")):
        fixed, clash, right, forged_ = stalls(False, runs, image)
        check(f"nu kept, {name}: {fixed} runs fix the share, and one run fewer does not; the share is right: {right}; a forgery passes the verifier: {forged_}", fixed == runs and not clash and right and forged_)
        fixed, clash, right, _ = stalls(True, runs, image)
        check(f"a fresh nu in each run, the same steps on {runs} runs: the equations contradict each other: {clash}; the share is right: {right}", clash and not right)


# ---------- 3. A sum of shown indices from the coordinator ----------

def moved(drop, keys=5, tries=120):
    released = differ = 0
    for seed in range(keys):
        net = Ideal(seed, drop)
        r = start(net)
        r.atts, r.masks, key = [], [], net.key
        for _ in range(tries):
            if not r.atts or not r.masks:
                r.batch(8, 8, sums=16)
            out = r.attempt()
            if out.released:
                a = r.state(out.att, 3)
                sig = assemble(key.A, power2round(key.t)[0], a["ct"], a["w1"], sum(out.rounds[4].values()) % Q, r.g[out.att[0]][out.att[1]], r.view()["P"].c0, sum(out.rounds[6].values()) % Q)
                released, differ = released + 1, differ + (sig is None or sig != stock(key, a["mu"], r.nonce(out.att)))
    return keys * tries, released, differ


def part3():
    print("3. T = 2. The coordinator sends both sums of shown indices, moved by 16 modulo 32")
    tries, released, differ = moved(("adds indices",))
    check(f"signers take the sums: {released} of {tries} attempts release, and {differ} releases differ from those of FIPS 204's loop on the same nonce", released > 0.98 * tries and differ > 0.6 * released)
    tries, released, differ = moved(())
    check(f"all rules, the same messages: {released} of {tries} attempts release, and {differ} differ", released > 0.1 * tries and differ == 0)


part1()
part2()
part3()
sys.exit(1 if bad else 0)
