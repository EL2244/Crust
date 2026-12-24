#!/usr/bin/env python3
"""Two honest builds of Flurry that map one hash to different challenges, on the reference code.
Run: python3 randomness-flurry-builds.py      (it imports the references in specs/reference)
Masks read the hash behind the challenge, so they still cancel. Party 1 runs a build that flips the sign of one entry of c.
T - 1 parties and the coordinator are corrupt, and T - 2 of these parties sign beside party 1 and one more honest party. The
sum of the responses, turned by a known monomial and less what the corrupt shares give, is a small vector less (p/d) s1 for
a public fraction p/d, which shows s1 modulo d. The attack reads messages, the public key and corrupt shares. It ends when
its guess fits the public key, or when no signer set gives a new modulus. Control: the same sessions with one build.
Keys have the plain form. At 3 of 5 each set of corrupt parties is played, and at 7 of 10 one chosen set.
Pair keys are drawn directly, and G is SHAKE256 on the label and the input in place of cSHAKE256, for speed."""
import hashlib, importlib, itertools, random, struct, sys
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
import numpy as np
import _mldsa65 as stock
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")
class St:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n; return s.buf[s.at - n:s.at]
R.G = F.G = lambda label, x: St(bytes([len(label)]) + label.encode() + x)
Q, true_ball, CAP = R.Q, R.SampleInBall, 12   # denominators up to CAP leave room for the noise
true_answer = F.Answer
def other_ball(ct): c = true_ball(ct).copy(); c[np.flatnonzero(c)[0]] *= -1; return c
def weight(nodes, m, x): return prod(Fraction(x - n, m - n) for n in nodes if n != m)
def modq(f): return f.numerator * pow(f.denominator, -1, Q) % Q
def fits(pk, guess):   # t1 2^13 - A s1 is s2 - t0, which is short
    return np.abs(stock.centre((stock.unpack(pk[32:], 10).reshape(6, 256) << 13) - stock.apply(stock.expand_a(pk[:32]), guess))).max() < 1 << 14

def attack(T, D, C, pk, shares, session):
    """shares holds the shares of the corrupt parties, and session(S) gives the messages of one session, or None."""
    known = sum(modq(weight((0, *C), j, 1)) * shares[j].astype(object) for j in C) % Q   # share 1 = alpha s1 + known
    mod, rest, sessions = 1, np.zeros((5, 256), np.int64), 0
    sets = [tuple(sorted((1, h, *K))) for h in D if h != 1 and h not in C for K in itertools.combinations(C, T - 2)]
    frac = lambda S: 2 * weight(S, 1, 0) * weight((0, *C), 0, 1)
    while not fits(pk, R.centre(rest, mod)):
        S = max(sets, key=lambda S: frac(S).denominator // gcd(frac(S).denominator, mod) * (frac(S).denominator <= CAP))
        d = frac(S).denominator
        if mod % d == 0 or d > CAP: break
        sessions += 1
        if (out := session(S)) is None: continue
        c = true_ball(dict(out)["commitment hash"]); a = int(np.flatnonzero(c)[0])
        z = sum(F.below_q(v).astype(object) for n, v in out if n == "response").reshape(rest.shape) % Q
        z = (int(c[a]) * R.X((512 - a) % 512, z) + 2 * modq(weight(S, 1, 0)) * known) % Q     # small - (p/d) s1
        k = ((2 * d * z + Q) // (2 * Q) % d).astype(np.int64)                                 # the nearest multiple of q/d
        got = k * Q % d * pow(frac(S).numerator, -1, d) % d                                   # p s1 = k q modulo d
        new = mod * d // gcd(mod, d)
        table = {(x % mod, x % d): x for x in range(new)}
        rest = np.array([table.get((int(r), int(g)), 0) for r, g in zip(rest.ravel(), got.ravel())]).reshape(rest.shape)
        mod = new
    return sessions, mod, rest

def play(T, N, C, differ, seed):
    rng = random.Random(seed); fresh = lambda n=64: rng.randbytes(n); D = F.b(*range(1, N + 1))
    sk = [R.KeyGen_internal(fresh(32)) for _ in D]
    lst = F.make_list(bytes([65, T, N]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk), fresh())
    pair = {(i, j): fresh(32) for i in D for j in D if i <= j}
    P = {i: R.Obj(sk=sk[i - 1], lst=lst, i=i, epoch=1, count=0, K={j: pair[min(i, j), max(i, j)] for j in D}) for i in D}
    key = {}; list(F.NewKey(P, key, lst, D, struct.pack("<QQB", 1, 900, 0), fresh(32), fresh))
    def answer(p, *rest):
        R.SampleInBall = other_ball if differ and p.i == 1 else true_ball
        try: return true_answer(p, *rest)
        finally: R.SampleInBall = true_ball
    F.Answer = answer
    def session(S):
        try: return list(itertools.takewhile(lambda x: x[0] != "signature", F.Session(P, key, F.b(*S), b"", b"m", fresh(32), fresh)))
        except R.Abort: return None   # the peak test
    sessions, mod, rest = attack(T, D, C, key[0].pk, {j: key[j].share for j in C}, session)
    s1 = R.centre(sum(modq(weight(D[:T], i, 0)) * key[i].share.astype(object) for i in D[:T]) % Q, Q).astype(np.int64)   # the judge
    guess = R.centre(rest, mod)
    forged = stock.forges(key[0].pk, guess, np.random.default_rng(seed))
    return sessions, mod, int((rest == s1 % mod).sum()), int((guess == s1).sum()), int(np.abs(s1).max()), forged

ok = True
for T, N, C in [(3, 5, C) for C in itertools.combinations(range(2, 6), 2)] + [(7, 10, (3, 4, 5, 6, 7, 8))]:
    for differ in (True, False):
        n, mod, right, whole, top, forged = play(T, N, C, differ, 1)
        print(f"{T} of {N}, corrupt {' '.join(map(str, C))}, {'builds differ' if differ else 'control, one build'}: {n} sessions, s1 modulo {mod} right at {right} of 1280,"
              f" whole at {whole}; its largest entry is {top}; {'a forgery' if forged else 'no forgery'}")
        ok &= (right == 1280) == differ and forged == (differ and T == 7) == (whole == 1280)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
