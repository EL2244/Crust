"""Running each step twice stops faults that pass and misses faults that last. Checks on the output miss other faults.

Run: python3 attacks-nilas-run-twice.py      (it imports the reference in specs/reference; about a minute)
Models: Nilas at 17 of 25 (specs/nilas.md), on the reference code with real hashes. Party 1 is honest, and its machine has
one fault. The coordinator and the 16 other signers are the adversary. They run one session and keep what party 1 sends.

The faults, each at one place of party 1's Commit or Answer:
  skip     line 7 of Answer does not add the nonce, so z = c s1
  zero     the buffer of y1 is cleared right after the draw, before the commitment is formed
  weights  the table of weights for y1 reads (0, 0, 0, 0, 631) for (1, 7, 49, 346, 631), so y1 is 0 modulo 631
  inputs   the seed and the hedge are not copied into the input of the draw, so y1 follows from public values
A passing fault strikes the first execution of its place and no later one. A lasting fault strikes each execution from
the first on. The fault on weights is then in the stored table, and it begins after the first sum over the constants.

The guards (the table of hedges in security/randomness-local.md; the specification asks for neither):
  twice    each step runs two times on copies of the state with one seed, and the reply leaves only if both are equal
  aimed    a sum over the constants before each step; a new draw if a polynomial of y1 has under a quarter of its mean
           squared length, four times at most; TestResponse on the own response, commitment and key image before it leaves
A guard that fires ends the process, and nothing more leaves.

The move is the same in every run, and it does not know the fault. From the response z it takes off a guess of the nonce
(zero, or the draw on public inputs) and divides by c modulo q, or it divides by c modulo 631 and lifts. It tests each
candidate on the public key image of party 1, adds the 16 known shares and signs a message that nobody approved.
The judge compares with the true share and runs the verifier of pyca/cryptography.
Control: no fault. The session signs under each guard, and the move gains nothing.
The four faults were picked to show each way in which the guards differ. They are no sample, so their count rates no guard.
"""
import copy
import importlib
import itertools
import random
import struct
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from Cryptodome.Hash import cSHAKE256

import _mldsa65 as M

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R = importlib.import_module("nilas")
H, K, L, Q, Abort, Draw, Enc, Obj, X, matvec, mul, need, pack, unpack = (
    getattr(R, name) for name in "H K L Q Abort Draw Enc Obj X matvec mul need pack unpack".split())

assert R.G("spin", b"abc").read(300) == cSHAKE256.new(b"abc", b"nilas/spin").read(300)
G = R.G = lambda label, x: cSHAKE256.new(x, b"nilas/" + label.encode())  # the same function, in C
T, N, SEEDS, TERMS = 17, 25, 3, struct.pack("<QQB", 1, 900, 0)


# ---- party 1: the steps of the specification on a machine with a fault ----
class Machine:
    def __init__(self, fault, lasting, row):
        self.fault, self.lasting, self.struck, self.weights = fault, lasting, False, row.uy1

    def strikes(self, place):
        hit = place == self.fault and (self.lasting or not self.struck)
        self.struck |= hit
        return hit

    def read_weights(self):
        if not self.strikes("weights"):
            return self.weights
        read = (0,) * (len(self.weights) - 1) + self.weights[-1:]
        if self.lasting:
            self.weights = read
        return read


def constants(m): return H(repr((m.weights, R.THR, R.COS.tolist())).encode(), 8)


def commit(m, p, seeds, floor):
    row = p.lst.row
    need(p.made < row.L, "no nonces left")
    for seed in seeds:
        secret = b"" if m.strikes("inputs") else seed + p.hedge
        st = G("draw-nonce", secret + p.kid + struct.pack("<I", p.made))
        p.made += 1
        op, y1, y2 = st.read(48), Draw(st, m.read_weights(), L), Draw(st, row.uy2, K)
        if m.strikes("zero"):
            y1 = 0 * y1
        if (y1 ** 2).sum(1).min() >= floor:
            cm, pad = R.padded("nonce", p.kid + bytes([p.i]) + op, row.bw)
            opened = Enc((matvec(R.ExpandA(R.rho()), y1) + y2) % Q, row.bw)
            p.nonce, p.opened_nonce = [(p, p.kid, y1, op, cm)], opened
            return cm + pack((opened + pad) % (1 << row.bw), row.bw)
    raise Abort("four draws were too small")


def reveal(m, p, request, message):
    op, p.bound = R.Reveal(p, p.nonce, request, b"", message)
    return op


def answer(m, p, ops, test):
    need(p.bound, "the nonce is spent")
    (_, kid, y1, mu, salt, F, total), row = p.bound.pop(), p.lst.row
    g, (_, _, _, c) = R.challenge_of(p.lst, kid, p.S, mu, salt, F, total, ops)
    e = R.Charge(c)
    need(R.fits(p.ledger, e, p.revealed - p.answered - 1, row), "budget spent")
    p.ledger, p.answered = p.ledger + e, p.answered + 1
    z = mul(c, p.s1) if m.strikes("skip") else X(g[p.p], y1) + mul(c, p.s1)
    need(not test or R.TestResponse(z, g[p.p], p.opened_nonce, c, p.image, row), "the own response fails")
    return pack((z + (1 << row.bz - 1)) % (1 << row.bz), row.bz)


class Guarded:
    """Party 1 behind its guard. Its methods take requests and return replies."""

    def __init__(self, p, guard, fault, lasting, fresh):
        self.p, self.guard, self.fresh, self.m = p, guard, fresh, Machine(fault, lasting, p.lst.row)
        self.listed = constants(self.m)
        mean = 256 * 4096 * sum(u * u for u in p.lst.row.uy1) // 25  # 12.8^2 = 4096 / 25
        self.floor = mean // 4 if guard == "aimed" else 0

    def run(self, step, *inputs):
        if self.guard == "aimed":
            need(constants(self.m) == self.listed, "a constant has changed")
        if self.guard != "twice":
            return step(self.m, self.p, *inputs)
        twin = copy.deepcopy(self.p)
        first, second = step(self.m, self.p, *inputs), step(self.m, twin, *inputs)
        need(first == second, "the two runs differ")
        return first

    def commit(self): return self.run(commit, [self.fresh() for _ in range(4)], self.floor)
    def reveal(self, request, message): return self.run(reveal, request, message)
    def answer(self, ops): return self.run(answer, ops, self.guard == "aimed")


# ---- key generation, with no fault ----
def make_key(seed):
    fresh = random.Random(seed).randbytes
    sk = [R.KeyGen_internal(fresh(32)) for _ in range(N)]
    lst, S = R.parse_list(bytes([65, T, N]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk)), bytes(range(1, T + 1))
    P = [Obj(sk=sk[i - 1], lasting=fresh(64), lst=lst, i=i) for i in S]
    offers = [R.Offer(p, fresh(64)) for p in P]
    F, bodies, salt = [o[:64] for o in offers], [unpack(o[64:], 23) for o in offers], fresh(32)
    kid = R.key_id(lst, S, F, salt, TERMS)
    a = R.exponents(G("turn", kid), T)
    request = TERMS + S + b"".join(F) + salt + pack(sum(X(e, b) for e, b in zip(a, bodies)) % Q, 23)
    ops = [R.Open(p, request, TERMS) for p in P]
    t = [X(a[j], bodies[j] - R.padded("share", lst.lid + S[j:j + 1] + ops[j], 0)[1]) % Q for j in range(T)]
    pk = R.rho() + pack(R.Power2Round(sum(t))[0], 10)
    cert = bytes([T]) + S + pk + TERMS + b"".join(R.Finish(p, ops, fresh(32)) for p in P)
    assert R.CheckCertificate(lst, cert) == (pk, TERMS)
    P[0].image = t[0]  # the own key image, which the aimed checks keep
    return Obj(lst=lst, S=S, kid=kid, pk=pk, t=t, P=P)


# ---- the adversary: the coordinator with parties 2 to 17 ----
def session(key, honest, corrupt, fresh, message):
    """One session. Returns what shows of party 1 and the signature, or None if party 1 has stopped."""
    row = key.lst.row
    try:
        first = honest.commit()
        made = [R.Commit(p, fresh(64)) for p in corrupt]
        replies, salt = [first] + [m[0] for m in made], fresh(32)
        F, bodies = [r[:64] for r in replies], [unpack(r[64:], row.bw) for r in replies]
        mu = R.mu_of(H(key.pk, 64), b"", message)
        g = R.exponents(G("spin", key.kid + mu + salt + b"".join(F)), T)
        total = sum(X(e, b) for e, b in zip(g, bodies)) % (1 << row.bw)
        request = salt + b"".join(F) + pack(total, row.bw) + b"\0" + message
        own = honest.reveal(request, message)
        others = [R.Reveal(p, m[1], request, b"", message) for p, m in zip(corrupt, made)]
        ops = [own] + [o[0] for o in others]
        z = [honest.answer(ops)] + [R.Answer(p, o[1], ops) for p, o in zip(corrupt, others)]
    except Abort:
        return None
    z = [unpack(r, row.bz) - (1 << row.bz - 1) for r in z]
    challenge = R.challenge_of(key.lst, key.kid, key.S, mu, salt, F, total, ops)[1]
    return Obj(z=z[0], g=g[0], c=challenge[3], sig=R.Combine(z, key.pk, challenge, key.S, lambda j: True))


def lifts(s, modulus, A, image):
    """s is known modulo a small prime. Moves up to three large coefficients by the modulus until the image fits."""
    spots = [(i, k) for i, k in zip(*np.nonzero(np.abs(s) > modulus // 3))]
    if len(spots) > 60:  # a share of deviation 90 has about 25 such coefficients, and a random vector about 430
        return
    moves = [-np.sign(s[i, k]) * modulus * X(int(k), A[0, i])[:8] for i, k in spots]
    rest = (image - matvec(A, s))[0, :8]
    for n in range(4):
        for pick in itertools.combinations(range(len(spots)), n):
            if np.abs(R.centre(rest - sum(moves[j] for j in pick), Q)).max() < 1000:
                out = s.copy()
                for j in pick:
                    out[spots[j]] -= np.sign(s[spots[j]]) * modulus
                yield out


def read_share(key, seen):
    """Uses the public values of the key and of the session."""
    row, A = key.lst.row, R.ExpandA(R.rho())
    st = G("draw-nonce", key.kid + struct.pack("<I", 0))
    st.read(48)
    found = [M.divide(seen.z - X(seen.g, y), seen.c) for y in (np.zeros((L, 256), np.int64), Draw(st, row.uy1, L))]
    top = row.uy1[-1]
    inverse, _ = M.solve(np.array([X(k, seen.c) for k in range(256)]).T, np.eye(256, dtype=np.int64)[0], top)
    if inverse is not None:
        found += lifts(R.centre(mul(inverse, seen.z % top), top), top, A, key.t[0])
    return next((s for s in found if R.size(s) < 1200 and R.size(R.centre(key.t[0] - matvec(A, s), Q)) < 1000), None)


def forge(pk, s1, fresh, message):
    rng, A, t1 = np.random.default_rng(list(fresh(16))), M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(K, 256)
    for _ in range(300):
        y = rng.integers(-M.GAMMA1 // 2, M.GAMMA1 // 2, (L, 256))
        w1 = M.high(M.apply(A, y))
        ct, c = M.challenge(M.message_hash(pk, message), w1)
        if sig := M.finish(A, t1, w1, ct, c, y + M.zmul(c, s1)):
            return sig


# ---- the judge ----
def stock(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


def play(key, seed, guard, fault, lasting):
    """Gives (the share is read and a forgery verifies, party 1 stopped, the session signed)."""
    fresh, P = random.Random(repr((seed, guard, fault, lasting))).randbytes, copy.deepcopy(key.P)
    seen = session(key, Guarded(P[0], guard, fault, lasting, lambda: fresh(64)), P[1:], fresh, b"approved")
    if seen is None:
        return False, True, False
    signed = isinstance(seen.sig, bytes) and stock(key.pk, b"approved", seen.sig)
    share = read_share(key, seen)
    if share is None:
        return False, False, signed
    sig = forge(key.pk, share + sum(p.s1 for p in P[1:]), fresh, b"never approved")
    return bool((share == key.P[0].s1).all()) and sig is not None and stock(key.pk, b"never approved", sig), False, signed


keys, guards = [make_key(seed) for seed in range(SEEDS)], ("none", "twice", "aimed")
WANTED = {("skip", False): "100", ("zero", False): "100", ("weights", False): "101", ("inputs", False): "101",
          ("skip", True): "110", ("zero", True): "110", ("weights", True): "110", ("inputs", True): "111", (None, False): "000"}
print(f"forgeries / stops of party 1 / approved signatures, in {SEEDS} sessions on {SEEDS} keys")
print("fault | no guard | run twice | aimed checks")
for (fault, lasting), wanted in WANTED.items():
    cells = [np.sum([play(key, seed, guard, fault, lasting) for seed, key in enumerate(keys)], 0) for guard in guards]
    name = f"{fault}, {'lasting' if lasting else 'passing'}" if fault else "control, no fault"
    print(name, *(f"{a} / {b} / {c}" for a, b, c in cells), sep=" | ", flush=True)
    if [int(cell[0]) for cell in cells] != [SEEDS * int(x) for x in wanted] or not fault and any(c[1] or not c[2] for c in cells):
        sys.exit(f"unexpected results: {name}")
