"""The coordinator, the ideal engine and the moves of lattice_commit_inputs.py. Party 1 is honest, and so is one more party in split and crossed. Each play gives True if the move worked."""
import hashlib

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _lattice_commit import *
from _moulin_pick import Matrix, centre, decompose, encode_signature, expand_a, pack, power2round, rotations
from _moulin_late import sample_in_ball

GOAL, MSG, ONES = flow(64, "named ahead"), b"block", np.ones((COLS, 256), np.int64)
number = lambda x: int.from_bytes(x, "little")
rest = lambda pieces: ((number(GOAL) - number(total(pieces))) % 2**512).to_bytes(64, "little")
rho_of = lambda sd: (sum(int(x) * P**i for i, x in enumerate(sd.ravel()[:10])) % 2**256).to_bytes(32, "little")
turn = lambda c, v: np.concatenate([rotations(x) @ c for x in v.reshape(-1, 256)])


class World(Net):
    """truth holds the values that parties commit to. Only the judges at the end of a play read it."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.truth = {}


def signs(rho, s, pk, g):
    """A holder of s signs as FIPS 204 does, and the stock verifier judges under pk."""
    A, mu = Matrix(expand_a(rho)), hashlib.shake_256(hashlib.shake_256(pk).digest(64) + b"\0\0" + MSG).digest(64)
    t0 = power2round((A.times(s[:1280]) + s[1280:]) % Q)[1]
    for _ in range(60):
        y = g.integers(1 - 2**19, 2**19 + 1, 1280)
        w = A.times(y)
        ct = hashlib.shake_256(mu + pack(decompose(w)[0], 4)).digest(48)
        c = sample_in_ball(ct)
        z, r = y + turn(c, s[:1280]), (w - turn(c, s[1280:])) % Q
        h = decompose((r + turn(c, t0)) % Q)[0] != decompose(r)[0]
        if np.abs(z).max() < 2**19 - 196 and np.abs(decompose(r)[1]).max() < (Q - 1) // 32 - 196 and h.sum() <= 55:
            try:
                mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(encode_signature(ct, z, h), MSG)
                return True
            except InvalidSignature:
                return False


class Lead:
    """It relays, honest parties first, and it holds the state of the cheaters. It forms the digest of each party from the replies that it sent."""

    def __init__(s, net, who=(1, 2, 3), bad=(2, 3)):
        k = {(i, j): net.rng.bytes(32) for i in who for j in who if i < j}
        s.net, s.who, s.bad, s.sid = net, list(who), bad, net.rng.bytes(32)
        s.p = {j: Member(net, j, {l: k[min(l, j), max(l, j)] for l in who if l != j}, j in bad) for j in who}
        s.dg = dict.fromkeys(who, s.sid)

    def give(s, j, name, **msg):
        for common in msg.keys() & {"got", "y"}:
            s.dg[j] = H("view", s.dg[j], msg[common])
        return getattr(s.p[j], name)(**msg)

    def ask(s, name, **msg):
        out = {j: s.give(j, name, **msg) for j in s.who}
        return None if any(x is None for x in out.values()) else out

    def echo(s, step, name, sent, lie={}, only={}):
        """Hands on an echo. lie replaces listed values, with new tags where a cheater holds the key, and only does so toward one party."""
        out = {}
        for j in s.who:
            got = {l: x[0] for l, x in sent.items() if x is not True} | lie | only.get(j, {})
            tag = lambda l: flow(32, "echo", s.p[l].pairs[j], name, l, j, s.dg[j], got[l]) if l in s.bad else sent[l][1][j]
            out[j] = s.give(j, step, got=got, tags={l: tag(l) for l in got if l != j})
        return None if any(x is None for x in out.values()) else out


def read(C, c, how, rnd=None):
    """The digits under a commitment, from rnd, from six columns of it, or from a last row of zeros."""
    if how == "short":
        rnd = np.zeros((COLS, 256), np.int64)
        rnd[:6] = solve(C[0][:6, :6], c[:6])
    m = (c[6] - (times(C, rnd)[6] if rnd is not None else 0)) * pow(2**18, -1, QC) % QC
    return m & 3


def reopen(C, c, m, how, rnd):
    """An opening of c on the digits m."""
    if how == "wide":
        rnd = np.zeros((COLS, 256), np.int64)
        rnd[:7] = solve(C[0][:, :7], (c - top(m)) % QC)
    if how == "one row":
        rnd = np.zeros((COLS, 256), np.int64)
        rnd[:1] = solve(C[0][6:, :1], (c - top(m))[6:] % QC)
    if how == "wrap":                                                           # the commitment is on zeros, and QC is 1 modulo 4
        m = m * QC
    if how == "gadget":
        rnd, d = rnd.copy(), (3 - m)
        rnd[0], rnd[1] = d & 1, d >> 1
    return rnd, m


def given(how, seed):
    """Matrices that come with the task: a last row of zeros for party 1, or two columns that shift the digits for party 2."""
    a = matrix(seed, 1 if how == "zero" else 2)[0].copy()
    if how == "zero":
        a[6] = 0
    else:
        a[:, :2] = 0
        a[6, 0, 0], a[6, 1, 0] = 2**18, 2**19
    return {1 if how == "zero" else 2: a}


def cheat(C, how, c, size, close, known=None):
    """The commitments of the cheaters, made on sight of c, and a function that gives their openings on sight of the honest one. close gives the digits that reach the aim."""
    M, g, mask = C.p[2].of, C.net.rng, (np.arange(256) < (66 if size == 17 else 256)).astype(np.int64)
    r2, r3, zero = bits(g.bytes(16)), bits(g.bytes(16)), np.zeros(256, np.int64)
    if how == "mirror":
        m3 = close(3 * mask)
        return {2: (times(M(2), ONES) + top(3 * mask) - c) % QC, 3: commit(M(3), r3, m3)}, lambda o: {2: (1 - o[0], (3 * mask - o[1]) % QC), 3: (r3, m3)}
    if how in ("short", "zero", "seen"):
        m2 = close(read(M(1), c, how, known))
        return {2: commit(M(2), r2, m2), 3: commit(M(3), r3, zero)}, lambda o: {2: (r2, m2), 3: (r3, zero)}
    m2 = dict(gadget=zero + 3, tail=1 - mask).get(how, zero)
    r2 = r2 * (np.arange(COLS) >= 2)[:, None] if how == "gadget" else r2
    c2 = commit(M(2), r2, m2)
    return {2: c2, 3: commit(M(3), r3, zero)}, lambda o: {2: (r2, m2) if how in ("tail", "none") else reopen(M(2), c2, close(o[1]), how, r2), 3: (r3, zero)}


def steer(how, seed=None):
    """The total of a toss at party 1 is the string that the adversary named ahead."""
    def play(W):
        C = Lead(W)
        com = C.ask("start", sid=C.sid, who=C.who, send=C.who, tosses=[1], seed=seed, **dict(matrices=given(how, seed)) if how in ("zero", "gadget") else {})
        if how == "own":
            o = bits(W.rng.bytes(16)), digits(rest([string(C.p[j].R["piece"][1][1]) for j in C.bad]))
            sent = C.ask("commitments", got=com | {1: [commit(matrix(seed, 1), *o)]})
            out = sent and C.echo("tossed", ("toss", 0), sent, {1: o})
        else:
            lie, opens = cheat(C, how, com[1][0], 64, lambda m: digits(rest([string(m)])))
            sent = C.ask("commitments", got=com | {j: [c] for j, c in lie.items()})
            out = C.echo("tossed", ("toss", 0), sent, opens(sent[1][0]))
        return bool(out) and out[1] == {1: GOAL}
    return play


def early(W):
    """The opening of the first toss shows the piece of the second."""
    C = Lead(W)
    com = C.ask("start", sid=C.sid, who=C.who, send=C.who, tosses=[1, 2], seed=None)
    sent = C.ask("commitments", got=com)
    return string(read(matrix(None, 1), com[1][1], "seen", sent[1][0][0])) == W.truth[C.sid, 1][2]


def split(W):
    """Two honest parties pass a toss on two totals."""
    C = Lead(W, bad=(3,))
    com = C.ask("start", sid=C.sid, who=C.who, send=C.who, tosses=[1], seed=None)
    o = bits(W.rng.bytes(16)), digits(GOAL)
    sent = {j: C.give(j, "commitments", got=com | ({2: [commit(matrix(None, 2), *o)]} if j == 1 else {})) for j in C.who}
    out = C.echo("tossed", ("toss", 0), sent, only={1: {2: o}})
    return bool(out) and out[1] != out[2]


def keygen(how):
    """The two calls of key generation. Party 1 takes a public key whose secret the adversary holds. With how = None all are honest, and the dealt secret signs."""
    def play(W):
        C, g = Lead(W, bad=(2, 3) if how else ()), W.rng
        sd, s, mine = g.integers(0, P, (4, 3)), g.integers(-4, 5, 2816), g.integers(-4, 5, 2816)
        A = Matrix(expand_a(rho_of(sd)))
        image = lambda x: ((A.times(x[:1280]) + x[1280:]) % Q + Q * g.integers(0, 2**20, 1536)).reshape(512, 3)
        part = {j: [] for j in C.who}
        for y in (sd, image(s)):
            D = g.integers(0, P, y.shape)
            cut = {k: [g.integers(0, P, y.shape) for _ in range(2)] for k in "yDM"}
            for j in C.who:
                part[j].append({k: cut[k][j - 1] if j < 3 else (v - sum(cut[k])) % P for k, v in dict(y=y, D=D, M=fmul(y, D, P)).items()})
        extra = dict(matrices=given(how, None)) if how in ("zero", "gadget") else {}
        out, seen = {j: C.p[j].rows(sid=C.sid, who=C.who, seed=None, calls=part[j], **extra) for j in C.who}, None
        for k in (0, 1):
            false = how and k == 1
            com = C.ask("sums", y=image(mine) if false else sum(out.values()) % P)
            lie, opens = cheat(C, how, com[1][0], 17, lambda m: digits(to_bytes(-of_bytes(string(m)[:17]) % P)), seen) if false else ({}, lambda o: {})
            sent = C.echo("committed", ("commit", k), com, lie)
            seen = sent[1][0][0]
            out = C.echo("checked", ("open", k), sent, opens(sent[1][0]))
            if not out:
                return False
        sd, t = out[1]
        return signs(rho_of(sd), mine if how else s, rho_of(sd) + pack(power2round(t.ravel() % Q)[0], 10), g)
    return play


def tosses(who, send, names, seed):
    """An honest run, in which all take the sum of the pieces."""
    def run(W):
        C = Lead(W, who, ())
        com = C.ask("start", sid=C.sid, who=C.who, send=send, tosses=names, seed=seed)
        out = C.ask("commitments", got={j: com[j] for j in send})
        for k in range(len(names)):
            out = C.echo("tossed", ("toss", k), out)
        return all(x == {t: total(W.truth[C.sid, j][t] for j in send) for t in names} for x in out.values())
    return run


def moved(how, C, c):
    """From a commitment c under the matrix C, a commitment to its copy, complement or rotation, and the map on the opening."""
    if how == "copy":
        return c, lambda o: o
    if how == "complement":
        return (commit(C, ONES, 3 * ONES[0]) - c) % QC, lambda o: (1 - o[0], 3 - o[1])
    first = np.arange(256) == 0
    shift = lambda a, top: np.roll(a, 1, -1) * np.where(first, -1, 1) + top * first    # X a, plus top at the power 0
    return (shift(c, 0) + commit(C, ONES * first, 3 * first)) % QC, lambda o: (shift(o[0], 1), shift(o[1], 3))


def crossed(W, how, other=2):
    """The four tosses of two key generations under all rules, each with two parties. Party 1 is honest in the first, and party number other in the second.
    In toss 2 each cheater lists, at its own number, an entry that it makes from the entry of the honest party in the other run.
    Gives the totals of toss 2 at the two honest parties and their two pieces as numbers, or None if a party refuses."""
    A, B = Lead(W, (1, 2), (2,)), Lead(W, (other, 3 - other), (3 - other,))
    a, b = (C.ask("start", sid=C.sid, who=[1, 2], send=[1, 2], tosses=[1, 2, 3, 4], seed=None) for C in (A, B))
    (ca, fa), (cb, fb) = moved(how, matrix(None, 2), b[other][1]), moved(how, matrix(None, 3 - other), a[1][1])
    put = lambda com, j, c: com | {j: [c if t == 1 else x for t, x in enumerate(com[j])]}
    a, b = A.ask("commitments", got=put(a, 2, ca)), B.ask("commitments", got=put(b, 3 - other, cb))
    for k in range(4):
        la, lb = ({2: fa(b[other][0])}, {3 - other: fb(a[1][0])}) if k == 1 else ({}, {})
        a, b = A.echo("tossed", ("toss", k), a, la), B.echo("tossed", ("toss", k), b, lb)
        if not (a and b):
            return None
    return number(a[1][2]), number(b[other][2]), number(W.truth[A.sid, 1][2]), number(W.truth[B.sid, other][2])
