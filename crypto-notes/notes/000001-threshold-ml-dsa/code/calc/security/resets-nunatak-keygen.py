"""Nunatak, key generation under copies: plays against the specified form, and against this form less the rules that a line names.

Run: python3 resets-nunatak-keygen.py
The parties are those of _nunatak_keygen.py, whose head lists what is real, what is ideal and the rules. The first line checks
them against code/nunatak/vectors/keygen.txt. Party 0 deals, and parties 1 and 2 are the first and the second signer, unless a line says otherwise. A play reads
the corrupt party and the messages, and it sends messages to copies of honest processes. The key counts as recovered if s1 is
that of the stored shares and signs a new message for the verifier of the package cryptography. It takes some minutes on four cores, and 3 GB.
"""
import math
import multiprocessing
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric import mldsa

from _nunatak_keygen import *

DEALER, FIRST, SECOND = ROLES = (0, 1, 2)
S1 = L * N


def start(seed, bad, drop, stop=9, number=0, roles=ROLES):
    return np.random.default_rng(seed), Run(lambda name, i: shake256(b"%d %d %s %d" % (seed, number, name.encode(), i), 32), roles, bad, drop, stop)


def won(run, s1, rng, message=b"never approved"):
    """The judge of a recovered key."""
    if s1 is None or (s1 != run.key()[:S1]).any():
        return False
    pk = run.cheater(9).pk
    A, t1 = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N)
    while True:
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        ct, c = challenge(message_hash(pk, message), high(apply(A, y)))
        if sig := finish(A, t1, high(apply(A, y)), ct, c, y + zmul(c, s1.reshape(L, N))):
            mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
            return True


# The adversary's linear algebra modulo q. Floats hold integers below 2^53, so each step is exact.
def reduced(a):
    a -= np.rint(a * (1 / Q)) * Q
    return a


def pivots(P):
    """Rows of P that form an invertible square, and its inverse."""
    (count, width), order = P.shape, []
    A, free = np.concatenate([P, np.eye(count)], 1), np.ones(count, bool)
    for k in range(width):
        column = reduced(A[:, k].copy())
        at = np.flatnonzero(free & (column != 0))
        if not len(at):
            return None, None
        row = reduced(reduced(A[at[0]].copy()) * centre(pow(int(column[at[0]]), -1, Q)))
        A -= np.outer(column, row)
        A[at[0]], free[at[0]] = row, False
        order.append(at[0])
    return order, reduced(A[order][:, width:][:, order])


def solved(M, size=256):
    """The one solution of the equations in the rows of M, whose last column holds the values, or None. M is centred and is overwritten."""
    m, n = M.shape[0], M.shape[1] - 1
    for a in range(0, n, size):
        b = min(a + size, n)
        live, count = a + np.flatnonzero(M[a:, a:b].any(1)), b - a + 16
        while (found := pivots(M[live[:count], a:b].astype(float)))[0] is None and count < len(live):
            count *= 2
        if found[0] is None:
            return None
        top = live[found[0]]
        X = reduced(found[1] @ M[top, b:].astype(float))
        M[top[top >= b], a:] = M[np.setdiff1d(np.arange(a, b), top), a:]
        M[a:b, b:] = X
        for c in range(b, m, size):
            M[c:c + size, b:] = reduced(M[c:c + size, b:] - M[c:c + size, a:b].astype(float) @ X)
    if M[n:, n].any():
        return None
    x = M[:n, n].astype(float)
    for a in reversed(range(0, n, size)):
        x[:a] = reduced(x[:a] - M[:a, a:min(a + size, n)].astype(float) @ x[a:a + size])
    return x.astype(np.int64) % Q


def matrix(rho):
    """The map from (s1, s2) to t."""
    A = apply(expand_a(rho), np.eye(S1, dtype=np.int64).reshape(S1, L, N)).reshape(S1, -1).T
    return np.concatenate([A, np.eye(K * N, dtype=np.int64)], 1)


def unfolded(c, level, coins, wt=None):
    """c holds the factors of the folded vector of this level of proof 2 in some values. Gives the factors of the table, eleven rows for each value."""
    for i in range(level, 2, -1):
        c = (c[:, None] @ times(lag(1, sizes(2)[i - 3], coins[i - 1])) % Q).reshape(len(c), -1, DEG)[:, :(704, 118, 24)[i - 3]]
    c = c if wt is None else emul(c, wt.repeat(4, 0))
    return np.moveaxis(c[:, None] @ times(lag(1, LANES, coins[1])) % Q, 3, 1).reshape(-1, 4 * C)


# The plays, each with its outcome and words for its line, and their moves.
def other_ciphertext(run, rng, pick):
    """The cheater encapsulates to the dealer, so it sends a copy another ciphertext. It sees its new digits ahead, and it may pick among ciphertexts."""
    me, tries = run.cheater(2), 0
    while True:
        e, tries = run.cheater(1), tries + 1
        e.ss[DEALER], ct = encapsulate(e.ek(DEALER), rng.bytes(32))
        e.B1[SECOND] = ct + e.B1[SECOND][1568:]
        e.keys(run.to(SECOND, 1))
        if not pick or (e.x[e.B] != me.x[e.B]).reshape(C, 2).all(1).sum() >= S1 + 8:
            return e, run.copy(DEALER, 1).step(2, {FIRST: run.out[1][FIRST][DEALER], SECOND: e.bind()[DEALER]}), tries


def other_key(run, rng, both):
    """Party 2 deals and encapsulates to the cheater, party 1, which sends a copy another key. The run digest reads this key, so party 0 must authenticate a new digest."""
    e, d = run.cheater(0), run.copy(2, 0)
    e.dk[2] = rng.bytes(64)
    e.B0[1] = e.B0[1][:32] + kem_key(e.dk[2]).public_key().public_bytes_raw()
    mine, theirs = e.r1(run.to(1, 0)), d.step(1, {0: run.out[0][0][2], 1: e.B0[1]})
    first = run.copy(0, 0).step(1, {1: e.B0[1], 2: run.out[0][2][0]}) if both else run.out[1][0]
    out = d.step(2, {0: first[2], 1: mine[2]})
    e.keys({0: first[1], 2: theirs[1]})
    return e, out, 1


def dealers(seed, drop, copies, again, option):
    """The second signer is corrupt. Copies of the dealer agree other pair keys with it, and deal again. The fresh strings stay, since a copy repeats them."""
    rng, run = start(seed, SECOND, drop) if again == other_ciphertext else start(seed, 1, drop, roles=(2, 0, 1))
    me, alive = run.cheater(9), np.ones((2 * C, 3), bool)
    for _ in range(copies):
        try:
            e, out, tries = again(run, rng, option)
        except Refused as why:
            return False, f"abort {why}"
        o2 = read23(e.take({e.D: out[e.me]}, e.D, 2)[:32384])
        for g in range(3):
            alive[:, g] &= ((hot((g + me.x[e.B]) % 3) - hot((g + e.x[e.B]) % 3) - me.o2 + o2) % Q == 0).reshape(-1, 2).all(1)
    sure, s = (alive.sum(1) == 1).reshape(C, 2).all(1), lift((alive.argmax(1) + me.x[me.B] + me.x[me.C]) % 3)
    A, rows, unknown = matrix(me.rho), sure[S1:], np.flatnonzero(~sure[:S1])
    x = solved(centre(np.c_[A[rows][:, unknown], (me.t - A @ (s * sure))[rows]]).astype(np.float32))
    if x is not None:
        s[unknown] = centre(x)
    return x is not None and won(run, s[:S1], rng), f"{sure.sum()} of {C} values read" + (f", a ciphertext picked among {tries}" if tries > 1 else "")


def equal(seed, drop, look):
    """The dealer is corrupt. Copies of the second signer get dealt values that keep d2 exactly on a guessed digit. The dealer compares digests or frames."""
    rng, run = start(seed, DEALER, drop)
    me, guess, copies = run.cheater(2), np.full(2 * C, 2), 0
    seen = lambda out: me.unpad({SECOND: out[DEALER]}, SECOND, 3)[:64] if look == "digests" else out[FIRST][:8128]
    for place in range(2 * S1):
        for g in (0, 1):
            o = me.o2.copy()
            o[2 * place:2 * place + 2] += KS[g, 2], -KS[g, 1]
            out = run.cheater(2).deal(pack23(o % Q), me.M)
            copies += 1
            if seen(run.copy(SECOND, 2).step(3, {DEALER: out[SECOND], FIRST: run.out[2][FIRST][SECOND]})) == seen(run.out[3][SECOND]):
                guess[place] = g
                break
    return won(run, lift((me.x[me.A] + me.x[me.B] + guess) % 3)[:S1], rng), f"{copies} copies"


def shifted(seed, drop, copy_first=True):
    """The first signer is corrupt. It proves the true d1 to a copy of the second signer, and then a false one to the process that goes on."""
    rng, run = start(seed, FIRST, drop, 1)
    e, x = run.cheater(1), run.copy(SECOND, 1)
    x.step(2, run.to(SECOND, 1))
    e.keys(run.to(FIRST, 1))
    z, shift = rng.integers(0, Q, DEG), rng.integers(-1000, 1001, C)
    if copy_first:
        e.half(x.show)
        z = e.seen[1]

    def bend(wt):
        """The value at node 17 moves so that the claim at z is the true one."""
        w, move = lag(1, 31, z), np.zeros((15, DEG), np.int64)
        move[0] = -emul(inner(w[:LANES], shift.reshape(LANES, -1) % Q @ wt % Q), einv(w[LANES]))
        return move
    try:
        run.go(2, 9, lambda e, m, ask: e.keys(m) or e.half(ask, shift, bend))
    except Refused as why:
        return False, f"abort {why}"
    return bool((run.key() == run.drawn() + shift).all() and (image(run.cheater(9).rho, run.key()) == run.cheater(9).t).all()), "all 2816 places chosen"


def finals(seed, drop, how, count=886):
    """The dealer is corrupt. Copies of both signers get false dealings, or other forms of the true one, and the first signer sends its final of proof 2.
    Each final is eleven equations in the 11,264 factors of piece C and the mask pv, and t gives 1,536 more."""
    number = 0
    while True:
        rng, run = start(seed, DEALER, drop, 2, number)
        small, number = np.flatnonzero(run.cheater(2).o2 < (1 << 23) - Q), number + 1
        if how == "false" or 2 ** len(small) >= count:
            break
    run.go(3, 9)
    me, M, at, stops, chains = run.cheater(9), np.zeros((K * N + DEG * count, 4 * C + DEG + 1), np.float32), K * N, {}, set()
    g = W * (hot((me.x[me.A] + me.x[me.B]) % 3) - pow(3, -1, Q)) % Q  # a value of the key is the sum of g times the four factors
    M[:at, :4 * C], M[:at, -1] = centre(matrix(me.rho).repeat(4, 1) * g), centre(me.t)
    for n in range(count):
        e, o, y, f = run.cheater(2), me.o2.copy(), run.out[3][SECOND], run.out[4][FIRST]
        try:
            if n:
                if how == "false":
                    o[0] = (o[0] + n) % Q
                else:
                    o[small] += Q * (n >> np.arange(len(small)) & 1)
                out, x = e.deal(pack23(o), e.M if how == "false" else None), run.copy(FIRST, 2)
                y = run.copy(SECOND, 2).step(3, {DEALER: out[SECOND], FIRST: run.out[2][FIRST][SECOND]})
                x.step(3, {DEALER: out[FIRST]})
                f = x.step(4, {SECOND: y[FIRST]})
        except Refused as why:
            stops[str(why)] = stops.get(str(why), 0) + 1
            continue
        dgs = e.unpad({SECOND: y[DEALER]}, SECOND, 3)[:384]
        if dgs in chains:
            continue
        chains.add(dgs)
        coins = chain(e.sid, 2, dgs)
        w, v = lag(0, 5, coins[5]), decode(e.unpad({FIRST: f[DEALER]}, FIRST, 4))[0]
        M[at:at + DEG] = centre(np.c_[unfolded(w[None, 1:], 5, coins), times(w[0]).T, v])
        at += DEG
    x = solved(M[:at])
    s1 = None if x is None else centre((g * x[:4 * C] % Q).reshape(C, 4).sum(1))[:S1]
    words = f"{count - 1} copies of each, {len(chains) - 1} new chains" + "".join(f", {k} aborts {why}" for why, k in stops.items())
    return won(run, s1, rng), words + (f", run {number} with {len(small)} values of two forms" if how == "forms" else "")


def masks(seed, drop, count=21):
    """The first signer is corrupt. It sends copies of the second signer other values of delta_1, and subtracts the levels of proof 2.
    Level 1 gives nothing new after 16 copies, and level 5 holds five unknown elements, so a copy then gives 31 values of eleven equations each. The
    unknowns are the 11,264 factors from o2 and the mask pu, and t gives 1,536 more equations."""
    rng, run = start(seed, FIRST, drop)
    M, E, at = np.zeros((K * N + 165 * 16 + 341 * count, 4 * C + DEG + 1), np.float32), spread(1, LANES, 31), K * N
    order, me = rng.permutation(len(M)), run.cheater(9)
    A = matrix(me.rho)  # a value of the key is d1 + s_A + 3 x_C + x'_C - 4, plus the four products of proof 2
    M[order[:at], :4 * C], M[order[:at], -1] = centre(A.repeat(4, 1) * me.v(2)), centre(me.t - A @ ((me.d1 + me.s[me.A] + lift(me.x[me.C])) % Q))
    for n in range(-1, count):
        e, y = run.cheater(2), run.out[3][SECOND]
        if n >= 0:
            y = run.copy(SECOND, 2).step(3, {DEALER: run.out[2][DEALER][SECOND], FIRST: e.half(delta=rng.bytes(64))[SECOND]})
        b = e.unpad({SECOND: y[FIRST]}, SECOND, 3)
        e.delta[SECOND], st, sent = b[:64], b[64:8160], b[8160:-99]
        coins, v = chain(e.sid, 2, e.digests(2, st, sent)), e.v(2)
        first = E[:, :, None] * (E @ v.reshape(LANES, -1) % Q)[:, None] % Q
        rows, mask = [(first[:, None] * coins[0].repeat(4, 0).T[:, None] % Q).reshape(-1, 4 * C)], np.zeros((561, DEG), np.int64)
        vec = across(2, v, coins[1])
        for i, k in enumerate(sizes(2)):
            lo = int(i < 3)
            V, S = blocks(vec, k, None if lo else e.pv(2)), np.concatenate([np.eye(k - lo + 1, dtype=np.int64)[:-1], spread(lo, k, 2 * k - lo)])
            c = S[:, :, None, None] * (np.tensordot(S, V, 1) % Q)[:, None] % Q
            rows.append(unfolded(c[:, 1 - lo:].reshape(len(S), -1, DEG)[:, :len(vec)], i + 2, coins, coins[0]))
            if lo:
                vec = fold(V, lag(1, k, coins[i + 2]))
        mask[-110:] = np.swapaxes(times(c[:, 0, 0]), 1, 2).reshape(-1, DEG)
        both = np.c_[np.concatenate(rows), mask, decode(sent).reshape(-1)]
        if n < 0:
            true = both
        else:
            keep = np.r_[165 * (n >= 16):451, 462:517]
            M[order[at:at + len(keep)]], at = centre(both - true)[keep], at + len(keep)
    x = solved(M)
    o = None if x is None else (e.o1 + x[:4 * C] * inverse(W)) % Q
    return won(run, None if x is None else lift((o[0::2] + 2 * o[1::2] + e.x[e.C]) % 3)[:S1], rng), f"{count} copies"


def vectors():
    """The run of section 8 gives the stored transcript and public key."""
    stored = dict(x.split(" = ") for x in (Path(__file__).resolve().parents[2] / "nunatak/vectors/keygen.txt").read_text().splitlines()[1:])
    run = Run(lambda name, i: shake256(b"harness/seed" + bytes(8) + b"nunatak/keygen-vectors/%s/%d" % (name.encode(), i), 32), (2, 0, 1), 0, set())
    note = lambda up, k, i, m: bytes([0, up]) + b"".join(x.to_bytes(8, "little") for x in (k, i, len(m))) + m
    joined, all_ = lambda d, both=False: b"".join(d[j] for j in sorted(d)[:1 if both else 2]), b""
    for k in range(10):
        all_ += b"".join(note(0, k, i, bytes([k][:k not in (0, 2)]) + joined(run.to(i, k - 1))) for i in range(3))
        all_ += b"".join(note(1, k, i, joined(run.out[k][i], k < 2)) for i in range(3 * (k < 9)))
    return shake256(all_, 32).hex() == stored["generation transcript"] and run.cheater(9).pk.hex() == stored["generation pk"], ""


def forms():
    """The count of dealt values below 2^23 - q is binomial."""
    n, p = 4 * C, ((1 << 23) - Q) / Q
    return True, f"{n * p:.1f} on average, and at least ten in {1 - sum(math.comb(n, k) * p ** k * (1 - p) ** (n - k) for k in range(10)):.2f} of all runs"


def honest(drop):
    _, run = start(1, DEALER, drop)
    return bool((run.key() == run.drawn()).all()), ""


KEY, SHIFT, OK = ("recovered", "not recovered"), ("a shifted key is stored", "refused"), ("ok", "FAIL")
LINES = [("check", "an honest run gives the transcript and the public key of the vectors", OK, vectors)]
LINES += [("check", f"an honest run without '{x}' stores the key of its digits", OK, honest, {x}) for x in ("name", "salt", "coins", "test", "apart", "one form", "packed", "tags", "held", "joined")]
LINES += [("count", "dealt values with two forms in 23 bits", OK, forms)]
for seed in (1, 2):
    for kind, drop, form in (("event", {"name"}, "a name on fresh strings only"), ("mend", set(), "all rules")):
        LINES += [(kind, f"{text} of the dealer on other ciphertexts, {form}, seed {seed}", KEY, dealers, seed, drop, n, other_ciphertext, n == 1) for n, text in ((2, "two copies"), (1, "one copy"))]
        LINES += [(kind, f"party 2 deals, two copies of it and of the first signer on other keys, {form}, seed {seed}", KEY, dealers, seed, drop, 2, other_key, True)]
    LINES += [("control", f"party 2 deals, two copies of it alone on other keys, a name on fresh strings only, seed {seed}", KEY, dealers, seed, {"name"}, 2, other_key, False)]
    LINES += [("event", f"a false d1 after one copy of the second signer, hidden coins, seed {seed}", SHIFT, shifted, seed, {"coins"}),
              ("control", f"a false d1 with no copy, hidden coins, seed {seed}", SHIFT, shifted, seed, {"coins"}, False),
              ("mend", f"a false d1, bent to the first point of the proof of the true one, all rules, seed {seed}", SHIFT, shifted, seed, set())]
LINES += [("event", "equal digests at copies of the second signer, without the dealing in the salt", KEY, equal, 1, {"salt"}, "digests"),
          ("mend", "equal digests at copies of the second signer, all rules", KEY, equal, 1, set(), "digests"),
          ("event", "equal frames, with d2 in a frame of its own and no digest of the dealing in tags", KEY, equal, 1, {"joined", "tags"}, "frames"),
          ("mend", "equal frames, with d2 in a frame of its own and the digest in its tag", KEY, equal, 1, {"joined"}, "frames"),
          ("mend", "equal frames, with the specified bodies and no digest of the dealing in tags", KEY, equal, 1, {"tags"}, "frames"),
          ("control", "equal frames, with the specified bodies and a constant digest of the dealing", KEY, equal, 1, {"held"}, "frames"),
          ("event", "finals on false dealings, with the test of proof 0 after the final of the first signer", KEY, finals, 1, {"test"}, "false"),
          ("mend", "finals on false dealings, all rules", KEY, finals, 1, set(), "false"),
          ("event", "levels of proof 2 under a salt that reads delta_1", KEY, masks, 1, {"apart"}),
          ("mend", "levels of proof 2, all rules", KEY, masks, 1, set()),
          ("event", "finals on other forms of the dealing, with values of q or more reduced and delta_2 on the bytes", KEY, finals, 1, {"one form", "packed"}, "forms"),
          ("mend", "finals on other forms of the dealing, with values of q or more reduced and delta_2 on the values", KEY, finals, 1, {"one form"}, "forms"),
          ("mend", "finals on other forms of the dealing, with values of q or more refused and delta_2 on the bytes", KEY, finals, 1, {"packed"}, "forms"),
          ("mend", "finals on other forms of the dealing, all rules", KEY, finals, 1, set(), "forms")]


def played(n): return LINES[n][3](*LINES[n][4:])


if __name__ == "__main__":
    with multiprocessing.Pool(4) as pool:
        for (kind, text, words, *_), (got, more) in zip(LINES, pool.imap(played, range(len(LINES)))):
            if words == OK:
                print(f"{kind:7} | {text} | {more or words[not got]}", flush=True)
            else:
                report(kind, f"{text}: {more}", got, words)
