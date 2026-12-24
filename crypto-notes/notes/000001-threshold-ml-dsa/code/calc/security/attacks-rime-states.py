#!/usr/bin/env python3
"""Three lines of Rime's sessions, each dropped alone: a state names its group and party, the token hashes the handle,
and a mask hashes the number of the attempt (specs/rime.md, section 8).
Run: python3 attacks-rime-states.py      (it imports code/rime/reference; five to nine minutes on four cores)

Parties run the reference at ML-DSA-65's sizes, on sound sources, and no state is copied. A state keeps its nonces, as
step 5 of the specification says, where the reference forms them again. Links are ideal. The coordinator lies, and it
reads messages and the shares of corrupt parties. A judge alone reads honest secrets. The play on two places steers on
512 of the 4,096 offsets, which changes no step of a signer's test."""
from contextlib import nullcontext
from math import sqrt

from _rime_hosts import *


# A state names its group and party. With the rule, each pair of group and party has a table of states of its own.
# Without it, a host finds a state by its handle alone.

def one_table(named, *p):
    for x in p[1:]:
        x.x.states = x.x.states if named else p[0].x.states


def flagged(p, message):
    """Suite 2 up to the accept bits. Gives the coordinator and the Respond requests, or None."""
    co = revealed(p, committed(p), message)
    return co, co.respond_requests({i: p[i].sign(b) for i, b in co.asks.items()})


def two_keys(named, seed, C, honest=False, count=20):
    """2 of 3, signers 1 and 2, of which those in C are corrupt. Each honest host holds keys A and B of one description.
    Sessions run under A up to the accept bits, and Respond goes to the processes of B. The coordinator sums the
    responses, less the masks that C can form. In an honest run B is A."""
    A, B, S = born(2, 2, 3, seed), born(2, 2, 3, seed, run=int(not honest)), (1, 2)
    a, who = processes(A, S, seed), [i for i in S if i not in C]
    b = a if honest else processes(B, S, f"{seed}/b")
    for i in who:
        one_table(named, a[i], b[i])
    left = fit = refused = 0
    for _ in range(count):
        co, asks = flagged(a, b"one")
        if not asks:
            continue
        states = {i: a[i].x.states[co.m[i].hd] for i in who}  # read by the judge alone
        z = sum(core.unpack(b[i].respond(asks[i]), 23).reshape(-1, 1280) for i in who) % q
        for k, total in zip(map(int, np.flatnonzero(co.wanted)), z):
            total = unmasked({l: B.shares[l] for l in C}, who[0], S, label(co), k, total)
            c, nonces = co.picks[k].c, {i: states[i].nonces[k] for i in who}
            coins = {i: [core.num(core.F(A.shares[i].key, core.COIN, m, core.H(B.P, b"coin", [states[i].tk, states[i].lb, le(k, 2)]))[:8]) for m in range(64)] for i in who}
            left += 1
            fit += (total == (sum(nonces.values())[:1280] + core.times(c, rest(B, who, S))) % q).all()
            refused += not all(core.accept(B.P, c, core.share(B.P, B.shares[i].pieces, i, S), nonces[i], coins[i]) for i in who)
    return f"{left} values left, {fit} are nonces of A plus c times shares of B, and Accept for these shares, on the coins that passed, refuses {refused}"


def few(old, P, rho, w):
    a0, a1, turns = core.columns(65, rho)
    w, r = core.phase(np.frombuffer(w, np.int64)), (core.isqrt(P.hid**2 + 49 * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    near = core.excess(r, (turns + core.coarse(w + a1).astype(np.int16)) % 256 - 128).astype(np.float32)
    e = int(np.argmin(np.einsum("ep,ep->e", near, near)))
    return e, w + a1 + core.rotate(a0, e)


def two_places(named, part, count):
    """2 of 2, nobody corrupt. One host holds both places. Both Respond requests go to place 2, so both values lie under
    one mask. Their difference is y_1 - y_2, and the opened cells give y'_1 - y'_2 up to rounding."""
    key, S = born(2, 2, 2, "places"), (1, 2)
    p, P, V = processes(key, S, f"places/{part}"), key.P, key.P.places[0].V
    one_table(named, p[1], p[2])
    gaps = [pieces(x)[1,] - pieces(x)[2,] for x in (key, born(2, 2, 2, "another key"))]  # the judge's: share 2 less share 1
    weight, sums = np.repeat([1 / (64 * V), 1 / (2 * V + 2 * 2**26 / 12)], [1280, 1536]), np.zeros(5)
    with changed("_best_offset", few):
        for _ in range(count):
            co, asks = flagged(p, b"one")
            if not asks:
                continue
            z = {i: core.unpack(p[2].respond(asks[i]), 23).reshape(-1, 1280) for i in S}
            cells = {i: split((co.m[i].sw - co.m[i].pad) % 1024, 1536) for i in S}
            for k, d in zip(map(int, np.flatnonzero(co.wanted)), core.centred(z[1] - z[2])):
                w = (cells[1][k] - cells[2][k]) * q >> 10
                seen = np.concatenate([d, core.centred(w - core.image(P, key.g.rho, np.concatenate([d, np.zeros(1536, np.int64)])))])
                shifts = [core.times(co.picks[k].c, gap) for gap in gaps]
                sums += [1, *((x * weight) @ shift for shift in shifts for x in (seen, shift))]
    return sums


# The token hashes the handle.

def same_salt(rule, T, N, seed):
    """Nobody corrupt. The coordinator sends one salt in up to five sessions on new handles, and sums all responses."""
    key, S = born(1, T, N, seed), tuple(range(1, T + 1))
    p = processes(key, S, seed)
    for x in p.values():
        x.words = [b"%d" % m for m in range(5)]
    with nullcontext() if rule else without(b"token", 2):
        seen = []
        for message in p[1].words:
            seen.append(answered(p, revealed(p, committed(p), message), S))
            if any(forges(key, 0, a, seen[-1]) for a in seen[:-1]):
                return f"key after {len(seen)} sessions"
    return "no key after 5 sessions"


# A mask hashes the number of the attempt.

def residues(rule, T, N, C, S, p, seed):
    """One session, in which the least signer alone is asked to sign. L times the difference of two of its responses is
    L (y - y') + (c - c') times its integer share. Modulo a prime p that divides L, this leaves (c - c') times the pieces
    whose weight in the share p does not divide. One of them, U, is unknown to the corrupt parties."""
    key = born(1, T, N, seed)
    P, U = key.P, tuple(sorted(C)) if C else next(U for U in core.subsets(N, T - 1) if not set(U) & set(S))
    x = processes(key, S, seed)
    with nullcontext() if rule else without(b"mask", 1):
        co = revealed(x, committed(x), b"one")
        (c, z), *more = bare(key, C, co, S[0], answered(x, co, S[:1])).values()
    held = {W: s for l in C for W, s in key.shares[l].pieces.items()}
    known = sum(core.weight(P, S[0], S, W) * held[W][:1280] for W in core.held(P, S[0]) if W in held) + np.zeros(1280, np.int64)
    assert all(W == U or W in held or core.weight(P, S[0], S, W) % p == 0 for W in core.held(P, S[0]))
    unit = pow(core.weight(P, S[0], S, U), -1, p)
    rows = [(c - c2, (core.centred(P.L * (z - z2) % q) - core.times(c - c2, known)) * unit) for c2, z2 in more]
    truth = pieces(key)[U][:1280] % p  # the judge's
    if p == 3:
        assert solve_mod(3, [(d, 0 * x) for d, x in rows]) is not None, "the differences of challenges fix too little"
        s = solve_mod(3, rows)
        return "no value fits the equations" if s is None else f"{(s == truth).sum()} of 1280 residues right"
    # Each challenge has odd weight, so each difference has the factor X + 1 modulo 2, and a solution and its complement
    # fit alike. The one whose first bit is 0 is taken.
    s = first_bit_zero(rows)
    if s is None:
        return "no value fits the equations"
    up_to = all((a == b).all() or (a != b).all() for a, b in zip(s.reshape(5, 256), truth.reshape(5, 256)))
    guess = np.concatenate([a if a.sum() < 128 else 1 - a for a in s.reshape(5, 256)])  # four of nine values are odd
    return f"each polynomial or its complement: {up_to}; right after a guess by weight: {sum((a == b).all() for a, b in zip(guess.reshape(5, 256), truth.reshape(5, 256)))} of 5"


def first_bit_zero(rows):
    M = np.concatenate([np.concatenate([np.array([core.rotate(c, e) for e in range(1, 256)]).T, x.reshape(-1, 256).T], 1) for c, x in rows]) % 2
    for col in range(255):
        live = np.flatnonzero(M[col:, col])
        assert len(live), "the differences of challenges fix too little"
        M[[col, col + live[0]]] = M[[col + live[0], col]]
        others = np.flatnonzero(M[:, col])
        M[others[others != col]] ^= M[col]
    return None if M[255:].any() else np.concatenate([np.zeros((1, 5), np.int64), M[:255, 255:]]).T.flatten()


if __name__ == "__main__":
    print("A state names its group. Suite 2, 2 of 3, 20 sessions under key A, Respond under key B.")
    jobs = [(two_keys, named, seed, C) for C in ((2,), ()) for named in (False, True) for seed in "ab"]
    for (_, named, _, C), r in zip(jobs, each(jobs)):
        print("one host, co-signer corrupt," if C else "two hosts, nobody corrupt,", "control, the rule kept:" if named else "dropped:", r)
    for C in ((2,), ()):
        print("co-signer corrupt," if C else "nobody corrupt,", "control, an honest run, in which B is A:", outcome(two_keys, True, "a", C, True))

    print("\nA state names its party. Suite 2, 2 of 2, nobody corrupt, both states answer at place 2.")
    n, top, bottom, other, below = sum(each([(two_places, False, part, 1200) for part in range(4)]))
    print(f"dropped: {n:.0f} differences lean by {top / bottom:.2f} +- {1 / sqrt(bottom):.2f} of c times the difference of the two shares")
    print(f"control, the same differences against the shares of another key: {other / below:.2f} +- {1 / sqrt(below):.2f}")
    print("control, the rule kept:", outcome(two_places, True, 0, 1))

    print("\nThe token hashes the handle. Suite 1, nobody corrupt, one salt in all sessions.")
    jobs = [(same_salt, rule, T, N, seed) for T, N, seeds in ((2, 3, "abcd"), (3, 5, "ab")) for rule in (False, True) for seed in seeds]
    results = each(jobs)
    for T, N in ((2, 3), (3, 5)):
        for rule in (False, True):
            print(f"{T} of {N},", "control, the rule kept:" if rule else "dropped:", tally([r for j, r in zip(jobs, results) if j[1:4] == (rule, T, N)]))

    print("\nA mask hashes the number of the attempt. Suite 1, the responses of party 1 in one session.")
    cases = [(2, 3, (), (1, 2), 2), (3, 5, (4, 5), (1, 2, 4), 2), (3, 5, (4, 5), (1, 2, 3), 3)]
    jobs = [(residues, rule, *case, seed) for case in cases for rule in (False, True) for seed in "ab"]
    for (_, rule, T, N, C, S, p, seed), r in zip(jobs, each(jobs)):
        print(f"{T} of {N}, corrupt {list(C)}, signers {list(S)}, modulo {p},", "control, the rule kept:" if rule else "dropped:", r)
