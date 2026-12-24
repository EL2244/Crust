#!/usr/bin/env python3
"""One-round Rime: the first parts of a signer's columns are read after the session, and a search on challenges forges.
Run: python3 randomness-rime-columns.py      (about five minutes on four cores)

Party 1 is honest and runs the reference, unchanged, in suite 10 (stamped) or 13 (plain). The coordinator and T - 1 signers
are corrupt. The dropped rule is that columns stay secret for ever and are erased with the state.
 1. Party 1 commits to k tokens. Their cells show the images of core and free part, and fix a string w1* for their sum.
 2. For each token the adversary lists contents that pass the test, with the challenge of attempt 0. In the stamped form it
    varies the message that it will have approved, since the counter has two bytes. In the plain form one message serves.
 3. It hashes other messages with w1*, looks for c_1 + ... + c_k = c*, and sends one Sign for each token.
 4. After the session it reads the first parts of the columns, and takes their mix off each answer. The sum signs the other message.
Real: ring, rows, nonces, columns, digits, tests, masks, steering and the verifier's bounds. Cut: the set of challenges, at
party 1 and the verifier alike. For k = 1 SampleInBall reads b bits. For k = 3 a challenge has tau signs on the first n
places, at about the true density, and this lower weight needs fewer hints. Sums of seven run as a search alone. The last
part counts the same search on the true set. It takes the chance to pass the bounds from a model, which is checked on
signatures from sums of k cores and free parts under true challenges, for a stock verifier. The control is the same
play up to step 4, with no read."""
from multiprocessing import Pool

from _rime_sums import *

KEYS = {row: born(*row, "columns") for row in [(10, 2, 3), (13, 2, 3), (10, 3, 3), (10, 4, 5)]}
STAMP = bytes(66)


def width(P, k): return int(sqrt(k * (P.places[0].V + P.free[1] + CELL)))


def token(key, signer, name):
    """Commit, and Bind in the stamped form. The corrupt signers add nothing to the total."""
    g, P, S = key.g, key.P, tuple(range(1, key.P.T + 1))
    hd = signer.offer(fresh(f"{name}/offer", 48))
    reply = signer.commit(hd + fresh(f"{name}/salt") + core.set_code(S), fresh(f"{name}/next", 48))
    seeds = [fresh(f"{name}/seed/{l}", 48) for l in S[1:]]
    t = Record(hd=hd, S=S, total=reply[64:-64], cms=[reply[:64]] + [stamped.committed_seed(g, l, x)[0] for l, x in zip(S[1:], seeds)], state=signer.states[hd])
    t.image = (stamped.unpack_tops(P, t.total)[0][:P.n2] * 2**13 + 4095) % q
    if P.form == "stamped":
        t.seeds = [signer.bind(hd + b"".join(t.cms) + t.total)] + seeds
        t.digest = stamped.batch_digest(g, S, t.cms, t.total, [stamped.committed_seed(g, l, x)[1] for l, x in zip(S, t.seeds)])
    return t


def contents(g, t):
    """Contents that pass the test, each with the end of its Sign request, its message and the number of trials so far."""
    P, trials = g.P, 0
    head = core.suite_head(P.suite, b"content").ljust(64, b"\0") + le(64, 8)
    if P.form == "stamped":
        tr, name = shake(g.pk, 64) + bytes([0, 66]) + t.digest + le(0, 2), hashlib.shake_256(head + t.digest + le(67, 8))
        while True:
            message, h, trials = b"approved %d" % trials, name.copy(), trials + 1
            h.update(shake(tr + message, 64) + bytes(3))
            if h.digest(1) == b"\0" and (c := stamped.content(g, t.digest, 0, b"", message)).passes:
                yield c, b"".join(t.seeds) + le(0, 2) + b"\0" + message, trials
    first = plain.batch(g, t.S, t.cms, t.total, b"", b"approved")
    name = hashlib.shake_256(head + first.digest + le(35, 8))
    while True:
        salt, h, trials = trials.to_bytes(32, "little"), name.copy(), trials + 1
        h.update(salt + bytes(3))
        if int.from_bytes(h.digest(4), "little") % 2**17 == 0 and plain.passes(P, c := Record(**vars(first)), salt):
            yield c, b"".join(t.cms) + t.total + salt + b"\0approved", trials


def entries(g, t, count):
    """The first contents under which attempt 0 has a challenge."""
    out = []
    for c, request, trials in contents(g, t):
        pick = stamped.picks_of(g, t.total, Record(**vars(c) | dict(u=c.u[:1])))[0]
        out += [(c, request, pick.ctilde)] if pick else []
        if len(out) == count:
            return out, trials


def play(job):
    row, k, space, (count, targets, blocks), number = job
    key, name, approved = KEYS[row], f"{row}/{k}/{space.size}/{number}", set()
    g, P, signer = key.g, key.P, {"stamped": stamped.StampedSigner, "plain": plain.PlainSigner}[key.P.form](key.shares[1])
    ctx = STAMP if P.form == "stamped" else b""
    with cut(space):
        tokens = [token(key, signer, f"{name}/{i}") for i in range(k)]
        aim = target(g, sum(t.image for t in tokens) % q, width(P, k))
        lists, trials = zip(*(entries(g, t, count) for t in tokens))
        stream = aimed(g, [aim], targets, ctx)
        if k == 1:
            rows, made = np.stack(matches(*(np.fromiter(map(space.value, x), np.uint64) for x in ([x[2] for x in lists[0]], stream))), 1), 0
        else:
            rows, made = tree([space.many([x[2] for x in entries_]) for entries_ in lists], space.many(list(stream)), blocks)
        work, corrupt, mixed, bare = sum(trials) + targets + made, {l: key.shares[l] for l in tokens[0].S[1:]}, 0, 0
        if not len(rows):
            return work, 0, 0, 0, 0, 0
        for t, entries_, index in zip(tokens, lists, rows[0]):
            c, request, _ = entries_[index]
            z = responses(P, signer.sign(t.hd + request, lambda gid, S, ctx, message: approved.add(message) or True))
            if 0 not in z:
                return work, len(rows), 1, 0, 0, 0
            picks = stamped.picks_of(g, t.total, c)
            lb = core.H(P, b"challenges", [c.ssid, b"".join(p.ctilde if p else bytes(64) for p in picks)])
            answer = unmasked(corrupt, 1, t.S, lb, 0, z[0]) + core.times(picks[0].c, rest(key, corrupt, t.S))
            read = [x[:P.n1] for x in signer.draws(t.state)[2]]  # the read: first parts of the columns, after the session
            mixed, bare = mixed + answer, bare + answer - sum(map(core.times, c.u[0], read))
        message = never(rows[0][-1])
        return work, len(rows), 1, 1, finish(g, aim, message, bare, ctx) and message not in approved, finish(g, aim, message, mixed, ctx)


def sums_pass(job):
    row, k, number = job
    key = KEYS[row]
    g, P, signer, s = key.g, key.P, stamped.StampedSigner(key.shares[1]), Record(tk=fresh(f"norms/{row}/{k}/{number}", 64))
    nonces = [signer.nonce(s, j) + signer.nonce(s, stamped.FREE + j, P.free) for j in range(k)]
    aim = target(g, sum((core.image(P, g.rho, y) >> 13) * 2**13 + 4095 for y in nonces) % q, width(P, k))
    ctilde = shake(fips.message_hash(g.pk, STAMP, b"message") + aim.string, 64)
    c = fips.sample_in_ball(87, ctilde)
    sig = core.combine(g, Record(w1=aim.w1, ctilde=ctilde, c=c), (aim.offset + sum(nonces)[:P.n1] + core.times(c, secret(key)[:P.n1])) % q)
    return bool(sig) and verifies(g, b"message", sig, STAMP)


def norms(P, k, offsets):
    V = P.places[0].V
    return passes_bounds(87, k * (32 * V + P.free[0]), k * (V + P.free[1] + CELL) + 60 * CELL, offsets)


def seven(job):
    """The search alone, on seven lists of their own and a list of targets."""
    space, count, targets, blocks, number = job
    *lists, last = (space.many([fresh(f"seven/{number}/{l}/{e}", 64) for e in range(targets if l == 7 else count)]) for l in range(8))
    rows, made = tree(lists, last, blocks)
    assert all((sum(x[i] for x, i in zip(lists, row)) == last[row[-1]]).all() for row in rows)
    return 7 * count + targets + made, len(rows)


if __name__ == "__main__":
    rows = [(byte, T, N) for byte in (10, 13) for T in range(2, 5) for N in range(T, 9) if suites.params(suites.suite_of(byte), T, N)]
    with Pool(4) as pool:
        narrow = dict(zip(rows, pool.map(narrow_rate, rows, 1)))
        entry = {row: 2**(8 if row[0] == 10 else 17) / narrow[row] for row in rows}
        print("Work counts trials of contents, entries of the second list and entries that joins make. Steer, once for each listed content, is not counted.")
        print("form, T of N | k | challenges | plays | work a play, and predicted | solutions, and predicted | plays with a solution | all k answered, and predicted | forgeries | control: forgeries with no read")
        for row, k, space, want, plays in [((10, 2, 3), 1, Bits(16), 1.5, 24), ((10, 2, 3), 1, Bits(21), 1.5, 16), ((13, 2, 3), 1, Bits(20), 1.5, 16), ((13, 2, 3), 1, Bits(24), 1.5, 8),
                                           ((10, 3, 3), 3, Places(20, 4), 2, 24), ((10, 3, 3), 3, Places(24, 5), 2, 12)]:
            if k == 1:
                s = round(2**((space.size + log2(want / entry[row])) / 2))
                sizes = s, round(want * 2**space.size / s), None
                work = log2(s * entry[row] + sizes[1])
            else:
                work, s, t, blocks = tree_work(k, space.n, space.tau, want, entry[row], False)
                sizes = round(2**s), round(2**t * (2**s / round(2**s))**k), blocks
            done, solutions, some, whole, wins, blind = map(sum, zip(*pool.map(play, [(row, k, space, sizes, number) for number in range(plays)], 1)))
            words = f"{space.bits} bits" if k == 1 else f"{space.tau} signs on {space.n} places, 2^{space.size:.1f}"
            print(f"{KEYS[row].P.form}, {row[1]} of {row[2]} | {k} | {words} | {plays} | 2^{log2(done / plays):.1f}, 2^{work:.1f} | {solutions}, {want * plays:.0f} | {some} | {whole}, {some * rate(KEYS[row].P)**k:.0f} | {wins} | {blind}")
            assert wins and not blind and near(whole, some * rate(KEYS[row].P)**k, some) and abs(log2(done / plays) - work) < 0.4 and abs(log2(solutions / want / plays)) < 0.8
        space = Places(32, 6)
        work, s, t, blocks = tree_work(7, 32, 6, 4, 1.0, False)
        done, solutions = map(sum, zip(*pool.map(seven, [(space, round(2**s), round(2**t), blocks, number) for number in range(24)], 1)))
        print(f"the search alone | 7 | 6 signs on 32 places, 2^{space.size:.1f} | 24 | 2^{log2(done / 24):.1f}, 2^{work:.1f} | {solutions}, 96")
        assert abs(log2(done / 24) - work) < 0.3 and abs(log2(solutions / 96)) < 0.6
        print("\nThe verifier's bounds under true challenges, at the best of 4,096 offsets: form, T of N | k | sums | passed | the model")
        for row, k, count in [((10, 2, 3), 3, 100), ((13, 2, 3), 3, 100), ((10, 3, 3), 5, 100), ((10, 4, 5), 5, 100), ((10, 4, 5), 7, 240)]:
            good, model = sum(pool.map(sums_pass, [(row, k, number) for number in range(count)], 5)), count * norms(KEYS[row].P, k, 12)
            print(f"{KEYS[row].P.form}, {row[1]} of {row[2]} | {k} | {count} | {good} | {model:.0f}")
            assert near(good, model, count)
    print(f"\nThe true set, 2^{sessions.ball(256, 60):.1f} challenges. Each cell has log2 of the work for one expected solution; the same if an entry of the second list and a stamped")
    print("trial count as two calls, one of them for mu, with SampleInBall left out; and the bits that accept tests and the verifier's bounds add, at the best of 2^40 offsets.")
    print("form, T of N | log2 of the trials for a content | k = 1 | k = 3 | k = 7")
    for row in rows:
        P = suites.params(suites.suite_of(row[0]), *row[1:])
        calls = entry[row] * (2 if P.form == "stamped" else 1)
        cells = [f"{tree_work(k, 256, 60, 1.0, entry[row], False)[0]:.1f}; {tree_work(k, 256, 60, 1.0, calls, False, 2.0)[0]:.1f}; +{-log2(rate(P)**k * norms(P, k, 40)):.1f}" for k in (1, 3, 7)]
        print(f"{P.form}, {P.T} of {P.N} | {log2(entry[row]):.1f} | " + " | ".join(cells))
