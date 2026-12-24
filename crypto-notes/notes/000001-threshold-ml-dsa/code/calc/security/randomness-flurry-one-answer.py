"""One answer can be enough, on Flurry (security/randomness-local.md): nonces that are revealed, restored and answered once forge.

Run: python3 randomness-flurry-one-answer.py   (about five minutes)

Party 1 is an honest host of _flurry_rules.py. The coordinator and the last T - 1 makers are corrupt, and the other makers only help to make the key. Pair keys are drawn in place of the pairing.
The application approves one message as often as it is asked, and no target. The memory of party 1 returns, once more for each pass that its ledger ends, and the adversary does not read it.
The host has no cap on open nonces. The specification asks for one and gives no number, so each k holds for a cap of k or more. Gifts are not played.
Part 1 runs the whole search for a smaller set of challenges, which hosts and verifier share, so its verifier is that of the reference.
Part 2 keeps 49 signs, grants the outcome of the search, and so tests the bounds on the sum of the responses, under OpenSSL's verifier. The count of work is in randomness-nilas-one-answer.py.
"""
from _flurry_rules import *
from _one_answer import *

M = b"approved"


class Marks(Host):
    """A host with a durable mark of use that it writes at Answer, in place of the count at Reveal."""
    def answer(h, by, state, name, ops):
        x = h.mem.states[state].nonces.get((name, "bound"))
        if x and not vars(h).setdefault("marks", Store()).make(x.cm): return h.net.refused.append("mark at answer")
        return super().answer(by, state, name, ops)


class Move:
    def __init__(s, net, T, N, k, gated=False, host=Host, counts=False, absent=0, again=True):
        """The key, k commitments and their openings. A plain nonce is first revealed to a set that names all makers, where the reserve is least. absent counts the honest places that make no key."""
        bad = range(N - T + 2, N + 1)
        s.g = g = Group(net, T, bad=bad, hosts={i: host(net, counts) if i == 1 else Host(net) for i in range(1, N + 1)})
        s.net, s.k, s.h, s.key, s.S = net, k, g.host[1], g.key(b(1) + g.lst.all[1 + absent:], GATED if gated else TERMS), b(1, *bad)
        s.row, s.K, s.mu = s.key.row, {j: g.host[j].mem.K[1] for j in bad}, R.mu_of(H(s.key.pk, 64), b"", M)
        ask = [gated and enc(s.S) + b"".join(s.key.life[j] for j in s.S) + u64(*[i] * T) or None for i in range(k)]
        s.lab, s.ops = [F_.label(s.key.kid, a) if a else b"" for a in ask], [net.fresh(48) for _ in bad]
        s.mine = [[unpads(s.key.kid, j, op, s.row, lab) for j, op in zip(bad, s.ops)] for lab in s.lab]
        s.made = [s.ask("commit", i, ask[i]) for i in range(k)]
        s.image, first, s.open, s.returns = s.h.snapshot(), s.S if gated else s.key.D, [], 0
        for i in range(k):
            request = enc(first) + s.made[i][:64] * len(first) + bytes(32 + 192 * s.row.bw)
            s.open.append(s.reveal(i, request))
            if again and not s.open[i]: s.back(); s.open[i] = s.reveal(i, request)
    def back(s): s.h.restore(s.image); s.returns += 1
    def ask(s, what, i, *more): return getattr(s.h, what)(s.key.by, s.key.at[1], "n%d" % i, *more)
    def digests(s, i): return s.made[i][:64] + b"".join(cm for cm, _ in s.mine[i])
    def reveal(s, i, request):
        """The opening of nonce i. Gates are keyed on pair keys that the corrupt signers hold."""
        s.h.approve(s.key.at[1], b"", M)
        got = s.ask("reveal", i, request, b"", M)
        if not (got and s.lab[i]): return got
        cd = G("content", s.key.kid + s.mu + s.lab[i] + request).read(64)
        return xor(got, *[G("gate", k + cd + both(1, j)).read(len(got)) for j, k in s.K.items()])[:48]

    def aim(s, offsets, tau=49):
        """The salts of the second pass fix the rotations, and so the sum of the images. An offset moves it away from the edges of the cells."""
        s.salt, s.A, bw = s.net.fresh(32), A_of(s.g.domain), s.row.bw
        s.turn = [spin(s.key.kid, s.mu, s.S, s.digests(i), s.salt, s.lab[i]) for i in range(s.k)]
        s.pad = [unpads(s.key.kid, 1, op, s.row, lab)[1] for op, lab in zip(s.open, s.lab)]
        cover = lambda lab: sum(polys(G("cover", k + lab + both(1, j)), K) for j, k in s.K.items()) if lab else 0
        w = sum(X(g[0], Dec((unpack(m[64:], bw) - p) % (1 << bw), bw) - cover(lab)) for g, m, p, lab in zip(s.turn, s.made, s.pad, s.lab)) % Q
        s.u = steer(s.A, w, gap_width(s.k, s.row.uy2, bw, F_.US2, len(s.key.D), tau), offsets)
        s.w1 = R.HighBits(w + matvec(s.A, s.u))
        return s.mu, H(s.key.pk, 64), s.w1

    def finish(s, m, index, verify, back=True):
        """The last return, and one Reveal and one Answer for each nonce. It gives the count of hints and the verdict."""
        if back: s.back()
        own = sum(w * s.g.host[j].secret(s.key.at[j]).share % Q for w, j in zip(weights(s.S)[1:], s.S[1:])) % Q
        z = s.u + mul(R.SampleInBall(H(R.mu_of(H(s.key.pk, 64), b"", target(m)) + pack(s.w1, 4), 48)), own)
        for i, x in enumerate(index):
            total = false_sum(s.A, high_part(x), [X(e, p) for e, p in zip(s.turn[i], [s.pad[i]] + [p for _, p in s.mine[i]])], s.row.bw)
            s.reveal(i, request := enc(s.S) + s.digests(i) + s.salt + pack(total, s.row.bw))
            if not (got := s.ask("answer", i, s.open[i] + b"".join(s.ops))): return None, False
            bd = bind(s.net, s.row.bw, s.key.kid + s.mu + s.lab[i] + request, H(s.mu + pack(high_part(x), 4), 48))
            z = z + unpack(got, 23) - sum(mask(s.net, k, s.key.kid, bd, 1, j) for j, k in s.K.items())
        hints, sig = assemble(s.key.pk, m, s.w1, centre(z % Q, Q))
        return hints, bool(sig) and bool(s.g.verifier.check(s.key.cert)) and verify(s.key.pk, target(m), sig, b"")


def whole(n, tau, blocks, gated, seed):
    """One search serves four hosts, which start from the same seeds and so show the same values."""
    R.SampleInBall, k = TRUE_BALL, 2 ** len(blocks) - 1
    moves = [Move(Net(seed), 3, 5, k, gated, *how) for how in ((Host,), (Marks,), (Host, True), (Host,))]
    R.SampleInBall = ball(n, tau)
    aims = [x.aim(1 << 13, tau) for x in moves]
    assert all(a[0] == aims[0][0] and (a[2] == aims[0][2]).all() for a in aims)
    found, calls, _ = search(*aims[0], n, tau, blocks, *work(blocks, n, tau, 4)[1:])
    return [bool(found) and x.finish(*found[0], R.MLDSA_Verify, back)[1] for x, back in zip(moves, (True, True, True, False))], [x.net.refused[:1] for x in moves], log2(calls)


def bounds(job):
    T, N, k, gated, absent, seed = job
    R.SampleInBall = TRUE_BALL
    x = Move(net := Net(seed), T, N, k, gated, absent=absent)
    return *x.finish(*granted(*x.aim(1 << 13), k, net), stock), x.returns


def paid(gated, absent):
    x = Move(Net(0), 17, 25, 40, gated, absent=absent, again=False)
    return sum(op is not None for op in x.open), x.net.refused[:1]
def mark_works(gated):
    """The last pass once more, which asks for a second answer on each nonce."""
    x = Move(net := Net(0), 3, 5, 3, gated, Marks)
    found = granted(*x.aim(1), 3, net)
    return x.finish(*found, stock)[0] is not None and x.finish(*found, stock)[0] is None and net.refused == ["mark at answer"]


if __name__ == "__main__":
    print("Part 1: the whole attack at 3 of 5, with 11 signs among 64 places (2^%.1f challenges)" % OPEN.ball(64, 11))
    check("the mark at Answer refuses a second answer on one nonce after a return, in both forms", mark_works(False) and mark_works(True))
    for blocks, gated in (((34, 12, 18), False), ((32, 11, 8, 13), False), ((32, 11, 8, 13), True)):
        got = [whole(64, 11, blocks, gated, s) for s in range(4)]
        wins = [sum(g[0][j] for g in got) for j in range(4)]
        check("%s form, k = %d, 2^%.1f points hashed: forged %d of 4 after a return, %d with a mark at Answer, %d with the count at Reveal (refused at %s), %d with no return (refused at %s)"
              % ("gated" if gated else "plain", 2 ** len(blocks) - 1, got[0][2], *wins[:3], got[0][1][2][0], wins[3], got[0][1][3][0]), wins[0] == wins[1] > 2 and wins[2] == wins[3] == 0)
    print("Part 2: 49 signs, the outcome of the search granted, 2^13 offsets; forgeries that pass the bounds and mean hints, measured and in the model")
    rows = [(2, 3, 15, False, 0, 30), (3, 5, 15, False, 0, 30), (3, 5, 31, False, 0, 30), (7, 10, 15, False, 0, 30), (17, 25, 31, False, 0, 30), (17, 25, 15, True, 0, 8), (17, 25, 31, True, 0, 8), (17, 25, 31, True, 5, 8)]
    with multiprocessing.get_context("fork").Pool(4) as pool: done = iter(pool.map(bounds, [(*r[:5], 100 * j + s) for j, r in enumerate(rows) for s in range(r[5])], 1))
    for T, N, k, gated, absent, runs in rows:
        got, row = [next(done) for _ in range(runs)], row_of(range(N - absent))
        mean, chance = passes(k, row.uy1, gap_width(k, row.uy2, row.bw, F_.US2, N - absent), 13)
        hints, wins = np.mean([g[0] for g in got]), sum(g[1] for g in got)
        check("%d of %d, %d makers, %s form, k = %d, returns %d: %d of %d, model %.2f; hints %.1f, model %.1f" % (T, N, N - absent, "gated" if gated else "plain", k, got[0][2], wins, runs, chance, hints, mean),
              abs(hints - mean) < 3 * sqrt(mean / runs) and abs(wins - chance * runs) < 3 * sqrt(runs * chance * (1 - chance)) + 1.5 and {g[2] for g in got} == {1 + (gated and k > 28 and not absent)})
    print("Part 3: open Reveals that a fresh ledger pays at 17 of 25, of 40 asked")
    for gated, absent, due in ((False, 0, 40), (True, 0, 28), (True, 5, 40)):
        got, why = paid(gated, absent)
        check("%d makers, %s form: %d%s" % (25 - absent, "gated" if gated else "plain", got, ", then refused at " + why[0] if why else ""), got == due)
    print("Part 4: the model at 2^40 offsets (scaled)")
    for row in F_.ROWS[:5]:
        print("  up to %d makers, chance to pass the bounds for k = " % row.Dmax + ", ".join("%d: %.2f" % (k, passes(k, row.uy1, gap_width(k, row.uy2, row.bw, F_.US2, row.Dmax), 40)[1]) for k in (7, 15, 31, 63)))
    end()
