"""One answer can be enough, on Nilas (security/randomness-local.md): nonces that are revealed, restored and answered once forge.

Run: python3 randomness-nilas-one-answer.py   (about seven minutes)

Party 1 is an honest host of _nilas_rules.py. In one row party 2 is too, on the same steps with no handles or tags, and both get the same requests and return together. The coordinator and the other signers are corrupt. The application approves one message as often as it is asked, and no target.
The memory of the host returns, and the adversary does not read it. The host erases a run at a Reveal after which ledger and open Reveals leave no room at some root, since no nonce can then pass. So many open Reveals end a pass, and each further pass takes one more return.
Part 1 runs the whole search for smaller sets of challenges, which hosts and verifier share, so its verifier is that of the reference.
Part 2 keeps 49 signs, grants the outcome of the search, and so tests the bounds on the sum of the responses, under OpenSSL's verifier.
"""
from _nilas_rules import *
from _one_answer import *

M = b"approved"
def per_pass(row): return row.B // R.WORST + 2


class Erases(Host):
    def reveal(h, by, run, name, request):
        op, r = super().reveal(by, run, name, request), h.mem.runs.get(run)
        if r and r.ledger.max() + (R.WORST * (r.revealed - r.answered - 1) << 32) > r.lst.row.B << 32: del h.mem.runs[run]
        return op
class Marks(Erases):
    """A host with a durable mark of use that it writes at Answer, in place of the count at Reveal."""
    def answer(h, by, run, name, ops):
        x = h.mem.runs[run].nonces.get((name, "bound"))
        if x and not vars(h).setdefault("marks", Store()).make(x.cm): return h.net.refused.append("mark at answer")
        return super().answer(by, run, name, ops)


class Move:
    def __init__(s, net, T, k, host=Erases, counts=False, source=False, honest=1, again=True):
        """The key, k commitments of each honest signer and their openings. With source, the source of seeds returns with the memory, so the commitments are drawn one by one."""
        s.net, s.k, s.source, s.hidden, s.returns = net, k, source, net.fresh(), 0
        s.g = g = Group(net, T, hosts={i: host(net, counts) for i in range(1, honest + 1)})
        s.key, s.row = g.key(), g.row
        s.mu, s.ops = R.mu_of(H(s.key.pk, 64), b"", M), [net.fresh(48) for _ in range(T - honest)]
        s.mine = [unpads(s.key.kid, i, op, g.row) for i, op in zip(s.key.S[honest:], s.ops)]
        s.rewind()
        s.made = [] if source else [s.ask("commit", i) for i in range(k)]
        s.image, s.open = {j: h.snapshot() for j, h in g.host.items()}, []
        for i in range(k):
            if again and i and i % per_pass(g.row) == 0:
                s.back()
                for old in range(i * source): s.ask("commit", old), s.ask("reveal", old, bytes(1))  # a malformed request takes the nonce and binds nothing
            if source: s.made.append(s.ask("commit", i))
            s.open.append(None not in s.made[i] and s.reveal(i, bytes(32), 0))
    def rewind(s):
        for j, h in s.g.host.items():
            if s.source: h.source = lambda state=random.Random(s.hidden + bytes([j])): state.randbytes(64)
    def back(s):
        for j, h in s.g.host.items(): h.restore(s.image[j])
        s.rewind()
        s.returns += 1
    def ask(s, what, i, *more): return [getattr(h, what)(s.key.by, s.key.run, "n%d" % i, *more) for h in s.g.host.values()]
    def digests(s, i): return [m[:64] for m in s.made[i]] + [cm for cm, _ in s.mine]
    def reveal(s, i, salt, total):
        for h in s.g.host.values(): h.approve(s.key.run, b"", M)
        return s.ask("reveal", i, reveal_request(s.row, salt, s.digests(i), total + np.zeros((K, 256), np.int64), b"", M))

    def aim(s, offsets, tau=49):
        """The salt of the last pass fixes the rotations, and so the sum of the images. An offset moves it away from the edges of the cells."""
        s.salt, s.A, bw = s.net.fresh(32), A_of(s.g.domain), s.row.bw
        s.turn = [spin(s.key.kid, s.mu, s.salt, s.digests(i)) for i in range(s.k)]
        s.pad = [[unpads(s.key.kid, j, op, s.row)[1] for j, op in zip(s.g.host, ops)] for ops in s.open]
        w = sum(X(e, Dec((unpack(m[64:], bw) - p) % (1 << bw), bw)) for g, made, pads in zip(s.turn, s.made, s.pad) for e, m, p in zip(g, made, pads)) % Q
        s.u = steer(s.A, w, gap_width(s.k * len(s.g.host), s.row.uy2, bw, s.row.us2, s.g.lst.T, tau), offsets)
        s.w1 = R.HighBits(w + matvec(s.A, s.u))
        return s.mu, H(s.key.pk, 64), s.w1

    def finish(s, m, index, verify, back=True):
        """The last return, and one Reveal and one Answer for each nonce. It gives the count of hints and the verdict."""
        if back: s.back()
        z = s.u + mul(R.SampleInBall(H(R.mu_of(H(s.key.pk, 64), b"", target(m)) + pack(s.w1, 4), 48)), sum(s.key.own.values()))
        for i, x in enumerate(index):
            if back and s.source and s.ask("commit", i) != s.made[i]: return None, False
            s.reveal(i, s.salt, false_sum(s.A, high_part(x), [X(e, p) for e, p in zip(s.turn[i], s.pad[i] + [p for _, p in s.mine])], s.row.bw))
            if None in (got := s.ask("answer", i, b"".join(s.open[i] + s.ops))): return None, False
            z = z + sum(response(v, s.row) for v in got)
        hints, sig = assemble(s.key.pk, m, s.w1, z)
        return hints, bool(sig) and bool(s.g.verifier.check(s.key.cert)) and verify(s.key.pk, target(m), sig, b"")


def whole(n, tau, blocks, seed):
    """One search serves four hosts, which start from the same seeds and so show the same values."""
    R.SampleInBall, k = TRUE_BALL, 2 ** len(blocks) - 1
    moves = [Move(Net(seed), 5, k, *how) for how in ((Erases,), (Marks,), (Erases, True), (Erases,))]
    R.SampleInBall = ball(n, tau)
    aims = [x.aim(1 << 13, tau) for x in moves]
    assert all(a[0] == aims[0][0] and (a[2] == aims[0][2]).all() for a in aims)
    _, s, t = work(blocks, n, tau, 4)
    found, points, seen = search(*aims[0], n, tau, blocks, s, t)
    own, aim = sizes(blocks, n, tau, s, t)
    off = max(abs(log2(max(x, 1)) - y) for (a, b), p, q in zip(seen, own, aim) for x, y in ((a, p), (b, q)))
    wins = [bool(found) and x.finish(*found[0], R.MLDSA_Verify, back)[1] for x, back in zip(moves, (True, True, True, False))]
    return wins, [x.net.refused[:1] for x in moves], log2(points), log2(sum(a + b for a, b in seen)), off, seen[-1][1]


def bounds(job):
    T, k, bits, source, honest, seed, *counts = job
    R.SampleInBall = TRUE_BALL
    x = Move(net := Net(seed), T, k, counts=bool(counts), source=source, honest=honest)
    return *x.finish(*granted(*x.aim(1 << bits), k, net), stock), x.returns, net.refused[:1]


def one_pass(job):
    x = Move(Net(0), job[0], 200, job[1], again=False)
    return sum(m != [None] for m in x.made), sum(bool(op) and op != [None] for op in x.open)
def mark_works():
    """A second Answer on one nonce after a return, which is what the mark stops."""
    x = Move(Net(0), 3, 1, Marks)
    first = x.ask("answer", 0, b"".join(x.open[0] + x.ops))
    x.back(), x.reveal(0, bytes([1] * 32), 0)
    return first != [None] and x.ask("answer", 0, b"".join(x.open[0] + x.ops)) == [None] and x.net.refused == ["mark at answer"]


if __name__ == "__main__":
    print("Part 1: the whole attack at T = 5 from one return, with smaller sets of challenges and lists for 16 expected solutions")
    check("the mark at Answer refuses a second answer on one nonce after a return", mark_works())
    for n, tau, blocks, seeds in ((64, 9, (38, 26), 3), (64, 11, (34, 12, 18), 3), (64, 11, (32, 11, 8, 13), 6), (128, 10, (74, 20, 12, 8, 14), 2)):
        got, k, bits = [whole(n, tau, blocks, s) for s in range(seeds)], 2 ** len(blocks) - 1, OPEN.ball(n, tau)
        wins, points = [sum(g[0][j] for g in got) for j in range(4)], got[0][2]
        check("k = %d, %d signs among %d places (2^%.1f challenges): forged %d of %d after a return, %d with a mark at Answer, %d with the count at Reveal (refused at %s), %d with no return (refused at %s)"
              % (k, tau, n, bits, wins[0], seeds, wins[1], wins[2], got[0][1][2][0], wins[3], got[0][1][3][0]), wins[0] == wins[1] > seeds / 2 and wins[2] == wins[3] == 0)
        check("  points hashed 2^%.1f, points and entries 2^%.1f against 2^%.1f in the model, each list within %.1f bits of the model, %.0f solutions; one session matches at these points with chance 2^%.1f"
              % (points, np.mean([g[3] for g in got]), work(blocks, n, tau, 4)[0], max(g[4] for g in got), np.mean([g[5] for g in got]), 2 * points - 2 - bits), max(g[4] for g in got) < 0.5)
    print("Part 2: 49 signs, the outcome of the search granted; forgeries that pass the bounds and mean hints, measured and in the model")
    rows = [(3, 15, 13, False, 1, 60), (3, 31, 0, False, 1, 30), (3, 31, 7, False, 1, 30), (3, 31, 13, False, 1, 30), (3, 31, 18, False, 1, 16), (5, 31, 13, False, 1, 30), (17, 31, 13, False, 1, 12),
            (17, 63, 13, False, 1, 30), (17, 127, 13, True, 1, 16), (33, 127, 13, True, 1, 16), (67, 255, 13, True, 1, 10), (3, 7, 13, False, 2, 30)]
    more = [(17, 31, 13, source, 1, s, True) for source in (False, True) for s in range(4)]
    with multiprocessing.get_context("fork").Pool(4) as pool:
        done = iter(pool.map(bounds, [(*r[:5], 100 * j + s) for j, r in enumerate(rows) for s in range(r[5])] + more, 1))
        one = iter(pool.map(one_pass, [(row.Tmax, host) for row in R.ROWS[:6] for host in (Erases, Host)], 1))
    for T, k, bits, source, honest, runs in rows:
        got, row = [next(done) for _ in range(runs)], next(r for r in R.ROWS if T <= r.Tmax)
        mean, chance = passes(honest * k, row.uy1, gap_width(honest * k, row.uy2, row.bw, row.us2, T), bits)
        hints, wins = np.mean([g[0] for g in got]), sum(g[1] for g in got)
        check("T = %d, k = %d, 2^%d offsets%s%s, returns %d: %d of %d, model %.2f; hints %.1f, model %.1f" % (T, k, bits, ", the source returns too" * source, ", two honest signers" * (honest - 1), got[0][2], wins, runs, chance, hints, mean),
              abs(hints - mean) < 3 * sqrt(mean / runs) and abs(wins - chance * runs) < 3 * sqrt(runs * chance * (1 - chance)) + 1.5 and {g[2] for g in got} == {-(-k // per_pass(row))})
    got = list(done)
    check("control, T = 17, k = 31, the count at Reveal, with a fresh source and with one that returns: %d of 8, refused at %s" % (sum(g[1] for g in got), got[0][3][0]), all(not g[1] and g[3] == ["count at reveal"] for g in got))
    print("Part 3: what one pass shows with a fresh source, and the largest k = 2^a - 1 within it, apart from the bounds")
    for row in R.ROWS[:6]:
        (made, shown), (_, late) = next(one), next(one)
        check("T = %d: %d unrevealed commitments; %d openings and k = %d if the run is erased at once, %d and k = %d if it is erased later" % (row.Tmax, made, shown, 2 ** int(log2(shown + 1)) - 1, late, 2 ** int(log2(late + 1)) - 1),
              made == late == 2 * at_once(row) and shown == per_pass(row))
    print("Part 4: the models at 49 signs among 256 places (scaled), with lists for one expected solution")
    print("  log2 of points and entries for k = " + ", ".join("%d: %.1f" % (k, work(b, 256, 49)[0]) for k, b in BLOCKS.items()))
    print("  the same with two calls of SHAKE256 for a point of a session and three for a target: " + ", ".join("%.1f" % work(b, 256, 49, 0, (2, 3))[0] for b in BLOCKS.values()))
    for row in R.ROWS:
        chance = lambda k, h=1: passes(h * k, row.uy1, gap_width(h * k, row.uy2, row.bw, row.us2, row.Tmax), 40)[1]
        print("  T up to %d, chance to pass the bounds after 2^40 offsets for k = " % row.Tmax + ", ".join("%d: %.2f" % (k, chance(k)) for k in (7, 15, 31, 63, 127, 255))
              + ("; two honest signers and k = 7, 15: %.2f, %.2f" % (chance(7, 2), chance(15, 2)) if row.Tmax == 3 else ""))
    spent = [sum(R.Charge(TRUE_BALL(H(b"%d %d" % (n, i), 48))) for i in range(255)).max() >> 32 for n in range(20)]
    print("  runs of 255 answers that a fresh ledger holds, of 20, for T up to " + ", ".join("%d: %d" % (row.Tmax, sum(x <= row.B for x in spent)) for row in R.ROWS[4:]))
    end()
