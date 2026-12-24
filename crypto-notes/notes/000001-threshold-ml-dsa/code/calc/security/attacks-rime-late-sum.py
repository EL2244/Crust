#!/usr/bin/env python3
"""Rime: the summed commitment comes after the pads have opened, and a birthday search forges with no corrupt party.
Run: python3 attacks-rime-late-sum.py      (about two minutes on four cores)

Two honest signers of a key at 2 of 3 run the reference in suite 1. The dropped rule is that the sum comes with Reveal.
Here it comes with Sign, and the session's name hashes it there. One line of plays also leaves it out of the name, which
changes nothing for this move. The coordinator is the only adversary, and it reads messages alone.
 1. It runs Commit, and Reveal on the approved message. The pads open and show the true commitment of each attempt.
 2. It hashes the approved message with many strings w1, and other messages with the true strings w1, until challenges match.
 3. It sends the sum under which Steer picks the matched string. The masks cancel in the sum of the responses.
 4. This sum of responses signs the other message.
Real: all sizes, steps, tests and norms. Cut: SampleInBall reads b bits of its input, at signers and verifier alike, so
the verifier is that of the reference with this one change. Each list takes 2 * 2^(b/2) entries. The true set has 2^225.3
challenges, and the last lines scale the measured cost to it. Calls count mu and the hash of mu and w1, and leave out the
call inside SampleInBall."""
from multiprocessing import Pool

from _rime_sums import *

KEY, S, MESSAGE = born(1, 2, 3, "late sum"), (1, 2), b"approved"
g, P = KEY.g, KEY.P
SIZE = sign.padded_size(P, P.K)


class LateSum(sign.Signer):
    """Reveal carries no sum. Sign ends with it. named says whether the session's name hashes it then."""

    def __init__(self, a, named): super().__init__(a); self.named = named

    def reveal(self, request, approves):
        at = 66 + 64 * P.T
        return super().reveal(request[:at] + bytes(SIZE) + request[at:], approves)

    def sign(self, request):
        s = self.states[request[:64]]
        s.total = request[-SIZE:]
        s.ssid = sign.session_id(g, s.mu, s.S, s.cms, s.total * self.named)
        return super().sign(request[:-SIZE])


def opening(signers, name, late, total=None):
    """Offer, Commit and Reveal. Gives the coordinator, the seeds of the pads, the pads and the approved messages."""
    approved = set()
    co = sign.Session(g, {i: x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in signers.items()})
    co.take_commitments({i: signers[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"{name}/salt/{i}") for i in S}).items()})
    at = 66 + 64 * P.T
    asks = {i: b[:at] + (b"" if late else total or b[at:at + SIZE]) + b[at + SIZE:] for i, b in co.reveal_requests(b"", MESSAGE).items()}
    seeds = {i: signers[i].reveal(b, lambda gid, S, ctx, message: approved.add(message) or True) for i, b in asks.items()}
    return co, seeds, [sign.commitment(g, i, seeds[i])[1] for i in S], approved


def forged(signers, co, seeds, tail, aims, found, approved):
    """Sign, and a try on each matched attempt that both signers flagged."""
    z = {i: responses(P, x.sign(co.m[i].hd + b"".join(seeds.values()) + tail)) for i, x in signers.items()}
    return any(finish(g, aims[j], message, sum(z[i][j] for i in S)) and message not in approved for j, message in found.items() if all(j in z[i] for i in S))


def play(job):
    how, bits, number = job
    space, name, count = Bits(bits), f"{how}/{bits}/{number}", 2 * 2**(bits // 2)
    values = lambda stream: np.fromiter(map(space.value, stream), np.uint64)
    with cut(space), remembered():
        if how != "early":
            signers = {i: LateSum(KEY.shares[i], how == "late") for i in S}
            co, seeds, pads, approved = opening(signers, name, True)
            aims = [target(g, w) for w in core.opened(P, co.total, pads)]
            pairs = matches(values(listed(P, co.mu, count)), values(aimed(g, aims, count)))
            cells, found = np.split((co.total - sum(pads)) % 1024, P.K), {}
            for index, e in zip(*pairs):
                cells[e % P.K], found[e % P.K] = cells_for(g, index), never(e // P.K)
            tail = core.pack((np.concatenate(cells) + sum(pads)) % 1024, 10)
            return 2 * count + count // P.K, len(pairs[0]), forged(signers, co, seeds, tail, aims, found, approved)
        # The sum is fixed at Reveal. The coordinator names cells of its choice blindly, and then spends all calls on other messages.
        signers = {i: sign.Signer(KEY.shares[i]) for i in S}
        total = core.pack(np.concatenate([cells_for(g, j) for j in range(P.K)]), 10)
        co, seeds, pads, approved = opening(signers, name, False, total)
        aims = [target(g, w) for w in core.opened(P, co.total, pads)]
        picks = [core.steer(g, co.mu, w) for w in core.opened(P, core.unpack(total, 10), pads)]
        hits = [e for e, x in enumerate(values(aimed(g, aims, 2 * count))) if picks[e % P.K] and x == space.value(picks[e % P.K].ctilde)]
        return 2 * count + 2 * count // P.K, len(hits), forged(signers, co, seeds, b"", aims, {e % P.K: never(e // P.K) for e in hits}, approved)


def honest_late():
    """With the true sum and the true challenges, the changed signers still sign."""
    for number in range(8):
        signers = {i: LateSum(KEY.shares[i], True) for i in S}
        co, seeds, pads, _ = opening(signers, f"honest/{number}", True)
        co.picks = [core.steer(g, co.mu, w) for w in core.opened(P, co.total, pads)]
        sig = co.finish({i: x.sign(co.m[i].hd + b"".join(seeds.values()) + core.pack(co.total, 10)) for i, x in signers.items()})
        if sig:
            return verifies(g, MESSAGE, sig), accepted(g, b"", MESSAGE, sig), accepted(g, b"", never(0), sig)


def refused():
    """Under all rules the request of Sign has no place for a sum."""
    signers = {i: sign.Signer(KEY.shares[i]) for i in S}
    co, seeds, pads, _ = opening(signers, "refused", False)
    try:
        signers[1].sign(co.m[1].hd + b"".join(seeds.values()) + core.pack(co.total, 10))
    except Abort as e:
        return f"refused ({e})"


if __name__ == "__main__":
    print("an honest run with the late sum: stock verifier, verifier of the reference, the same on another message:", *honest_late())
    w = core.opened(P, np.tile(cells_for(g, 5) + 3, P.K), [np.zeros(P.K * P.n2, np.int64)])[0]
    plain_offset = core.best_offset(g, w)
    with remembered():
        assert all(np.array_equal(a, b) for _ in range(2) for a, b in zip(plain_offset, core.best_offset(g, w)))
    print("control, all rules, a sum at the end of Sign:", refused())
    print("when the sum comes | b | plays | hash calls a play | matched challenges, and expected | forgeries | calls a forgery, over 2^(b/2)")
    cost = []
    with Pool(4) as pool:
        for how, bits, plays in [("late", 24, 48), ("late", 32, 48), ("late", 40, 16), ("late, not named", 24, 24), ("early", 24, 24), ("early", 32, 16)]:
            calls, pairs, wins = map(sum, zip(*pool.map(play, [(how, bits, number) for number in range(plays)], 1)))
            late = how.startswith("late")
            words = {"late": "with Sign", "late, not named": "with Sign, and the session's name leaves it out", "early": "control, all rules: with Reveal"}[how]
            print(f"{words} | {bits} | {plays} | 2^{log2(calls / plays):.1f} | {pairs}, {plays * (4 if late else 4 / 2**(bits / 2)):.2f} | {wins} |",
                  f"{calls / wins / 2**(bits / 2):.1f}" if wins else "none")
            assert wins >= plays / 3 if late else wins == 0
            cost += [(calls / 2**(bits / 2), wins)] * (how == "late")
    ratio, ball = sum(x for x, _ in cost) / sum(y for _, y in cost), sessions.ball(256, 49)
    print(f"the rule: a forgery takes {ratio:.1f} * 2^(b/2) calls with these lists; at b = {ball:.1f} this is 2^{log2(ratio) + ball / 2:.1f}")
    print(f"two lists of 2^{ball / 2:.1f} entries, 2^{1 + ball / 2:.1f} calls in all, hold one matched pair in the mean, and at least one with chance 0.63")
