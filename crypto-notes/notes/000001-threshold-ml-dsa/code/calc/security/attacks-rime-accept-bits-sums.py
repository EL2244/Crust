#!/usr/bin/env python3
"""Forgeries by a chosen sum in Rime with accept bits first (suite 2 of specs/rime.md), and what the cap of four responses changes.
Run: python3 attacks-rime-accept-bits-sums.py      (about six minutes on four cores)

The two moves are those of attacks-rime-early-cells.py and attacks-rime-late-sum.py, whose heads give the steps, what is
real and the cut of the set of challenges. Honest parties run the reference in suite 2, so the coordinator reads the accept
bits and then asks each state once for four responses at most.
Part 1 drops the duty that the pad seed stays secret until Reveal, beside T - 1 corrupt signers. A forgery from a sum of k
answers needs all k. For k = 7 one state refuses, and the play is run again with (V17) dropped from the same state on. With
two states read, in two approved sessions, a group takes four attempts of one state and three of the other.
The control reads nothing and makes the same move on a guessed pad.
Part 2 lets the sum come with Sign, with nobody corrupt. Part 3 counts the search of part 1 on the true set of challenges.
These have the odd weight 49, so no even number of them sums to one, and one state under the cap serves k = 1 or 3."""
import copy
from math import expm1, log1p
from multiprocessing import Pool

from _rime_sums import *

KEYS = {(T, N): born(2, T, N, "chosen sums") for T, N in [(2, 3), (3, 3), (3, 5), (5, 5)]}


def summed(cells): return ((2 * sum(cells) % 2048 + len(cells)) * q >> 11) % q
def width(P, k): return int(sqrt(k * (P.places[0].V + CELL)))
def no_cap(): return changed("require", lambda old, holds, why, party=0: old(holds or why == "too many responses wanted", why, party))


def respond(x, hd, ks):
    """The responses to one Respond request, by attempt, or None if it is refused."""
    try:
        return dict(zip(sorted(ks), (core.unpack(z, 23) for z in split(x.respond(hd + core.pack(np.isin(np.arange(x.P.K), ks), 1)), 3680))))
    except Abort:
        return None


def grouped(K, k, states):
    """Groups of k places (state, attempt)."""
    if states == 1:
        return [[(0, j) for j in range(k * m, k * m + k)] for m in range(K // k)]
    return [[(n, j) for j in range(7 * m, 7 * m + 4)] + [(1 - n, j) for j in range(7 * m + 4, 7 * m + 7)] for m in range(K // 7) for n in (0, 1)]


def early(job):
    row, read, k, states, space, (count, targets, blocks), number = job
    key, name = KEYS[row], f"{row}/{read}/{k}/{states}/{space.size}/{number}"
    g, P, S, approved, message = key.g, key.P, tuple(range(1, row[0] + 1)), set(), b"approved %d" % number
    corrupt, signer, mu = {l: key.shares[l] for l in S[1:]}, sign.Signer(key.shares[1]), fips.message_hash(g.pk, b"", message)
    with cut(space), remembered():
        open_ = []
        for n in range(states):
            hd = signer.offer(fresh(f"{name}/{n}/offer", 48))
            reply = signer.commit(hd + fresh(f"{name}/{n}/salt"), fresh(f"{name}/{n}/next", 48))
            seeds = {l: fresh(f"{name}/{n}/seed/{l}", 48) for l in corrupt}
            made, sw = [sign.commitment(g, l, seeds[l]) for l in corrupt], core.unpack(reply[64:-64], 10)
            pad = sign.commitment(g, 1, signer.states[hd].sd)[1] if read else 0 * sw      # the leak, or a guess
            open_.append(Record(hd=hd, seeds=b"".join(seeds.values()), cms=[reply[:64]] + [d for d, _ in made], pads=[x for _, x in made],
                                pad=pad, own=np.split((sw - pad) % 1024, P.K), cells=[cells_for(g, 0)] * P.K))
        groups = grouped(P.K, k, states)
        aims = [target(g, summed([open_[n].own[j] for n, j in J]), width(P, k)) for J in groups]
        if k == 1:
            rows, work = np.stack(matches(*(np.fromiter(map(space.value, x), np.uint64) for x in (listed(P, mu, count), aimed(g, aims, targets)))), 1), count + targets
        else:
            rows, made = tree([space.many(list(listed(P, mu, count)))], space.many(list(aimed(g, aims, targets))), blocks)
            work = count + targets + made
        found = {row[-1] % len(groups): row for row in rows}
        for m, row in found.items():
            for (n, j), index in zip(groups[m], row):
                open_[n].cells[j] = cells_for(g, index)
        for x in open_:
            total = core.pack((np.concatenate(x.cells) + x.pad + sum(x.pads)) % 1024, 10)
            seed = signer.reveal(x.hd + core.set_code(S) + b"".join(x.cms) + total + b"\0" + message, lambda gid, S, ctx, m: approved.add(m) or True)
            x.picks = [core.steer(g, mu, w) for w in core.opened(P, core.unpack(total, 10), [sign.commitment(g, 1, seed)[1]] + x.pads)]
            x.lb = core.H(P, b"challenges", [sign.session_id(g, mu, S, x.cms, total), b"".join(p.ctilde if p else bytes(48) for p in x.picks)])
            x.flags = core.unpack(signer.sign(x.hd + seed + x.seeds), 1)
        whole = [m for m in found if all(open_[n].flags[j] for n, j in groups[m])]
        tried = whole[:max(1, sign.MOST // k)]

        def forged(x):
            z = [respond(x, o.hd, [j for m in tried for s, j in groups[m] if s == n]) for n, o in enumerate(open_)]
            if None in z:
                return "refused"
            sums = {m: sum(unmasked(corrupt, 1, S, open_[n].lb, j, z[n][j]) for n, j in groups[m])
                    + core.times(sum(open_[n].picks[j].c for n, j in groups[m]), rest(key, corrupt, S)) for m in tried}
            return any(finish(g, aims[m], never(found[m][-1] // len(groups)), both) and never(found[m][-1] // len(groups)) not in approved for m, both in sums.items())
        again = sign.Signer(key.shares[1])
        again.states = copy.deepcopy(signer.states)
        under_rule = forged(signer)
        with no_cap():
            without_cap = forged(again)
        return work, len(found), bool(whole), under_rule == "refused", under_rule is True, without_cap is True


class LateSum(sign.Signer):
    """Reveal carries no sum, and Sign ends with it."""

    def reveal(self, request, approves):
        at = 66 + 64 * self.P.T
        return super().reveal(request[:at] + bytes(sign.padded_size(self.P, self.P.K)) + request[at:], approves)

    def sign(self, request):
        size, s = sign.padded_size(self.P, self.P.K), self.states[request[:64]]
        s.total = request[-size:]
        s.ssid = sign.session_id(self.g, s.mu, s.S, s.cms, s.total)
        return super().sign(request[:-size])


def late(job):
    dropped, bits, number = job
    key, S, space, name, count, approved = KEYS[2, 3], (1, 2), Bits(bits), f"late/{dropped}/{bits}/{number}", 2 * 2**(bits // 2), set()
    g, P = key.g, key.P
    values, size, at = lambda stream: np.fromiter(map(space.value, stream), np.uint64), sign.padded_size(P, P.K), 66 + 64 * P.T
    with cut(space), remembered():
        signers = {i: (LateSum if dropped else sign.Signer)(key.shares[i]) for i in S}
        co = sign.Session(g, {i: x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in signers.items()})
        co.take_commitments({i: signers[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"{name}/salt/{i}") for i in S}).items()})
        blind = b"" if dropped else core.pack(np.concatenate([cells_for(g, j) for j in range(P.K)]), 10)      # under the rule it names cells before the pads open
        asks = {i: b[:at] + blind + b[at + size:] for i, b in co.reveal_requests(b"", b"approved").items()}
        seeds = {i: signers[i].reveal(b, lambda gid, S, ctx, m: approved.add(m) or True) for i, b in asks.items()}
        pads = [sign.commitment(g, i, seeds[i])[1] for i in S]
        aims, tail = [target(g, w) for w in core.opened(P, co.total, pads)], b""
        if dropped:
            cells, found = np.split((co.total - sum(pads)) % 1024, P.K), {}
            for index, e in zip(*matches(values(listed(P, co.mu, count)), values(aimed(g, aims, count)))):
                cells[e % P.K], found[e % P.K] = cells_for(g, index), never(e // P.K)
            tail = core.pack((np.concatenate(cells) + sum(pads)) % 1024, 10)
        else:
            picks = [core.steer(g, co.mu, w) for w in core.opened(P, core.unpack(blind, 10), pads)]
            found = {e % P.K: never(e // P.K) for e, x in enumerate(values(aimed(g, aims, 2 * count))) if picks[e % P.K] and x == space.value(picks[e % P.K].ctilde)}
        flags = [core.unpack(x.sign(co.m[i].hd + b"".join(seeds.values()) + tail), 1) for i, x in signers.items()]
        ks = [j for j in sorted(found) if all(f[j] for f in flags)][:sign.MOST]
        z = [respond(x, co.m[i].hd, ks) for i, x in signers.items()]
        return len(found), len(ks), any(finish(g, aims[j], found[j], sum(x[j] for x in z)) and found[j] not in approved for j in ks)


def norms(P, k, offsets, tau=49): return passes_bounds(65, 32 * k * P.places[0].V, k * (P.places[0].V + CELL) + tau * CELL, offsets)
def true_work(job): return tree_work(job[0], 256, 49, 2**job[1])[0]


def options(P, states, works, cap):
    """For each k and each number 2^x of solutions sought: log2 of the work, the chance of a forgery, and k. Under the cap
    a state answers one group of 3 and a pair of states one group of 7. Single attempts pass the bounds nearly always."""
    out = []
    for (k, x), work in works.items():
        span = 2 if cap and k == 7 else 1
        units, groups = states // span, span * (P.K // k)
        if units * groups:
            hit, bounds = -expm1(-2**x / (units * groups)) * rate(P)**k, norms(P, k, 40)
            one = -expm1(groups * log1p(-hit)) * bounds if cap and k > 1 else -expm1(groups * log1p(-hit * bounds))
            out.append((work, 1 - (1 - one)**units, k))
    return out


if __name__ == "__main__":
    with Pool(4) as pool:
        print("1. The pad seed is read before Reveal")
        print("T of N | states read | k | challenges | plays | work a play | groups served | plays with all k bits set in a group | refused at Respond | forgeries | with (V17) dropped")
        for row, read, k, states, space, want, plays in [((2, 3), True, 1, 1, Bits(24), 3, 24), ((2, 3), False, 1, 1, Bits(24), 3, 16),
                                                         ((3, 3), True, 3, 1, Places(32, 6), 8, 24), ((3, 5), True, 3, 1, Places(40, 8), 16, 24), ((3, 3), False, 3, 1, Places(32, 6), 8, 16),
                                                         ((5, 5), True, 7, 1, Places(32, 6), 40, 200), ((5, 5), True, 7, 2, Places(32, 6), 60, 200), ((5, 5), False, 7, 2, Places(32, 6), 60, 24)]:
            work, s, t, blocks = (1 + (space.size + log2(want)) / 2, (space.size + log2(want)) / 2, (space.size + log2(want)) / 2, None) if k == 1 else tree_work(k, space.n, space.tau, want)
            done, groups, whole, refused, wins, uncapped = map(sum, zip(*pool.map(early, [(row, read, k, states, space, (round(2**s), round(2**t), blocks), n) for n in range(plays)], 1)))
            words = f"{space.bits} bits" if k == 1 else f"{space.tau} signs on {space.n} places"
            print(f"{row[0]} of {row[1]} | {states if read else f'control: none, {states} on a guessed pad'} | {k} | {words} | {plays} | 2^{log2(done / plays):.1f} | {groups} | {whole} | {refused} | {wins} | {uncapped}", flush=True)
            assert (wins, uncapped) == (0, 0) if not read else (refused, wins) == (whole, 0) and uncapped if (k, states) == (7, 1) else refused == 0 and wins == uncapped > 0
        print("\n2. The sum comes with Sign. 2 of 3, nobody corrupt")
        print("when the sum comes | bits of a challenge | plays | attempts with a matched challenge | of these asked for | forgeries")
        for dropped, bits, plays in ((True, 24, 32), (True, 32, 24), (False, 24, 24)):
            found, asked, wins = map(sum, zip(*pool.map(late, [(dropped, bits, n) for n in range(plays)], 1)))
            print("with Sign" if dropped else "control, all rules: with Reveal", f"| {bits} | {plays} | {found} | {asked} | {wins}", flush=True)
            assert wins >= plays / 3 if dropped else wins == 0
        jobs = [(k, x / 2) for k in (1, 3, 7) for x in range(22)]
        works = dict(zip(jobs, pool.map(true_work, jobs, 1)))
    print(f"\n3. The true set of 2^{sessions.ball(256, 49):.1f} challenges, among k = 1, 3 and 7, counted as in attacks-rime-early-cells.py")
    print("T of N | states read | the least work over chance: k, log2 of the work, chance, log2 of work over chance | the same with no cap | the least work with chance 1/2 or more: k, log2 of the work")
    for T, N, states in [(T, N, 1) for T, N in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5))] + [(4, 4, 2), (4, 5, 2), (5, 5, 2), (5, 5, 12), (5, 5, 64)]:
        P = suites.params(suites.suite_of(2), T, N)
        best = [min(options(P, states, works, cap), key=lambda x: x[0] - log2(x[1])) for cap in (True, False)]
        fair = min(x for x in options(P, states, works, True) if x[1] >= 0.5)
        print(f"{T} of {N} | {states} |", " | ".join(f"{k}, {work:.1f}, {chance:.3f}, {work - log2(chance):.1f}" for work, chance, k in best), f"| {fair[2]}, {fair[0]:.1f}")
