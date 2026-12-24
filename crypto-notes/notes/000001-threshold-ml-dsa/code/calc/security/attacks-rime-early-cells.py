#!/usr/bin/env python3
"""Rime: the cells or the pad seed of an honest state are read before Reveal, and T - 1 corrupt parties forge by a search on challenges.
Run: python3 attacks-rime-early-cells.py      (about six minutes on four cores)

Party 1 is honest and runs the reference in suite 1, unchanged. The coordinator and T - 1 signers are corrupt. The dropped
rule is the duty that cells and pad seed stay secret until Reveal: the adversary reads one of them after Commit.
 1. It knows all pads now, so it can make each attempt open to any cells, and Steer pick any string w1.
 2. It parts the K attempts into groups of k, and fixes for each group the string w1* of the sum of its honest commitments.
 3. It hashes the approved message with many strings, and other messages with the strings w1*, and looks for c_1 + ... + c_k = c*.
 4. It sends Reveal and Sign once. If party 1 answers all k attempts of a group, the sum of the answers, with c* times the
    corrupt shares, signs the other message.
Real: ring, rows, nonces, accept test, masks, steering and the verifier's bounds. Cut: the set of challenges, at party 1
and the verifier alike. For k = 1 SampleInBall reads b bits. For k = 3 and 7 a challenge has tau signs on the first n
places, at about the true density. The lower weight shortens c t0, so these plays need fewer hints than true challenges
do. The last part counts the same search on the true set. It takes the chance to pass the bounds from a model, which is
checked on signatures from sums of k nonces under true challenges, for a stock verifier. The control reads nothing. It
makes the same move on a guessed pad, and then spends the same work again on single attempts, whose challenges are fixed."""
from math import expm1, log1p
from multiprocessing import Pool

from _rime_sums import *

KEYS = {(T, N): born(1, T, N, "early cells") for T, N in [(2, 3), (3, 3), (3, 5), (4, 4), (5, 5)]}


def summed(cells): return ((2 * sum(cells) % 2048 + len(cells)) * q >> 11) % q
def width(P, k): return int(sqrt(k * (P.places[0].V + CELL)))


def search(g, space, k, sizes, aims, mu):
    """Rows (i_1, ..., i_k, e), and the calls and entries that the search took."""
    count, targets, blocks = sizes
    if k == 1:
        rows = np.stack(matches(*(np.fromiter(map(space.value, x), np.uint64) for x in (listed(g.P, mu, count), aimed(g, aims, targets)))), 1)
        return rows, count + targets
    rows, made = tree([space.many(list(listed(g.P, mu, count)))], space.many(list(aimed(g, aims, targets))), blocks)
    return rows, count + targets + made


def play(job):
    row, read, k, space, sizes, number = job
    key, name = KEYS[row], f"{row}/{read}/{k}/{space.size}/{number}"
    g, P, S, approved, asked = key.g, key.P, tuple(range(1, row[0] + 1)), set(), b"approved %d" % number
    corrupt, signer = {l: key.shares[l] for l in S[1:]}, sign.Signer(key.shares[1])
    with cut(space), remembered():
        hd = signer.offer(fresh(f"{name}/offer", 48))
        reply = signer.commit(hd + fresh(f"{name}/salt"), fresh(f"{name}/next", 48))
        cm, sw = reply[:64], core.unpack(reply[64:-64], 10)
        seeds = {l: fresh(f"{name}/seed/{l}", 48) for l in corrupt}
        made = {l: sign.commitment(g, l, seeds[l]) for l in corrupt}
        cms, mu = [cm] + [digest for digest, _ in made.values()], fips.message_hash(g.pk, b"", asked)
        state = signer.states[hd]
        if read == "seed":
            pad = sign.commitment(g, 1, state.sd)[1]
        elif read == "cells":
            pad = sw - np.concatenate([core.top_bits(P, core.image(P, g.rho, signer.nonce(state, j))) for j in range(P.K)])
        else:
            pad = 0 * sw
        groups = [range(k * m, k * m + k) for m in range(P.K // k)]
        aims = [target(g, summed([np.split((sw - pad) % 1024, P.K)[j] for j in J]), width(P, k)) for J in groups]
        rows, work = search(g, space, k, sizes, aims, mu)
        found = {row[-1] % len(groups): row for row in rows}
        cells = [cells_for(g, 0)] * P.K
        for m, row in found.items():
            for j, index in zip(groups[m], row):
                cells[j] = cells_for(g, index)
        total = core.pack((np.concatenate(cells) + pad + sum(x for _, x in made.values())) % 1024, 10)
        seed = signer.reveal(hd + core.set_code(S) + b"".join(cms) + total + b"\0" + asked, lambda gid, S, ctx, message: approved.add(message) or True)
        pad = sign.commitment(g, 1, seed)[1]
        picks = [core.steer(g, mu, w) for w in core.opened(P, core.unpack(total, 10), [pad] + [x for _, x in made.values()])]
        lb = core.H(P, b"challenges", [sign.session_id(g, mu, S, cms, total), b"".join(p.ctilde if p else bytes(48) for p in picks)])
        z = responses(P, signer.sign(hd + seed + b"".join(seeds.values())))
        tries = [(groups[m], aims[m], never(row[-1] // len(groups))) for m, row in found.items()]
        if read == "nothing":
            aims = [target(g, summed([x])) for x in np.split((sw - pad) % 1024, P.K)]
            stream = list(aimed(g, aims, work))
            same = (lambda x: list(map(space.value, x))) if k == 1 else lambda x: [c.tobytes() for c in space.many(x)]
            fixed = same([p.ctilde for p in picks])
            tries += [([e % P.K], aims[e % P.K], never(e // P.K)) for e, x in enumerate(same(stream)) if x == fixed[e % P.K]]
        tries, wins = [x for x in tries if all(j in z for j in x[0])], 0
        for J, aim, message in tries:
            both = sum(unmasked(corrupt, 1, S, lb, j, z[j]) for j in J) + core.times(sum(picks[j].c for j in J), rest(key, corrupt, S))
            wins += finish(g, aim, message, both) and message not in approved
        return work, len(rows), len(found), len(tries), wins, wins > 0


def sums_pass(job):
    """Signatures from the sum of k nonces of a row and the whole key, under true challenges, at the best of 4,096 offsets."""
    row, k, number = job
    key = KEYS[row]
    g, P, signer = key.g, key.P, sign.Signer(key.shares[1])
    nonces = [signer.nonce(Record(tk=fresh(f"norms/{row}/{k}/{number}", 64)), j) for j in range(k)]
    aim = target(g, summed([core.top_bits(P, core.image(P, g.rho, y)) for y in nonces]), width(P, k))
    ctilde = shake(fips.message_hash(g.pk, b"", b"message") + aim.string, 48)
    c = fips.sample_in_ball(65, ctilde)
    sig = core.combine(g, Record(w1=aim.w1, ctilde=ctilde, c=c), (aim.offset + sum(nonces)[:P.n1] + core.times(c, secret(key)[:P.n1])) % q)
    return bool(sig) and verifies(g, b"message", sig)


def norms(P, k, offsets, tau=49): return passes_bounds(65, 32 * k * P.places[0].V, k * (P.places[0].V + CELL) + tau * CELL, offsets)


def true_work(job): return tree_work(job[0], 256, 49, 2**job[1])[0]


def served(groups, solutions): return -groups * expm1(-solutions / groups)  # A group serves once. Solutions fall at random, but for some clusters on the smallest set.


def options(P, states, works):
    """For each k and each number 2^x of solutions sought: log2 of the work, the chance of a forgery, and k."""
    p = {k: rate(P)**k * norms(P, k, 40) for k in (1, 3, 7)}
    return [(work, -expm1(groups * log1p(-p[k] * served(groups, 2**x) / groups)), k) for (k, x), work in works.items() if k in p for groups in [states * (P.K // k)]]


if __name__ == "__main__":
    with Pool(4) as pool:
        print("Each pair of figures is what the plays gave, and what the count predicts. From groups served on, it predicts from the column before, and none in a control.")
        print("T of N | read before Reveal | k | challenges | plays | work a play | solutions | groups served | all k answered | forgeries | plays that forge")
        sevens = 0
        for row, read, k, space, want, plays in [((2, 3), "seed", 1, Bits(24), 3, 24), ((2, 3), "cells", 1, Bits(32), 3, 24), ((2, 3), "nothing", 1, Bits(24), 3, 16),
                                                 ((3, 3), "seed", 3, Places(32, 6), 8, 24), ((3, 3), "cells", 3, Places(40, 8), 8, 24), ((3, 3), "seed", 3, Places(48, 9), 8, 12),
                                                 ((3, 5), "seed", 3, Places(32, 6), 20, 16), ((3, 3), "nothing", 3, Places(32, 6), 8, 16),
                                                 ((5, 5), "seed", 7, Places(32, 6), 60, 56), ((5, 5), "cells", 7, Places(40, 8), 60, 32), ((5, 5), "nothing", 7, Places(32, 6), 60, 12)]:
            if k == 1:
                work, s, t, blocks = 1 + (space.size + log2(want)) / 2, (space.size + log2(want)) / 2, (space.size + log2(want)) / 2, None
            else:
                work, s, t, blocks = tree_work(k, space.n, space.tau, want)
            out = pool.map(play, [(row, read, k, space, (round(2**s), round(2**t), blocks), number) for number in range(plays)], 1)
            done, solutions, groups, whole, wins, forged = map(sum, zip(*out))
            P, control = KEYS[row].P, read == "nothing"
            a = plays * served(P.K // k, solutions / plays)
            b = groups * rate(P)**k
            c = 0 if control else whole * norms(P, k, 12, 49 if k == 1 else space.tau)
            words = f"{space.bits} bits" if k == 1 else f"{space.tau} signs on {space.n} places, 2^{space.size:.1f}"
            print(f"{row[0]} of {row[1]} | {'control: nothing' if control else read} | {k} | {words} | {plays} | 2^{log2(done / plays):.1f}, 2^{work:.1f} |",
                  f"{solutions}, {want * plays} | {groups}, {a:.0f} | {whole}, {b:.1f} | {wins}, {c:.1f} | {forged}")
            assert abs(log2(done / plays) - work) < 0.3 and abs(log2(solutions / want / plays)) < 0.6 and near(whole, b, groups)
            assert wins == 0 if control else near(wins, c, whole + 1) and (wins or k == 7)
            sevens += wins * (k == 7)
        assert sevens
        print("\nThe verifier's bounds under true challenges, at the best of 4,096 offsets: T of N | k | sums | passed | the model")
        for row, k, count in [((2, 3), 1, 80), ((2, 3), 3, 160), ((3, 5), 3, 160), ((4, 4), 5, 160), ((5, 5), 5, 160), ((5, 5), 7, 400)]:
            good, model = sum(pool.map(sums_pass, [(row, k, number) for number in range(count)], 8)), count * norms(KEYS[row].P, k, 12)
            print(f"{row[0]} of {row[1]} | {k} | {count} | {good} | {model:.0f}")
            assert near(good, model, count)
        jobs = [(k, x / 2) for k in (1, 3, 7) for x in range(26)]
        works = dict(zip(jobs, pool.map(true_work, jobs, 1)))
    print(f"\nThe true set, 2^{sessions.ball(256, 49):.1f} challenges, of which the filter passes {filter_rate(KEYS[2, 3].P):.3f}. Offsets for w1* are the best of 2^40. Work counts hashes of mu and w1 and entries of joins, without the call inside SampleInBall.")
    print("one expected solution takes " + ", ".join(f"2^{works[k, 0]:.1f} at k = {k}" for k in (1, 3, 7)))
    print("Among k = 1, 3 and 7: T of N | states read | the least work over chance: k, log2 of the work, chance, log2 of work over chance | the least work with chance 1/2 or more: k, log2 of the work")
    for T, N, states in [(2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (3, 3, 1), (3, 4, 1), (3, 5, 1), (4, 4, 1), (4, 5, 1), (5, 5, 1), (5, 5, 11), (5, 5, 64)]:
        ways = options(suites.params(suites.suite_of(1), T, N), states, works)
        (work, chance, k), fair = min(ways, key=lambda x: x[0] - log2(x[1])), min(x for x in ways if x[1] >= 0.5)
        print(f"{T} of {N} | {states} | {k}, {work:.1f}, {chance:.3f}, {work - log2(chance):.1f} | {fair[2]}, {fair[0]:.1f}")
