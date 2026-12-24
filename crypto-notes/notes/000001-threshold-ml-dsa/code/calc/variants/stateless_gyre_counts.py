"""Values sent and drawn in one attempt of the stateless signer on the Gyre circuit, counted on a run at full size, and its pass rate (proofs/stateless.md, section 6).

Run:  python3 stateless_gyre_counts.py   (about four minutes on four cores)

Part 1 runs the parties and the coordinator of stateless_gyre_full.py, with checks in a field of degree 16, in calm and beside f silent parties. It counts the values of F_q
in each answer, and the values that each party draws from its seeds, up to the public test. Part 2 draws 60,000 attempts in the clear for each N, applies the test of those
parties and hands each pass to a stock verifier. Part 3 computes the share of passes that the test of hints takes, on uniform t, c and low parts.
stateless_costs.py tests its formulas on this output. Ideal: dealt keys, identity signatures and, in part 2, the streams.
"""
import sys
from collections import Counter
from math import comb
from multiprocessing import Pool

import _stateless_gyre_party as party
from _hint_share import share
from _stateless_gyre_ends import *

KINDS, bad = ("points", "proof", "ends", "vec"), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def counted(job):
    """Values sent by kind, and values drawn, for each party in attempts 0 and 1, and the number of steps of each attempt. The corrupt parties fall silent at the given
    step of attempt 0, or never. The two attempts run in turn or side by side."""
    N, f, step, both = job
    n = World(5, full=True).born(N, f)
    n.evil = None if step is None else lambda s, j, req, ask: False if req["a"] or step_of(req) >= step else ask()
    sent, drawn, now, ask, draw = Counter(), {}, [], Holder.ask, party.vals

    def asked(s, **req):
        now[:] = [s.j, req["a"]]
        o = ask(s, **req)
        now.clear()
        for kind in set(KINDS) & set(o or ()):
            sent[s.j, req["a"], kind] += sum(x.size for x in o[kind]) if kind == "proof" else o[kind].size
        return o

    def noted(key, size, *label):
        if now and key in n.key["seeds"].values():
            drawn[(*now, key, repr(label))] = size      # a stream that a party expands again counts once
        return draw(key, size, *label)
    Holder.ask, party.vals = asked, noted
    lead, below = Lead(n, me=1), []
    lead.out = {}
    for group in ([0, 1],) if both else ([0], [1]):
        runs = [lead.attempt(b"", M, a, list(below)) for a in group]
        while runs:
            for run in list(runs):
                try:
                    next(run)
                except StopIteration as end:
                    below.append(end.value[0])
                    runs.remove(run)
            lead.tick()
    Holder.ask, party.vals = ask, draw
    total = Counter()
    for (j, a, *_), size in drawn.items():
        total[j, a] += size
    return sent, total, [len(A["T"]) for A in below]


def clear(job):
    """On one key: attempts that pass, passes that the stock verifier accepts, and those that it accepts on another message."""
    N, f, seed, tries = job
    p, rng = Size(True, comb(N, f)), np.random.default_rng([N, seed])
    rho, s1, s2 = rng.bytes(32), rng.integers(-4, 5, p.nl), rng.integers(-4, 5, p.nk)
    A = matrix(rho)
    t = (times(A, s1) + s2) % Q
    mu, out = p.mu(p.pk(rho, t), b"", M), np.zeros(3, int)
    i, j = np.arange(256)[:, None], np.arange(256)[None, :]
    turns = np.concatenate([np.where(j >= i, 1.0, -1.0) * s[(j - i) % 256] for s in np.append(s1, s2).reshape(-1, 256)], 1)
    for _ in range(tries // 100):
        xi, u = rng.integers(0, Q, (100, p.nl)), rng.integers(0, 16, (100, p.nk))
        m = sum(rng.integers(0, p.width, xi.shape) - p.width // 2 for _ in range(p.seeds))
        mv = sum(rng.integers(-4, 5, u.shape) for _ in range(p.seeds)) if p.short_v else rng.integers(-9, 9, u.shape)
        x = (16 * (intt(mat(A, ntt((xi // 8 - Y0 - m).reshape(-1, 5, 256)))).reshape(u.shape) + mv + V0) + u) % Q
        for xi, m, x, w1 in zip(xi, m, x, (u - x) % 16):
            ct = challenge(mu, w1)
            c = p.ball(ct)
            cs = (c @ turns).astype(np.int64)
            psi = (xi + 8 * cs[:p.nl]) % Q
            if p.test(w1, psi, (x - 16 * cs[p.nl:]) % Q, c, t):
                sig = p.sign(rho, t, ct, w1, psi, packed(m + p.off, 1024, 2), p.off)
                out += [1, p.valid(rho, t, b"", M, sig), p.valid(rho, t, b"", M2, sig)]
    return out


if __name__ == "__main__":
    steps, keys, tries = len(PLAN) - 1, 60, 1000
    jobs = [(7, 2, k, False) for k in (None, 0, 1, 2)] + [(4, 1, k, False) for k in (None, *range(steps - 2))] + [(4, 1, 0, True)]      # up to the last check
    with Pool(4) as pool:
        runs = dict(zip(jobs, pool.map(counted, jobs, 1)))
        rates = {N: sum(pool.map(clear, [(N, f, k, tries) for k in range(keys)], 1)) for N, f in ((4, 1), (7, 2))}
    total = lambda job, j, a: sum(runs[job][0][j, a, k] for k in KINDS)
    busiest = lambda job, a: max(total(job, j, a) for j in range(1, job[0] + 1))
    print("1. Values in one attempt up to the public test: points, proofs, ends, openings")
    for N, f in ((4, 1), (7, 2)):
        for job in ((N, f, None, False), (N, f, 0, False)):
            (sent, drawn, _), live = runs[job], range(1, N + 1 - f * (job[2] == 0))
            top = max(live, key=lambda j: total(job, j, 1))
            print("N = %d, %d silent: the busiest party sends %d values (%s), the mean %.1f; each party draws %s" % (N, N - len(live), total(job, top, 1),
                  ", ".join(str(sent[top, 1, k]) for k in KINDS), sum(total(job, j, 1) for j in live) / len(live), " or ".join(str(x) for x in sorted({drawn[j, 1] for j in live}))))
        more = [busiest(job, 0) - busiest(job, 1) for job in jobs if job[0] == N and job[2] is not None and not job[3]]
        print("  the attempt in which calm ends takes these values more than a later one, by the step at which silence starts: %s; at most %.2f MB" % (", ".join(map(str, more)), max(more) * 23 / 8e6))
    side = [busiest(jobs[-1], a) for a in (0, 1)]
    print("  with two attempts side by side at N = 4, and silence from the start, they take %d and %d values" % tuple(side))
    check("each attempt ran all %d steps, and both attempts in calm took the same values; control: beside a silent party" % steps,
          all(x[2] == [steps] * 2 for x in runs.values()) and all((busiest(job, 0) == busiest(job, 1)) == (job[2] is None or job[3]) for job in jobs if job[2] in (None, 0)))
    print("When calm ends, the coordinator asks for all points of the round, or of each round that the check covers, also for those that it holds.")
    print("2. Attempts in the clear")
    for N, (passed, valid, other) in rates.items():
        r = passed / (keys * tries)
        print("N = %d: %.4f +- %.4f pass (%d of %d)" % (N, r, (r * (1 - r) / (keys * tries)) ** .5, passed, keys * tries))
        check("  the stock verifier accepts %d of them; control: %d on another message" % (valid, other), valid == passed and other == 0)
    print("3. The test of hints")
    for N, f in ((4, 1), (7, 2)):
        p = Size(True, comb(N, f))
        some = lambda e, up=p.up, dn=p.dn: (np.clip(p.hi + up + e - G2, 0, None) + np.clip(1 - G2 + dn - e - p.lo, 0, None)) / (p.hi - p.lo + 1)
        v = np.arange(p.lo, p.hi + 1)
        direct = lambda e: ((v + p.up + e > G2) | (v - p.dn + e <= -G2)).mean()
        agree = lambda **kw: all(abs(some(e, **kw) - direct(e)) < 1e-12 for e in (-200704, -5000, -198, -197, 0, 197, 198, 5000, 200704))
        check("N = %d: %.4f +- %.5f of the attempts inside both windows pass it; the formula meets a direct count, and misses it with other margins (control)" % (N, *share(some)), agree() and not agree(up=0, dn=0))
    sys.exit(bool(bad))
