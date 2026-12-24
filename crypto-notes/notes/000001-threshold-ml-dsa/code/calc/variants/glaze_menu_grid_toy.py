"""The nonce on a grid beside key generation and a menu of sizes (proofs/glaze-menu.md, section 7 and Table D1).

Run: python3 glaze_menu_grid_toy.py   (from code/calc/variants; needs numpy, scipy, numba and cryptography; about eight minutes)
Part 1 signs for a stock ML-DSA-65 verifier with 17, 18 and 25 signers on rows 1, 3 and 6 of glaze_menu_grid.out, which no menu lists. Trees, tries, scores and the steering of the joined form are real,
in floating point and with no messages. Rests are drawn at the variance of the row, apart from the key, and the exponential is exact.
Part 2 adds key generation and Keys to the parties of glaze_grid_inputs.py, at 3 of 4 on pair seeds, at degree 8 and on divisors of q - 1. Commitments, images and the certificate of key generation are ideal,
and so are the coins and the proofs of scores of a pool. The widths are set so that nearly half of the rests for three signers miss the leaf condition. Each play runs on one key, and no play picks its key. The faulty builds differ in their counts only.
A row counts the keys on which its failure comes with the rules of the row dropped, and it must come on none under all rules.
"""
from _grid_lead import *
from _sized_steer import RHO, Rule
from _counted_world import ST as STOCK

bad, OTHER, COARSE = [], {**ROWS, 1: ROWS[1] | dict(counts=(176, 96))}, {**ROWS, 1: ROWS[1] | dict(counts=(124, 96))}  # two faulty builds
STEP = 2**21 * LN2 / (3 * 2**37)
# signers, variance of a rest, deviations, B, m_1, level, counts
PRINTED = ((17, 2.400, (127500, 30500, 55000), 0.14470, 221, 4.379, (829, 859, 912, 1001, 1227, 554)), (18, 1.500, (127500, 30500, 60000), 0.11798, 171, 3.641, (829, 879, 935, 1054, 1274, 512)),
           (25, 0.373, (120000, 28000, 55000), 0.07303, 73, 2.590, (1084, 1127, 1168, 1227, 1408, 591)))


def say(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Sum:
    """The opened sum on a grid, in the place of the cells that the rule reads."""
    def __init__(a, w, first): a.w, a.first = w, first
    def __rmul__(a, _): return a
    def __add__(a, _): return a.w
    def __getitem__(a, _): return a.first


def stock(size, rest, dev, B, m1, level, counts, wanted, seed=1):
    ps, g, K = ML.SETS[65], np.random.default_rng(seed), 24
    r = dict(n=256, l=5, k=6, tau=49, t=STEP * m1, B=B, dev=dev, signers=size, counts=counts, word=16)
    var, rho = deviations(r)**2 - 256, np.repeat([5.141, 1.702], [5, 6])[:, None]
    omega = max(1200**2 / var[5], 32 * 1183**2 / var[0])
    key, w, sums = np.rint(10 * rho * g.standard_normal((11, 256))).astype(np.int64), [], []
    while len(w) < size:
        x = np.rint(2520 * rest**.5 * rho * g.standard_normal((11, 256))) / 2520
        k = np.sqrt((1 + r["t"]) * (abs(roots(x))**2 / var[:, None]).sum(0) / (1 - omega))
        kappa = np.rint(coef(k) * 2**44).astype(np.int64)
        sums.append(leaf_sum(x, kappa, r))
        w += [words(x, kappa, r)] if 49 * (k**2).mean() + 44.76 * (k**2).std() <= B * B and sums[-1] <= LN2 else []
    ahat = ML.expand_a(ps, RHO)
    A = np.array([np.hstack([matrix(ML.intt(ahat[i, j], ML.ZETAS)) for j in range(5)]) % Q for i in range(6)])
    t1, t0 = ML.power2round((ML.mat_vec(ahat, key[:5].ravel() % Q, ML.ZETAS) + key[5:].ravel()) % Q)
    pk, rule, walked, mod = ML.pk_encode(RHO, t1), Rule(ps, t0, dev[1], size), np.ascontiguousarray(np.roll(A, -1, 0)), np.array(counts)[:, None]
    signed, calls, attempts, passes, count, far = [], 0, 0, 0, [], 0
    while len(signed) < wanted:
        msg, lat = b"m%d" % len(signed), g.standard_normal((size, K, 257))
        out = [tries(np.ascontiguousarray(lat[i, :, :-1]), walked, u["sig"], u["U"], u["pull"], u["phi"], u["walk"], u["order"], u["v"], u["m"], np.array(counts), u["lift"],
                     g.standard_normal((6 * K + 40, 5, 256)), g.random((6 * K + 40, 6, 256)), CAP, True, True, True, True, True, False) for i, u in enumerate(w)]
        count += [o[4] for o in out]
        found = []
        for a in range(K):
            s, y = sum(o[2][a] for o in out) % mod, sum(o[1][a] for o in out)
            W = np.roll((s * (Q // mod) - Q % mod * (size - 1) // 2) % Q, 1, 0)
            far = max(far, abs(ML.centred(W - A @ y[:5].ravel() - np.roll(y[5:], 1, 0))).max())
            pick = rule.steer(ML.message_hash(pk, b"", msg), Sum(W.ravel(), s[-1, 0]))
            c = pick and ML.sample_in_ball(ps, pick[1])
            v = pick and sum(score(r, u["kappa"], lat[i, a], c) for i, u in enumerate(w)) / UNIT + g.exponential()
            found += [(pick, c, y)] if pick and level <= v < level + 3.5 else []
        attempts, passes = attempts + K, passes + len(found)
        if found:
            (_, ct, shift, w1), c, y = min(found, key=lambda f: f[0][0])
            sig, calls = STOCK.combine(ps, ahat, t1, w1, ct, c, (y[:5].ravel() + ML.times(c, key[:5].ravel()) + shift) % Q), calls + 1
            signed += [ML.stock_verify(ps, pk, b"", msg, sig) and not ML.stock_verify(ps, pk, b"", msg + b"x", sig)] if sig else []
    count = np.concatenate(count)
    due, rate_, kept = attempts * np.exp(-level) * (1 - np.exp(-3.5)), len(count) / count.sum(), 4 / 9 * np.prod((1 - Q % mod / Q)**256)  # Lemma D1
    say("%d signers: %d signatures from %d calls, all accepted; %d of %d attempts in the window, for %.1f; %.3f of the tries kept, for %.3f; leaf sums %.2f to %.2f; W misses the sum by %d at most"
        % (size, len(signed), calls, passes, attempts, due, rate_, kept, min(sums), max(sums), far),
        all(signed) and abs(passes - due) < 3 * due**.5 and abs(rate_ - kept) < 4 * kept * ((1 - kept) / len(count))**.5 and far <= 32 * size)


class Member(Signer):
    """A party of key generation. A piece hashes the seed of the pair that holds it, and a rest is the share. A box stands for commitments, images and the certificate."""

    def piece(s, seeds, U): return np.rint(rng("piece", seeds[U]).normal(size=(5, 8)) * np.repeat(SMALL["widths"], [3, 2])[:, None]).astype(np.int64)
    def share(s, seeds, S): return sum(s.piece(seeds, U) * (D // len(set(S) - set(U))) for U in seeds)
    def cd(s, rows): return H("cd", [s.record(x) for x in rows])
    def digest_of_draws(s, seeds): return H("drawn", s.cd(s.disk["rows"]), s.i, [s.share(seeds, S) for size in (4, 3) for S in combinations(range(4), size) if s.i in S])

    def test_list(s, rows, sets, holders):
        served = super().test_list(rows, sets, holders)
        s.need(one_row_for_each_size=len({s.rows[x]["signers"] for x in rows}) == len(rows))
        return served

    @step("rows", "sets", "cd")
    def describe(s, rows, sets, cd):
        s.served = [(x, S) for x, S in s.test_list(rows, sets, (3, 4)) if s.i in S]
        s.need(cd=cd == s.cd(rows))
        s.own = {U: s.fresh() for U in combinations(range(4), 2) if min(set(range(4)) - set(U)) == s.i}
        s.disk.update(rows=rows, sets=sets, cd=cd)
        return {max(set(range(4)) - set(U)): {U: v} for U, v in s.own.items()}

    @step("boxes")
    def third(s, boxes):
        seeds = dict(s.own)
        [seeds.update(b) for b in boxes]
        wide = max((s.rows[x]["counts"] for x, _ in s.served), key=sum, default=None)
        for x, S in s.served:
            r, rest = s.rows[x], s.share(seeds, S)[drawn(s.rows[x])] / D
            kappa = s.key_check(rest, r)
            if kappa is None and not s.corrupt:
                raise Refused("key check")
            at = r if s.built("counts of the row") else r | dict(counts=wide)
            if len(S) == 3 or s.keeps("each size"):
                s.need(leaves_in_round_three=lambda: leaf_sum(rest, kappa, at) <= LN2)
        s.seeds, s.drawn = seeds, s.digest_of_draws(seeds)
        return True

    @step("public", "keys")
    def store(s, public, keys):
        s.disk.update(public=public, keys=keys, seeds=s.seeds, drawn=s.drawn)
        return s.load()

    @step()
    def load(s):
        s.test_list(s.disk["rows"], s.disk["sets"], (3, 4))
        s.need(cd_at_a_load=s.disk["cd"] == s.cd(s.disk["rows"]))
        s.key, s.tested = s.disk["public"], {}
        s.g = H("g", s.key["pk"])
        return not s.disk.get("stop")

    @step("row", "S")
    def keys(s, row, S):
        if s.disk.get("stop") or not s.key or (row, tuple(S)) not in s.test_list(s.key["rows"], s.key["sets"], (3, 4)) or s.i not in S:
            raise Refused("not listed")
        if s.filed(row, S) not in s.tested:
            s.need(drawn=s.disk["drawn"] == s.digest_of_draws(s.disk["seeds"]))  # a failure writes no stop
            r, share = s.rows[row], s.share(s.disk["seeds"], S)
            x = share[drawn(r)] / D
            kappa = s.key_check(x, r)
            kappa = np.rint(coef(np.full(8, r["B"] / 2)) * 2**44).astype(np.int64) if kappa is None and s.corrupt else kappa
            try:
                s.need(leaves_in_keys=lambda: leaf_sum(x, kappa, r) <= LN2)
            except Refused:
                s.disk["stop"], s.key = True, None
                s.net.flag("stopped")
                raise
            w = words(x, kappa, r)
            s.net.kappa[token := H("kappa", kappa)] = w["kappa"]
            s.tested[s.filed(row, S)] = dict(share=share, words=w, token=token, keys=s.disk["keys"], g=s.g)
        return True


class Made(Group):
    """Runs of key generation until all pass."""

    def __init__(g, net, rows=(1,), sets=(13,), builds={}, C=(2, 3)):
        g.net, g.rows, g.C, g.builds, g.reads, g.host, net.honest = net, list(rows), C, builds, {}, None, {0, 1, 2, 3} - set(C)
        for _ in range(4000):
            g.disk = [{} for _ in range(4)]
            host = [g.born(i) for i in range(4)]
            boxes = [p.describe(rows=g.rows, sets=list(sets), cd=host[0].cd(rows)) for p in host]
            if None in boxes:
                return
            if all(p.third(boxes=[b[p.i] for b in boxes if p.i in b]) for p in host):
                break
        else:
            return
        seeds = {U: v for p in host for U, v in p.own.items()}
        pub, keys = Public(ROWS[rows[0]], net.rng.bytes(32), sum(host[0].piece(seeds, U) for U in seeds)), {(i, j): net.rng.bytes(32) for i in range(4) for j in range(i, 4)}
        g.d, g.host, g.g, net.pk = type("Record", (), {}), host, H("g", pub.pk), pub.pk
        g.d.public, net.widths[g.g] = dict(rows=g.rows, sets=list(sets), holders=(3, 4), pk=pub.pk, seed=pub.seed, t=pub.t), (SMALL["widths"],) * 2
        [p.store(public=g.d.public, keys={j: keys[min(p.i, j), max(p.i, j)] for j in range(4)}) for p in host]

    def born(g, i): return Member(g.net, i, g.disk[i], i in g.C, g.builds.get(i, ROWS))
    def lead(g, S=(0, 2, 3), row=None, **more): return g.host and all(g.host[j].keys(row=row or g.rows[0], S=list(S)) for j in S) and Lead(g, S, row=row, **more)


def stopped(net, rows, sets):
    """Each listed set is called once under a key in use."""
    g = Made(net, rows, sets)
    [p.keys(row=x, S=list(S)) for p in g.host for x, S in p.served]
    return "stopped" in net.bad


def large(net, rows=(5,), before=None):
    """Party 0 commits to a block of 3,000 attempts on row 5, after a call of Keys on the row before, if there is one."""
    g = Made(net, rows)
    before and g.lead(row=before)
    L = g.lead(B=1, row=5)
    return L and L.pool() and L.each("commit", [0], head=L.head, b=0)


def builds(net):
    """Honest party 1 runs a faulty build, with other counts, from the start."""
    g = Made(net, sets=(7,), builds={1: OTHER}, C=(2, 3))
    L = g.lead((0, 1, 2))
    L and L.pool()
    return "record" in net.bad


def restarts(net):
    """Honest party 0 starts again on a faulty build, with coarser counts, under a key in use."""
    g = Made(net)
    g.builds = {0: COARSE}
    g.restart(0) and g.lead()
    return "stopped" in net.bad


def plain(net):
    g, out = Made(net, (1, 2), (7, 13, 15)), []
    for row, S in ((1, (0, 2, 3)), (2, (0, 1, 2, 3)), (1, (0, 1, 2))):
        L = g.lead(S, row)
        out.append(L and L.pool() and any(L.signs()) and g.restart(0))
    return all(out) and not net.bad


times = lambda count, f, *a: [lambda n: f(n, *a)] * count
slowed, twins = lambda n: large(n) and rate(n), lambda n: large(n, (5, 9), before=9) and off(n)
BASE = ("a seed for pads, all proofs, apart from the seed, approval, approval fits, bound, bound digest, cap for each attempt, class of the holders, committed, drop at the cap, "
        "echo, erased, fresh, key of the pool, label, leaf place, links sum, links weighed, misses, new bytes, new y, numbers from the code, one class, one verdict, own digest, "
        "own entry, own link, own score, own seed, own statement, own task, proofs, proved, row 0 last, rows of this file, scored, secrets open, seeds, steer again, stop, "
        "sum in tree, taken once, uniform pads, values of the set, well formed, wide variance on row 0, window")
TABLE = (
    ("leaves in round three", "round 3 tests the leaf condition: Keys shows a verdict under a key in use", times(20, stopped, (1,), (7, 13))),
    ("each size", "it tests the rests of each listed size: the same", times(60, stopped, (1, 2), (13, 15))),
    ("counts of the row", "each at the counts of its own row: the same", times(20, stopped, (1, 2), (13, 15))),
    ("leaves in round three, leaves in keys", "round 3 and Keys test it: the rate of tries, which time shows, leaves 4/9 by five deviations", times(20, slowed)),
    ("values of the row, one row for each size", "Keys keeps its words under row and set (a menu with two rows of one size): the nonce leaves its distribution", times(6, twins)),
    ("counts in the record, trials on the grid", "record and trials hold the counts (a faulty build): a pool is ready on two records", times(6, builds)),
    ("counts in the record", "the record holds the counts (a restart on a faulty build): Keys shows a verdict under a key in use", times(20, restarts)),
    ("cd at a load, drawn", "Load tests cd and Keys tests Drawn (the same restart): the same", times(20, restarts)))
IDLE = (("leaves in keys", "the leaf condition in Keys alone", times(20, slowed)), ("values of the row", "the row in the name of the words alone", times(6, twins)),
        ("one row for each size", "one row for each size alone", times(6, twins)), ("cd, cd at a load", "the two tests of cd alone, on both faulty builds", times(6, builds) + times(20, restarts)),
        ("drawn", "Drawn alone, on both faulty builds", times(6, builds) + times(20, restarts)), ("trials on the grid", "the counts in the trials alone, on both faulty builds", times(6, builds) + times(20, restarts)),
        ("counts in the record", "the counts in the record alone, on the build that is faulty from the start", times(6, builds)),
        (BASE, "the rules of the base, which glaze_grid_inputs.py plays, on one play of another row", times(6, stopped, (1,), (7, 13))))

if __name__ == "__main__":
    print("1. Honest runs at full size, for the stock verifier")
    for x, wanted in zip(PRINTED, (4, 6, 10)):
        stock(*x, wanted)
    print("2. Plays for each rule")
    controls(say, TABLE, IDLE, [plain] * 4 + [lambda n: large(n) and not off(n) and not rate(n) and not n.bad] * 6, World)
    print("all checks and controls hold" if not bad else "FAILED")
