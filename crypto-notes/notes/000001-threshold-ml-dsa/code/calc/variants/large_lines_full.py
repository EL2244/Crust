"""The plays on the key and on lifts of large_lines_inputs.py at the sizes of ML-DSA-65 (proofs/large-lines.md, Table 2).

Run:  python3 code/calc/variants/large_lines_full.py              (about two minutes on four cores)

A block has 1,536 places and a nonce 1,280. The key has coefficients in [-4, 4], a challenge has 49 signs among 256 places, and the margins are 16 * 196 and 8 * 196.
Holders, chains, ranges and the ideal box for dealing, gates, ties and openings are those of _lines_inputs.py, and the hash is ideal.
An attempt is one block or one nonce, and it is released if all its places lie in the window. The further tests of a signer, responses and signatures are not modelled.
The key: holders run attempt after attempt, and the adversary solves for all of s2 from the opened values, the challenges and the residues of the cheaters.
Lifts: cheaters name their residues, as dealers can on dealt values and on the engine for large groups. The holders take the profile and form program, ranges and margin.
Many attempts then run on arrays, and an attempt ends at the first stage of 96 places (80 for a nonce) that leaves the window.
The first release with a false lift runs again through the holders, with the rule dropped and under all rules. One play is too rare for this, and joins stages that lie in the window.
"""
import sys
from math import comb, log2
from multiprocessing import Pool

from large_lines_inputs import *

BETA = 196


def block(at, sign):
    """The matrix of the challenge with these signs at these places, on one polynomial."""
    C, i = np.zeros((256, 256), np.int8), np.arange(256)
    for a, s in zip(at, sign): C[(i + a) % 256, i] = np.where(i + a < 256, s, -s)
    return C


class Full(World):
    """The box at full size. plant holds the residues, dithers, public values and challenge of one attempt."""
    plant = None

    def one(n, key, rid, g, v, j):
        x = super().one(key, rid, g, v, j); at = next(iter(x.c))
        n.__dict__.setdefault("where", {})[at] = key, (g, v, j)
        if n.plant: n.num[at] = int(n.plant["R"][g, v, j])
        return x

    def draw(n, top, count): return n.plant["public"].tolist() if n.plant else super().draw(top, count)
    def dither(n, rid, i, S, top): return int(n.plant["u"][i]) if n.plant else super().dither(rid, i, S, top)

    def challenge(n, digest, count, tau):
        g = np.random.default_rng(list(digest[:16]))
        return np.kron(np.eye(count // 256, dtype=np.int8), block(*(n.plant["c"] if n.plant else (g.choice(256, tau, replace=False), g.choice([-1, 1], tau)))))


class Big(Group):
    def sign(g, rid, **copy):
        """As for small keys, with the opened values as numbers. view is what the coordinator sees."""
        n, S = g.n, g.P["S"]
        c = g.all("low", S, rid=rid, message=b"m", top=[x[2] for x in n.out[rid]])
        if not c or len({n.calls[("low", rid), j] for j in S if j in n.honest}) != 1: return False
        psi = [(x[0] - int(y)) % Q for x, y in zip(n.out[rid], (8 if g.P["use"] == "nonce" else 16) * c[0] @ n.small)]
        g.view = c[0][:256, :256], np.array(psi)
        return bool(g.all("release", S, rid=rid, psi=psi, **copy))


def full(code, f, widths, used=range(24), use="block", r=11, **more):
    """A profile whose groups all use these lines."""
    count = (1280 if use == "nonce" else 1536) // len(used)
    return cores(code, f, widths, use=use, places=[None if l is None else (g, l) for g in range(count) for l in used], tau=49, r=r, r2=r, **more)


def why(n): return ", ".join(sorted({"%s at %s" % (r, s) for _, s, r in n.refused}))


def reduce(A, width):
    """Elimination modulo q on the first width columns. Gives the matrix and the rank."""
    A, r = A % Q, 0
    for col in range(width):
        at = np.flatnonzero(A[r:, col])
        if not len(at): continue
        A[[r, r + at[0]]] = A[[r + at[0], r]]; A[r] = A[r] * pow(int(A[r, col]), -1, Q) % Q
        rows = np.flatnonzero(A[:, col]); rows = rows[rows != r]
        A[rows] = (A[rows] - np.outer(A[rows, col], A[r])) % Q
        r += 1
        if r == len(A): break
    return A, r


def whole(P, corrupt, drop, tries, **more):
    """Gives (attempts, s2 as the adversary solves it, the true s2, refusals). The adversary reads which residue stands in which line, and the values of residues under keys that it knows."""
    n = Full(1, drop); g = Big(n, P, corrupt); words, have = None, [[] for _ in range(6)]
    for t in range(1, tries + 1):
        rid = g.batch(**more)
        if not rid: return t, None, n.small, why(n)
        g.sign(rid); c, psi = g.view; rows, known = n.rows(rid), n.close()
        if words is None:      # the sums of lines of one polynomial that read no hidden residue; dealers and places are the same in each attempt
            words = []
            for p in range(6):
                part = [{n.where[v][1]: e for v, e in x.c.items() if n.where[v][0] not in known} for x in rows[256 * p:256 * p + 256]]
                cols = sorted({k for x in part for k in x})
                A, r = reduce(np.array([[x.get(k, 0) for k in cols] + [int(i == j) for j in range(256)] for i, x in enumerate(part)], np.int64), len(cols))
                words.append(A[r:, len(cols):])
        mine = np.array([sum(e * n.num[v] for v, e in x.c.items() if n.where[v][0] in known) for x in rows], object)
        move = 16 * ((Q - 1) >> P["r"]) * (np.array(n.calls["view", rid]["J"]) << P["r"] - P["r2"])
        rest = ((mine + move - psi) * pow(16, -1, Q) % Q).astype(np.int64)
        for p in range(6): have[p] += np.column_stack([words[p] @ c % Q, words[p] @ rest[256 * p:256 * p + 256] % Q]).tolist()
        if min(map(len, have)) >= 256:
            solved = [reduce(np.array(x, np.int64), 256) for x in have]
            if all(r == 256 for _, r in solved): return t, np.concatenate([(A[:256, 256] + 4) % Q - 4 for A, _ in solved]), n.small, ""
    return tries, None, n.small, "%d sums" % sum(map(len, have))


class Search:
    """Attempts on arrays, under the program, ranges and margin that an honest holder has formed."""

    def __init__(a, P, corrupt, drop, shift, J, copy):
        a.n = n = Full(2, drop); g = Big(n, P, corrupt, far); a.P, a.J, a.rng = P, J, np.random.default_rng(3)
        rid = None not in g.kid and g.all("request", kid=g.kid[0], salts=[x.hello() for x in g.p], turn=0)
        a.G = G = n.joined[rid[0]] if rid else None
        if not G: return
        h, a.used = g.p[n.honest[0]], [l for i, l in G["places"] if i == 0]
        a.y, a.z = np.array(h.spans(G, copy)).T; a.margin, a.M = h.margin, dealers(G["code"])
        a.bad = np.array([G["who"][0][col % a.M] in corrupt for col in range(G["E"].shape[1])]); a.minus = G["E"][a.used].min(0) < 0
        a.shift = np.array([shift.get(i, 0) for i in range(len(G["places"]))])
        gaps = a.shift.reshape(-1, len(a.used)); a.tied = not ((gaps if G["ties"] else gaps.sum(1)) % Q).any()
        a.turned = np.concatenate([np.stack([block([t], [1]) @ s for t in range(256)]) for s in n.small.reshape(-1, 256)], 1).astype(np.float32)      # row t holds X^t s
        a.step = 96 // len(a.used) * len(a.used) if G["use"] != "nonce" else 80

    def challenges(a, count):
        at, sign = np.sort(np.argpartition(a.rng.random((count, 256)), 49, 1)[:, :49]), 2 * a.rng.integers(0, 2, (count, 49)) - 1
        C = np.zeros((count, 256), np.float32); np.put_along_axis(C, at, sign, 1)
        return at, sign, C

    def stage(a, C, first):
        """The places from first on, for each row of C. Gives (in the window, a false lift, values)."""
        G, M, rng, use, w = a.G, a.M, a.rng, a.G["use"], a.G["widths"]
        A, per, top, here = len(C), len(a.used), 3 if use == "nonce" else 4, slice(first, first + a.step)
        R = rng.integers(0, Q, (A, a.step // per, G["E"].shape[1])); B, low = np.minimum(R + R // 1023, (1 << 23) - 1), (1 << 23 - min(w)) - 1
        B = np.where(a.bad, np.where(a.minus, B & ~low, B | low), B); xi = gamma(B); k = 1 << top
        x = (xi.astype(float) @ G["E"][a.used].T.astype(float)).astype(np.int64).reshape(A, -1) + a.shift[here]
        u = rng.integers(0, k, x.shape)      # only the sum of the dithers modulo 16 or 8 is read
        bits = np.zeros(R.shape[:2] + (len(G["E"]),), np.int64); bits[..., a.used] = u.reshape(A, -1, per) * (use == "nonce")
        T = run(G["code"], lambda v, b: index(B[..., v * M:(v + 1) * M], -xi[..., v * M:(v + 1) * M] % k, b), w, lambda s, i, j: (s >> i - j if i >= j else s << j - i) % (1 << j + top),
                lambda s, b: -s - 1, **({"last": bits << w[-1]} if G["last"] else {"first": bits << w[0]}))[..., a.used].reshape(A, -1)
        mid, over, public = G["middle"], 0, 0 * x      # over is 2^mid times the remainder of the plain form
        if use == "nonce": mid, w1 = 0, T >> w[-1]
        else:
            public = rng.integers(0, Q if use == "plain" else 16 << mid, x.shape) if a.J is None else a.J + public
            J = (2 * (16 * public << mid) + Q) // (2 * Q) if use == "plain" else public
            kept = T >> w[-1] - mid if w[-1] >= mid else T << mid - w[-1]
            x = x + (16 * public if use == "plain" else 16 * ((Q - 1) >> G["r"]) * (J << G["r"] - mid - 4))
            w1 = ((kept + J % (1 << mid) >> mid) + u + (J >> mid)) % 16
            if use == "plain": over = (16 * public << mid) - J * Q
        x %= Q; cs = k * (C @ a.turned[:, here]).astype(np.int64)
        psi = (x - cs - (over >> mid)) % Q + (over >> mid)
        inside = (over + (a.z[here] + a.margin << mid) <= psi << mid) & (psi << mid < over + (Q - a.y[here] - a.margin << mid))
        lift = (x + Q * ((u - x) % k) - Q * w1 + k // 2 * Q) % (k * Q) - k // 2 * Q
        return inside.all(1), (lift != psi + cs).any(1), dict(R=R, u=u, public=public, x=x, w1=w1)

    def attempts(a, count, size=500):
        """Gives (releases, releases with a false lift, the values of the first of these)."""
        out, hits, plant = 0, 0, None
        for _ in range(count // size if a.G and a.tied else 0):
            at, sign, C = a.challenges(size); alive, wrong, kept = np.arange(size), np.zeros(size, bool), []
            for first in range(0, len(a.shift), a.step):
                inside, false, values = a.stage(C[alive], first); kept.append((alive, values)); wrong[alive] |= false; alive = alive[inside]
                if not len(alive): break
            out += len(alive); hits += int(wrong[alive].sum())
            if plant is None and wrong[alive].any():
                i = alive[wrong[alive]][0]
                plant = {key: np.concatenate([v[key][np.searchsorted(who, i)] for who, v in kept]) for key in kept[0][1]}
                plant.update(c=(at[i], sign[i]), R=plant["R"].reshape(len(plant["R"]), -1, a.M))
        return out, hits, plant

    def joined(a, size=2000):
        """One attempt put together under one challenge from stages that lie in the window, the first with a false lift."""
        at, sign, C = a.challenges(1); kept = []
        for first in range(0, len(a.shift), a.step):
            good = ()
            while not len(good): inside, false, values = a.stage(C.repeat(size, 0), first); good = np.flatnonzero(inside & (false | (first > 0)))
            kept.append({key: v[good[0]] for key, v in values.items()})
        plant = {key: np.concatenate([v[key] for v in kept]) for key in kept[0]}
        return dict(plant, c=(at[0], sign[0]), R=plant["R"].reshape(len(plant["R"]), -1, a.M))

    def by_stages(a, count, size=2000):
        """The chances of a release, and of one with a false lift, from the shares of single stages."""
        got = [a.stage(a.challenges(size)[2], a.step * (i % (len(a.shift) // a.step)))[:2] for i in range(count // size)]
        p, clean, m = np.mean([x for x, _ in got]), np.mean([x & ~y for x, y in got]), len(a.shift) // a.step
        return p ** m, p ** m - clean ** m


def again(P, corrupt, drop, shift, copy, plant):
    """The planted attempt through the holders. Gives (a false lift was released, values equal those on arrays, refusals)."""
    n = Full(2, drop); g = Big(n, P, corrupt, far); n.plant, n.shift = plant, shift
    rid = g.batch()
    if rid: g.sign(rid, **copy)
    return "false lift" in n.seen, bool(rid) and [(x[0], x[2]) for x in n.out[rid]] == list(zip(plant["x"].tolist(), plant["w1"].tolist())), why(n) or "a release with true lifts"


def on(code, f, at):
    """The f dealers with the most weight in these lines."""
    load = abs(shape(code)[0][at]).sum(0).reshape(-1, dealers(code)).sum(0)
    return sorted(np.argsort(-load, kind="stable")[:f].tolist())


LAST, TWO, SHIFT, OPEN = list(range(23)), on(C8, 8, [0, 1]), {0: Q // 5, 1: Q - Q // 5}, (-16 * BETA, -16 * BETA)      # the ranges OPEN give the window [0, q)
KEYS = [      # rules, text, profile, cheaters, fields of the request
    ("printed", "A2, a code of the family that is not printed", full(WEAK, 8, W8), readers(WEAK, {0: 1}), {}),
    ("for f", "A2, the code for 8 beside 9", full(C8, 9, W8), nine, {}),
    ("size, distinct in the profile, distinct at the request", "A4 and B3, 25 positions among 24 holders", full(C8, 8, W8, [(wrap + i) % 25 for i in range(24)], N=24, turns=[[j % 24 for j in ALL]]), readers(C8, {wrap: 1}, 24), {}),
    ("distinct in the profile, distinct at the request", "A4 and B3, two positions at one holder", full(C8, 8, W8, turns=[twice]), [j for j in nine if j != nine[1]], {}),
    ("one line", "A5, one place in 24 with no line", full(C8, 8, W8, LAST + [None]), (), {}),
    ("one place", "A5, one line in each group at two places", full(C8, 8, W8, LAST + [0]), (), {}),
    ("dealers formed, distinct at the request", "B3, the request names dealers", full(C8, 8, W8), range(8), dict(dealers=named)),
    ("ones past f", "A2, the code of ones on f dealers", full(ones(8), 8, [18], range(1)), range(8), {}),
    ("E formed", "A3, a matrix beside the chain", full(C8, 8, W8, E=np.eye(25, 50, dtype=np.int64)), range(8), {}),
    ("position names the vector", "B4, one residue for the numbers of a dealer", full(C8, 8, W8), range(8), {}),
    ("position names the group", "B4, one residue for all groups", full(C8, 8, W8), (), {}),
]
LIFTS = [     # rules, text, profile, cheaters, attempts, shifts, J, fields of the release
    ("inner words", "A3, one inner word and the weight 9 for the form with x1 inside", full(INNER, 11, [13] * 4), on(INNER, 11, [0, 1]), 2000, {}, None, {}),
    ("nc on adders", "A3, no complement counted, among four", full(FOUR, 2, [11], range(2)), on(FOUR, 2, [1]), 4000, {}, None, {}),
    ("nc on adders", "A3, no complement counted, on the product for 35", full(FOUR11, 35, [14] * 5, range(25, 49)), on(FOUR11, 35, [25, 26]), 30000, {}, None, {}),
    ("count of widths", "A6, two widths for three adders, where the last width serves twice and the range counts two factors", full(C8, 8, [12, 12]), TWO, 2000, {}, None, {}),
    ("equal widths", "A6, falling widths on a product, with the range of the first", full(TWO8, 17, [20, 20, 20, 11]), on(TWO8, 17, [0, 1]), 1000, {}, None, {}),
    ("not rising", "A6, widths that rise", full(C8, 8, [11, 23, 23]), TWO, 2000, {}, None, {}),
    ("last width", "A6, a last width under r2 - 4, at r = r2 = 13 as in Serac for large groups, on two ones", full(ones(2), 1, [8], range(1), r=13, N=5, S=[2, 3, 4]), [0], 20000, {}, 8191, {}),
    ("b2 in the plain form", "A6, a last width under b2 = 18", full(C8, 8, [18, 18, 10], use="plain", b2=18), TWO, 40000, {}, None, {}),
    ("widths by adder", "A7, widths counted by factors", full(C11, 11, [20, 20, 20, 11]), on(C11, 11, [0, 1]), 1000, {}, None, {}),
    ("ranges formed", "A7, ranges of zero from the profile, on a block", full(C8, 8, [13] * 3, ranges=(0, 0)), TWO, 1000, {}, None, {}),
    ("ranges formed", "A7, ranges of zero from the profile, on a nonce", full(C8, 8, [14] * 3, range(20), use="nonce", ranges=(0, 0)), TWO, 1000, {}, None, {}),
    ("ranges formed", "A7, ranges of zero from the profile, on a nonce and the code for 33", full(C33, 33, [17] * 5, range(80), use="nonce", ranges=(0, 0)), on(C33, 33, [0, 1]), 2000, {}, None, {}),
    ("ranges formed", "A7, ranges from the profile that cancel the margin", full(C8, 8, W8, ranges=OPEN), TWO, 1000, {}, None, {}),
    ("window formed", "A8, a window with no margin", full(C8, 8, W8), TWO, 1000, {}, None, {}),
    ("a tie for each line", "B5, two shifts that cancel under one tie", full(C8, 8, W8), TWO, 500, SHIFT, None, {}),
    ("u in the last adder", "B6, the bits of a nonce in the first adder", full(C8, 8, W8, range(20), use="nonce"), TWO, 500, {}, None, {}),
    ("ranges from the profile", "B9, ranges of zero from a message", full(C8, 8, [13] * 3), TWO, 1000, {}, None, dict(ranges=(0, 0))),
    ("ranges from the profile", "B9, the window [0, q) from a message", full(C8, 8, W8), TWO, 1000, {}, None, dict(ranges=OPEN)),
]
USUAL = [(c, f, [{9: 18, 17: 19, 33: 20, 49: 21}[int(shape(c)[0][0].sum())]] * adders(c)) for c, f in list(PRINTED.items())[:9]] + [(c, PRINTED[c], [22, 21, 20, 19, 18]) for c in (C16, C23, C33)]
USUAL += [(C8, 8, [19, 18, 17]), (C11, 11, [20, 19, 18, 17]), (INNER, 11, [20, 19, 18, 17]), (INNER, 11, [19] * 4), (TWO8, 17, [20] * 4), (FOUR11, 35, [21] * 5), (FOUR, 2, [17])]
FORMED = [("inner words", "A3, one inner word"), ("nc on adders", "A3, no complement counted"), ("widths by adder", "A7, widths counted by factors"), ("ranges formed", "A7 or B9, ranges of zero")]
names = lambda note, drop: note.endswith(" at take") and note[:-8] in drop      # the refusal names a rule of the row


def key_row(i):
    rules, text, P, corrupt, more = KEYS[i]; drop = rules.split(", ")
    t, got, true, _ = whole(P, corrupt, drop, 40, **more); note = whole(P, corrupt, (), 2, **more)[3]
    return ("%s, %d cheaters: all 1,536 coefficients of s2 from %d attempt%s; under all rules: %s" % (text, len(corrupt), t, "s" * (t > 1), note),
            got is not None and (got == true).all() and (note == "0 sums" or names(note, drop)) and len(corrupt) <= P["f"])


def lift_row(i):
    rules, text, P, corrupt, count, shift, J, copy = LIFTS[i]; drop = rules.split(", ")
    out, hits, plant = Search(P, corrupt, drop, shift, J, copy).attempts(count); under = Search(P, corrupt, (), shift, J, copy); out0, hits0, _ = under.attempts(count)
    one, two = (again(P, corrupt, x, shift, copy, plant) for x in (drop, ()))
    kept = why(under.n) if not under.G else "no batch passes its ties" if not under.tied else "%d of %d releases" % (hits0, out0)
    sound = names(kept, drop) and two[2] == kept if not under.G else two[2] == "base at verdict" if not under.tied else out0 > 0 == hits0 and two[2] in ("window at release", "a release with true lifts")
    return ("%s, %d cheater%s, widths %s: a false lift in %d of %d releases from %d attempts; under all rules: %s; the first again through the holders: a false lift, and under all rules: %s"
            % (text, len(corrupt), "s" * (len(corrupt) > 1), " ".join(map(str, P["widths"])), hits, out, count, kept, two[2]), hits > 0 and one[0] and one[1] and not two[0] and sound and len(corrupt) <= P["f"])


def rare_row(_):
    P, small = full(C8, 8, [23, 23, 8], r=13, S=ALL[8:]), LIFTS[6]; a = Search(P, TWO, ["last width"], {}, 8191, {}); p, hit = a.by_stages(200000); plant = a.joined()
    one, two = (again(P, TWO, x, {}, {}, plant) for x in (["last width"], ())); same = Search(small[2], small[3], ["last width"], {}, 8191, {}).by_stages(200000)[1]
    return ("A6, a last width under r2 - 4, at r = r2 = 13, on the code for 8, 8 cheaters, widths 23 23 8: by the shares of 200,000 stages an attempt is released with chance 2^%.1f and with a false lift 2^%.1f (on two ones 2^%.1f); "
            "stages put together, through the holders: a false lift, and under all rules: %s" % (log2(p), log2(hit), log2(same), two[2]), one[0] and one[1] and not two[0] and names(two[2], ["last width"]))


def spans(P, drop): h = Holder(World(0, drop), 0); h.take(P=P); return np.array(h.ranges)


def bounds(short, k, places):
    """A false lift needs the value of a line in an interval of short - k i points, where 196 - i is the size of c s at this place. The chance is summed over the places.
    Gives the mean over keys and challenges, and the mean over challenges for a key with all coefficients of size 4, which is the worst key, since the length is convex in c s."""
    ways = np.array([1], object)
    for _ in range(49): ways = np.convolve(ways, np.array([1] * 9, object))
    total = lambda law: places * sum(p * max(0, s - k * i) for i, p in law for s in short) / Q
    return total([(i, Fraction(int(n), 9 ** 49)) for i, n in enumerate(ways)]), total([(8 * j, Fraction(comb(49, j), 2 ** 49)) for j in range(50)])


if __name__ == "__main__":
    bad = []
    def check(text, ok): print("ok  " if ok else "FAIL", text, flush=True); ok or bad.append(text)
    with Pool(4) as pool:
        jobs = [pool.apply_async(f, (i,)) for f, count in ((key_row, len(KEYS)), (lift_row, len(LIFTS)), (rare_row, 1)) for i in range(count)]
        for job in jobs: check(*job.get())
    for r in (11, 12, 13):
        inside = [1536 * log2(1 - (sum(spans(cores(c, f, w, r=r, r2=r), ["last width"])[0]) + 32 * BETA) / Q) for c, f, w in ((ones(2), 1, [r - 5]), (C8, 8, [23, 23, r - 5]))]
        print("     at r2 = %d a last width under r2 - 4 is at most %d, and all 1,536 places lie in the window with chance 2^%.1f on two ones and 2^%.1f on the code for 8" % (r, r - 5, *inside))
    print("     usual widths: those of Table 1; 22 21 20 19 18 on the codes for 16, 23 and 33; 19 18 17 on the code for 8; 20 19 18 17 on both codes for 11 among 25; 19 with x1 inside; 20, 21 and 17 on the codes for 17, 35 and 2")
    for rule, text in FORMED:
        for use, k, places in (("block", 16, 1536), ("nonce", 8, 1280)):
            short = [int(x) for x in np.max([(spans(P, ()) - spans(P, [rule])).max(0) for c, f, w in USUAL for P in [cores(c, f, w, use=use, ranges=(0, 0))]], 0)]; mean, worst = bounds(short, k, places)
            check("at the usual widths, %s, on a %s: the range lacks at most %d points below and %d above, so an attempt has a false lift with chance under 2^%d in the mean over keys, and under 2^%d for each key"
                  % (text, use, *short, ceil(log2(mean)), ceil(log2(worst))), 0 < mean < worst < 2 ** -30)
    for c in (C11, C23, C33, times(ones(2), C16)):      # each number that line 0 reads is 1023, and one of them fills the sum up to 2^23 - 1
        E, M = shape(c)[0][0], dealers(c); P = int(E.sum()); B = np.where(E > 0, 1023, 0); B[0] = (1 << 23) - 1 - 1023 * (P - 1); a, lifts, up = -gamma(B) % 16, set(), {}
        for b in range(23, 31):
            T = int(run(c, lambda v, _: index(B[v * M:(v + 1) * M], a[v * M:(v + 1) * M], b), [b] * adders(c), lambda s, i, j: s % (16 << b), None)[0])
            lifts.add((int(E @ (Q * a + gamma(B))) - Q * (T >> b)) % (16 * Q) - Q); up[b] = int(spans(cores(c, PRINTED[c], [b] * adders(c)), ["at most 23"])[0, 1])
        n = max(lifts)
        check("on chosen values at widths of 23 to 30, the chain of weight %d lifts to q + %d, under the q + %d of the width 23, and past the bound of the lemma by %d at the width 26 and by %d at 30" % (P, n, up[23], n - up[26], n - up[30]), len(lifts) == 1 and up[26] <= n < up[23])
    print("%d plays on the key, %d on lifts, and one joined from stages; %d checks fail" % (len(KEYS), len(LIFTS), len(bad)))
    sys.exit(bool(bad))
