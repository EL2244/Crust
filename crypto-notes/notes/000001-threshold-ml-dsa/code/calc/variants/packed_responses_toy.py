"""A toy of packed responses, grid nonces and relisting on local tests: it signs for a stock verifier, and each dropped rule shows.

Run: python3 packed_responses_toy.py   (about three minutes)
Five of seven sign on the Fano plane, on stock pieces, beside two cheaters. A dealer gives key and seeds, samplers and the test use floats,
commitments open as an ideal step, and SHAKE256 under a prefix stands for each stream. A call is the label lb and the number that masks, locks and covers name.
"""
import copy
import hashlib
import importlib
from itertools import combinations
from math import exp, log, pi, sqrt

import numpy as np

from _rime_turns import FAMILIES, PS, shares

globals().update({k: getattr(importlib.import_module("_mldsa"), k) for k in "Q ZETAS expand_a mat_vec message_hash pk_encode power2round sample_in_ball sig_encode stock_verify times".split()})
globals().update({k: getattr(importlib.import_module("_steer"), k) for k in ("Key", "combine", "steer")})
rng, bad = np.random.default_rng(5), []
N, F, T, L, V, LN_M, J, P = 7, 2, 5, 31, 170e6, 0.72, 2, 2**255 - 19
P1, P2, STEP, LANES = 53831, 23, (Q - 1) // (16 * L), (8, 9, 10)       # points of parties are 1 to 7
S1, S2, SETS = sqrt(32 * V), sqrt(V), list(combinations(range(N), F))
H = lambda tag, parts, n=64: hashlib.shake_256(tag.encode() + b"".join(len(x).to_bytes(8, "little") + x for x in parts)).digest(n)
ints = lambda tag, parts, m, n=1280: (np.frombuffer(H(tag, parts, 8 * n), "<u8") % np.uint64(m)).astype(np.int64)
field = lambda tag, parts: int.from_bytes(H(tag, parts, 40), "little") % P      # a value modulo P, from 320 bits
num = lambda *x: bytes(x)
assert S1 / P1 >= 1.37 and P1 * P2 >= 2 * (2**19 - 196) - 1 and 2 * exp(-LN_M) <= 1 and max(field("pad", [num(i)]) for i in range(9)) > 2**250


def basis(xs, k, at, m):
    out = 1
    for i, x in enumerate(xs):
        out = out * ((at - x) * pow(xs[k] - x, -1, m) if i != k else 1) % m
    return out


phi = lambda u, zero, j, m: basis([zero] + [x + 1 for x in u], 0, j + 1, m)      # degree f, 1 at 'zero', 0 on u
LANE, BUNDLE = np.arange(1280) % 256 % 3, np.arange(1280) // 256 * 86 + np.arange(1280) % 256 // 3
pack_lanes = lambda x: np.bincount(BUNDLE, x.astype(float), 430).astype(np.int64) % P1      # x holds weighted values under 2^16
weights = lambda u, j: np.array([basis(LANES, s, j + 1, P1) * phi(u, LANES[s], j, P1) % P1 for s in range(3)])[LANE]


def on_coset(offset, step, sigma, span):
    """Integers congruent to offset modulo step, with normal weights."""
    x = ((offset + step // 2) % step - step // 2)[:, None] + step * np.arange(-span, span + 1)
    w = np.exp(-x**2 / (2 * sigma**2)).cumsum(1)
    return x[np.arange(len(x)), (w < rng.random(len(x))[:, None] * w[:, -1:]).sum(1)]


def keep(a, v):
    """The chance to keep a first part with the image a: the normaliser of the second part on an even lattice of step STEP, at variance v, over its largest value. The long gap of the grid is left out."""
    e = 2 * exp(-2 * pi**2 * v / STEP**2)
    return np.exp(np.log((1 + e * np.cos(2 * pi * a / STEP)) / (1 + e)).sum())


def until_kept(draw, v, drop):
    """Draws (first part, image) again until the coin keeps it. Gives them and the number of draws."""
    tries = 0
    while True:
        tries += 1
        y, a = draw(tries)
        if rng.random() < keep(a, v) or "keep" in drop:
            return y, a, tries


class Group:
    def __init__(g, drop=()):
        _, _, g.blocks, _ = FAMILIES["Fano plane"]
        g.active, g.d, _ = shares(FAMILIES["Fano plane"])
        g.drop, g.pieces, rho = drop, rng.integers(-4, 5, (7, 2816)), rng.bytes(32)
        g.a, g.s = expand_a(PS, rho), g.pieces.sum(0)
        g.t1, t0 = power2round((g.mul(g.s[:1280]) + g.s[1280:]) % Q)
        g.pk, g.steering = pk_encode(rho, g.t1), Key(PS, g.a, t0, int(sqrt(3 * V)))
        g.first = copy.copy(g.steering)
        g.first.r2 = 0      # all scores are equal, so the first value that passes the filter is picked
        g.seed, g.pair = {u: rng.bytes(32) for u in SETS}, {frozenset(p): rng.bytes(32) for p in combinations(range(N), 2)}
        g.sigma = {u: ints("lasting", [g.seed[u]], P1) for u in SETS}
        g.shat = (g.s[:1280] + sum(g.sigma.values())) % P1
        g.sent, g.draws, g.count, g.refused, g.tries = np.zeros(N), [], 0, 0, {}

    def mul(g, y): return mat_vec(g.a, y % Q, ZETAS)

    def owned(g, i): return [u for u in SETS if i not in u][-1 if "all sets" in g.drop else 0:]

    def piece(g, u, i, name, k):
        """A piece of the class of attempt k, at the try that was kept."""
        return ints("class", [g.seed[u], num(i), name, num(*((0, 0) if "attempt" in g.drop else (k, g.tries[i, name, k])))], P1)

    def nonce(g, i, name, k):
        def draw(tries):      # each draw takes a new class
            g.tries[i, name, k] = tries
            y = on_coset(sum(g.piece(u, i, name, k) for u in g.owned(i)) % P1, P1, S1, 12)
            return y, g.mul(y)
        y, a, tries = until_kept(draw, V, g.drop)
        g.draws.append(tries)
        index = (np.rint(a / STEP).astype(np.int64)[:, None] + np.arange(-8, 9)) % (16 * L)
        n = (index * STEP - a[:, None] + Q // 2) % Q - Q // 2
        w = np.exp(-n**2 / (2 * V)).cumsum(1)
        at = (w < rng.random(1536)[:, None] * w[:, -1:]).sum(1)
        return np.concatenate([y, n[np.arange(1536), at]]), index[np.arange(1536), at]

    def stock(g, work, K):
        """Commit and open ahead: K attempts of this worker set."""
        name = {i: rng.bytes(64) for i in work}
        made = [{i: g.nonce(i, name[i], k) for i in work} for k in range(K)]
        g.sent[list(work)] += 176 + K * (2 + 192 * np.log2(16 * L))
        return [dict(work=work, name=name, k=k, y={i: x[i][0] for i in work}, w=STEP * (sum(x[i][1] for i in work) % (16 * L)), listed=0, spent=False, sk=g.sk(work, name, K)) for k, x in enumerate(made)]

    def sk(g, work, name, K): return H("stock", [g.pk, num(*work)] + [name[i] for i in work] + [str([g.tries[i, name[i], k] for i in work for k in range(K)]).encode()])

    def d1(g, signers, mu, label, xs):
        assert len({(x["sk"], x["k"]) for x in xs}) == len(xs) <= 64 and len({x["work"] for x in xs}) == 1
        return H("list", [g.pk, num(*signers), num(*xs[0]["work"]), mu, label] + [x["sk"] + num(x["k"]) for x in xs])

    def calls(g, name, coin, senders, places, xs, tildes):
        """The label of a session or a stage, and the call of each attempt: it names the position, or the index in the stock if this rule is dropped."""
        lb = H("lb", [name, str(coin).encode(), num(*senders), num(*places)] + tildes)
        return [(lb, num(x["k"] if "position" in g.drop else a)) for a, x in zip(places, xs)]

    def stage(g, x):
        fresh, x["spent"] = not x["spent"] or "mark" in g.drop, True
        return fresh

    def pad(g, j, among, label, r): return sum((1 if l > j else -1) * field("pad", [g.pair[frozenset((j, l))], label, num(r)]) for l in among if l != j)
    def own(g, j, label): return sum(phi(u, 0, j, P) * field("coin", [g.seed[u], label]) for u in SETS if j not in u) % P
    def meets(g, j, name, coin, rule="point"): return len(coin) == F + 1 and (rule in g.drop or sum(a * (j + 1)**r for r, a in enumerate(coin)) % P == g.own(j, name))      # the test of the own point, at a worker or an idle signer
    def tag(g, j, i, name, coin): return H("tag", [g.pair[frozenset((i, j))], name, str(coin).encode(), num(j, i)], 32)

    def tags(g, idle, work, name, coin):
        """What the idle signers send beside the first stage: a tag for each worker, if the own point lies on the polynomial."""
        g.sent[idle] += 32 * len(work)
        return {(j, i): g.tag(j, i, name, coin) for j in idle if g.meets(j, name, coin, "idle point") for i in work}

    def responds(g, i, idle, name, coin, got): return "tags" in g.drop or all(got.get((j, i)) == g.tag(j, i, name, coin) for j in idle)

    def coin(g, signers, label, senders):
        """The f + 1 coefficients of the coin, from padded terms: the sum over 'senders', and the points."""
        point = {j: g.own(j, label) for j in signers}
        xs, out = [j + 1 for j in signers], [0] * (F + 1)
        for k, j in enumerate(signers):
            poly = [pow(int(np.prod([xs[k] - x for x in xs if x != xs[k]], dtype=object)), -1, P)]
            for x in xs:
                poly = poly if x == xs[k] else [(a - x * b) % P for a, b in zip([0] + poly, poly + [0])]
            for r in range(F + 1):
                out[r] += (poly[r] * point[j] + ("pads" not in g.drop) * g.pad(j, signers, label, r)) * (j in senders)
        g.sent[list(senders)] += 32 * (F + 1)
        return [x % P for x in out], point

    def pick(g, mu, x, coin, name=b"", a=0):
        late = ints("shift", [name, str(coin).encode(), num(a)], 9 * 256, 1281) if coin else None
        shift = late[:1280] % 9 - 4 if coin else np.zeros(1280, np.int64)
        p = steer(g.first if coin and late[1280] % 256 == 0 else g.steering, mu, (x["w"] + g.mul(shift)) % Q)
        return p and (p[0] + shift, *p[1:])

    def share(g, i, work): return sum(g.d // len(set(work) - u) * x for u, x in zip(g.blocks, g.pieces) if i not in u)

    def flag(g, x, i, c):
        v = times(c, g.share(i, x["work"])) / g.d
        return rng.random() < exp(min(0, -np.sum((x["y"][i] * v + v * v / 2) / np.repeat([32 * V, V], [1280, 1536])) - LN_M))

    def lock_seed(g, j, i, call): return H("point-lock", [g.pair[frozenset((i, j))], b"" if "label" in g.drop else call[0], call[1], num(j, i)], 32)

    def point(g, j, x, c, call):
        z = sum(weights(u, j) * ((sum(g.piece(u, i, x["name"][i], x["k"]) for i in x["work"] if u in g.owned(i)) - times(c, g.sigma[u])) % P1) % P1 for u in SETS if j not in u)
        g.sent[j] += 430 * np.log2(P1) / 8
        return (pack_lanes(z % P1) + sum(g.cover(g.lock_seed(j, i, call), call, j, i) for i in x["work"] if i != j)) % P1

    def cover(g, seed, call, j, i): return 0 if "locks" in g.drop else ints("point-cover", [seed, *call, num(j, i)], P1, 430)

    def high(g, i, x, c, call, signers):
        z = x["y"][i][:1280] + times(c, g.share(i, x["work"])[:1280]) * pow(g.d, -1, P2)
        g.sent[i] += 160 * np.log2(P2) + 32 * (T - 1)
        return (z + sum((1 if l > i else -1) * ints("high-mask", [g.pair[frozenset((i, l))], *call], P2) for l in x["work"] if l != i)) % P2, {j: g.lock_seed(j, i, call) for j in signers if j != i}

    def release(g, signers, x, p, call):
        """All messages of a call, and the coordinator's sum. A dictionary gives each party a call of its own."""
        call = call if isinstance(call, dict) else dict.fromkeys(signers, call)
        highs, points = {i: g.high(i, x, p[3], call[i], signers) for i in x["work"]}, {j: g.point(j, x, p[3], call[j]) for j in signers}
        for j in signers:
            points[j] = points[j] - sum(g.cover(highs[i][1][j], call[j], j, i) for i in x["work"] if i != j)
        xs = [j + 1 for j in signers]
        low = sum(np.array([basis(xs, k, s, P1) for s in LANES])[LANE] * (points[j] % P1)[BUNDLE] % P1 for k, j in enumerate(signers))
        low, top = (low + times(p[3], g.shat) + p[0]) % P1, (sum(h[0] for h in highs.values()) + p[0]) % P2
        z = low + P1 * ((top - low) * pow(P1, -1, P2) % P2)
        return (z + P1 * P2 // 2) % (P1 * P2) - P1 * P2 // 2

    def finish(g, msg, p, z):
        out = combine(PS, g.a, g.t1, p[1], p[2], p[3], z % Q)
        good = out is not None and stock_verify(PS, g.pk, b"", msg, out)
        g.refused += out is not None and not good
        return good


tildes = lambda picks: [p[2] if p else bytes(48) for p in picks]
session = lambda g, mu, approvers, xs: H("session", [g.pk, mu, num(*(() if "approvers" in g.drop else approvers))] + [x["sk"] + num(x["k"]) for x in xs])


def sign(g, signers, free, msg, K, form, log_=None):
    """form: two (a response beside each own pass), bits (accept bits first, a fresh session each time) or relisted. Gives the rounds."""
    mu, rounds, listed = message_hash(g.pk, b"", msg), 0, []
    while True:
        while len(free) < 2 * K:
            free += g.stock(free.work, 16)
        if form == "relisted":
            if len(listed) < 2:      # one coin lists the first block with a spare one, or one more spare block beside a stage
                g.count += 1
                blocks = [[free.pop(0) for _ in range(K)] for _ in range(2 - len(listed))]
                name = g.d1(signers, mu, g.count.to_bytes(4, "little"), sum(blocks, []))
                coin, idle = g.coin(signers, name, signers)[0], [j for j in signers if j not in free.work]
                got = g.tags(idle, free.work, name, coin)
                assert all(g.meets(i, name, coin) and g.responds(i, idle, name, coin, got) for i in free.work)
                for n, take in enumerate(blocks):
                    for x in take:
                        x["listed"] += 1
                        assert x["listed"] <= J and not x["spent"]
                    listed.append((take, coin, name, range(n * K, n * K + K)))
                rounds += rounds == 0
            take, coin, name, places = listed.pop(0)
            rounds += 1
        else:
            take, coin, places, rounds = [free.pop(0) for _ in range(K)], None, range(K), rounds + 2
            name = session(g, mu, signers, take)
        picks = [g.pick(mu, x, coin, name, a) for a, x in zip(places, take)]
        calls = g.calls(name, coin, signers, places, take, tildes(picks))
        flags = [{i: fresh and bool(p) and g.flag(x, i, p[3]) for i in x["work"]} for x, p in zip(take, picks) for fresh in [g.stage(x)]]
        for x, p, b in zip(take, picks, flags):
            if form == "two" and p and not all(b.values()):
                g.sent[[i for i in signers if b.get(i, True)]] += 430 * np.log2(P1) / 8
                g.sent[[i for i in b if b[i]]] += 160 * np.log2(P2) + 32 * (T - 1)
        done = False
        for x, p, b, call in zip(take, picks, flags, calls):
            if all(b.values()) and (form == "two" or not done):
                z = g.release(signers, x, p, call)
                rounds += form != "two"
                if log_ is not None:
                    log_.append((x, p, z, call))
                done = done or g.finish(msg, p, z)
        if done:
            for take, *_ in listed:
                free[:0] = [x for x in take if x["listed"] < J]
            return rounds


class Free(list):
    def __init__(s, work): s.work = work


def solve(m, b, p):
    m, b, n = m % p, b % p, m.shape[1]
    w, r = np.concatenate([m, b[:, None]], 1), 0
    for c in range(n):
        k = np.flatnonzero(w[r:, c])
        if not len(k):
            return None
        w[[r, r + k[0]]] = w[[r + k[0], r]]
        w[r] = w[r] * pow(int(w[r, c]), -1, p) % p
        col = w[:, c].copy()
        col[r] = 0
        w, r = (w - col[:, None] * w[r]) % p, r + 1
    return w[:n, n]


rot = lambda c: np.array([times(c, np.eye(256, dtype=np.int64)[i]) for i in range(256)]).T
centre = lambda x: (x + P1 // 2) % P1 - P1 // 2
divide = lambda c, x: None if (r := [solve(rot(c), x[256 * k:256 * k + 256], P1) for k in range(5)])[0] is None else centre(np.concatenate(r))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. Honest runs")
for form, K, count in (("two", 24, 40), ("bits", 20, 200), ("relisted", 14, 200)):
    g, rounds = Group(), []
    signers = [0, 1, 2, 3, 4]
    stocks = [Free(w) for w in g.active if set(w) <= set(signers)][:5]
    for n in range(count):
        rounds.append(sign(g, signers, stocks[n % len(stocks)], b"message %d" % n, K, form))
    left = sum(len(s) for s in stocks) * 3 * (2 + 192 * np.log2(16 * L))
    check(f"{form}: the stock verifier accepts {count} of {count}; rounds {np.mean(rounds):.2f}; kB sent in the mean over the five {(g.sent.sum() - left) / 5e3 / count:.1f}; draws for a nonce {np.mean(g.draws):.2f}",
          g.refused == 0 and abs(np.mean(g.draws) * keep(np.full(1536, STEP / 4), V) - 1) < 0.012)      # at a quarter step the cosine is zero, so keep() gives the mean chance
x = stocks[0][0]
check("a changed message is refused", not g.finish(b"other", *(lambda r: (r[1], r[2]))((sign(g, signers, stocks[0], b"m", 10, "bits", got := []), got[-1])[1])))

print("2. Rules: parties 0 and 1 cheat, and work beside one honest party")


def setup(drop):
    g = Group(drop)
    work = next(w for w in g.active if 0 in w and 1 in w)
    signers = sorted(set(work) | set([j for j in range(N) if j not in work][:2]))
    return g, work, signers, [j for j in signers if j not in work]


def hidden_mask(g, seen):
    """seen: for each carrier, pairs of a challenge and a point with all known terms removed. Solves for the hidden piece of the lasting mask."""
    rows, right = [[] for _ in range(5)], [[] for _ in range(5)]
    for j, ((c0, z0), *rest) in seen.items():
        for c, z in rest:
            m = weights((0, 1), j)[:256, None] * rot(c - c0) % P1
            for k in range(5):
                rows[k].append(np.array([m[BUNDLE[:256] == t].sum(0) for t in range(86)]))
                right[k].append((z0 - z)[86 * k:86 * k + 86])
    hidden = [solve(np.concatenate(r), np.concatenate(b), P1) for r, b in zip(rows, right)]
    return all(h is not None for h in hidden) and (centre((g.shat - np.concatenate(hidden) - sum(g.sigma[u] for u in SETS if u != (0, 1))) % P1) == g.s[:1280]).all()


def strip(g, j, x, c, call):
    """A carrier's point, less the covers and the pieces that the cheaters know."""
    known = sum(weights(u, j) * ((sum(g.piece(u, i, x["name"][i], x["k"]) for i in x["work"] if i not in u) - times(c, g.sigma[u])) % P1) % P1 for u in SETS if j not in u and u != (0, 1))
    return g.point(j, x, c, call) - pack_lanes(known % P1) - sum(g.cover(g.lock_seed(j, i, call), call, j, i) for i in (0, 1))


def replay(drop, after_release):
    """Ask the idle signers for points on one attempt under three challenges each."""
    g, work, signers, idle = setup(drop)
    sign(g, signers, Free(work), b"m", 14, "bits", got := [])
    (x, _, _, true), honest = got[-1], next(i for i in work if i > 1)
    asks = [(sample_in_ball(PS, rng.bytes(48)), (rng.bytes(64), true[1])) for _ in range(3)]
    shown = lambda j, call: g.cover(g.lock_seed(j, honest, true), call, j, honest) if after_release else 0      # from the seed that the true call has shown
    return hidden_mask(g, {j: [(c, strip(g, j, x, c, call) - shown(j, call)) for c, call in asks] for j in idle})


def made_up(drop):
    """One request to one carrier, on four made-up stocks with one string at the honest place and one index. The carrier forms all names itself."""
    g, work, signers, idle = setup(drop)
    same, xs, marks = rng.bytes(64), [], [rng.bytes(48) for _ in range(4)]
    for _ in range(4):
        name = {i: same if i > 1 else rng.bytes(64) for i in work}
        g.tries.update({(i, name[i], k): 1 for i in work for k in range(8)})
        xs.append(dict(work=work, name=name, k=7, sk=g.sk(work, name, 8)))
    calls = g.calls(g.d1(signers, rng.bytes(64), b"", xs), [1, 2, 3], signers, range(4), xs, marks)
    return hidden_mask(g, {idle[0]: [(c, strip(g, idle[0], x, c, call)) for x, call, m in zip(xs, calls, marks) for c in [sample_in_ball(PS, m)]]})


def unapproved(drop):
    """Three must approve. Each of two honest workers is told that it only helps, and that the other one approves beside the cheaters."""
    g = Group(drop)
    work = next(w for w in g.active if 0 in w and 1 not in w)
    signers, mu, (a, b) = sorted(set(work) | {1, next(j for j in range(2, N) if j not in work)}), message_hash(g.pk, b"", b"m"), work[1:]
    xs = g.stock(work, 100)
    picks = [g.pick(mu, x, None) for x in xs]
    told = {j: g.calls(session(g, mu, (0, 1, a if j == b else b), xs), None, signers, range(100), xs, tildes(picks)) for j in signers}
    passed = [k for k, (x, p) in enumerate(zip(xs, picks)) if p and all(g.flag(x, i, p[3]) for i in work)]
    return sum(bool(g.finish(b"m", picks[k], g.release(signers, xs[k], picks[k], {j: told[j][k] for j in signers}))) for k in passed), len(passed)


check("points under three challenges: nothing with the locks, s1 with no lock", not replay((), False) and replay(("locks",), False))
check("the same after a true call: nothing, and s1 if the lock does not name the call", not replay((), True) and replay(("label",), True))
check("one request on four made-up stocks: nothing if locks and covers name the position in the list, s1 if they name the index in the stock", not any(made_up(()) for _ in range(3)) and all(made_up(("position",)) for _ in range(3)))
(a, m), (b, n) = unapproved(()), unapproved(("approvers",))
check(f"two honest workers that are both told to help: {a} signatures from {m} calls, and {b} from {n} with no honest approval if the session does not hash the approvers", a == 0 < b and m > 4)


def known_class(drop):
    g, work, signers, _ = setup(drop)
    sign(g, signers, Free(work), b"m", 14, "bits", got := [])
    x, p, z, _ = got[-1]
    m = sum(g.piece(u, i, x["name"][i], x["k"]) for i in work for u in g.owned(i) if u != (0, 1))
    return ((divide(p[3], (z - p[0] - m) % P1)) == g.s[:1280]).all()


check("one signature: nothing if a class sums over all sets, s1 if it reads one set", not known_class(()) and any(known_class(("all sets",)) for _ in range(3)))


def same_class(drop):
    g, work, signers, _ = setup(drop)
    free, got = Free(work), []
    free += g.stock(work, 60)
    sign(g, signers, free, b"m", 30, "two", got)
    (x, p, z, _), (y, r, w, _) = next((a, b) for a, b in combinations(got, 2) if a[0]["name"] is b[0]["name"])
    s = divide(p[3] - r[3], (z - p[0] - w + r[0]) % P1)
    return s is not None and (s == g.s[:1280]).all()


check("two releases of one state: nothing, and s1 if the class does not name the attempt", not same_class(()) and same_class(("attempt",)))


def two_coins(drop):
    g, work, signers, _ = setup(drop)
    x, mu = g.stock(work, 1)[0], message_hash(g.pk, b"", b"m")
    got = [(p, g.release(signers, x, p, g.calls(name, coin, signers, [0], [x], [p[2]])[0])) for k in (1, 2) for name in [g.d1(signers, mu, num(k), [x])]
           for coin in [g.coin(signers, name, signers)[0]] for p in [g.pick(mu, x, coin, name)] if g.stage(x)]
    return len(got) == 2 and (divide(got[0][0][3] - got[1][0][3], (got[0][1] - got[0][0][0] - got[1][1] + got[1][0][0]) % P1) == g.s[:1280]).all()


check("one nonce under two coins: the mark refuses the second stage, and with no mark the two answers give s1", not two_coins(()) and two_coins(("mark",)))
g, work, signers, idle = setup(())
x, mu = g.stock(work, 1)[0], message_hash(g.pk, b"", b"m")
none = copy.copy(g.steering)
none.flips = 0
check("at the byte zero the pick is the first value that passes the filter", all(steer(g.first, mu, w)[2] == steer(none, mu, w)[2] for w in rng.integers(0, Q, (20, 1536))))
true, point = g.coin(signers, b"c", signers)


def opens(j, drop):
    """The cheaters read a point from the first term of j, with the pads on their own pair keys left in or taken off, and join it to their two points."""
    g.drop, xs = drop, [1, 2, j + 1]
    term, g.drop = g.coin(signers, b"c", [j])[0][0], ()
    read = [(term - off * g.pad(j, (0, 1), b"c", 0)) * pow(basis([l + 1 for l in signers], signers.index(j), 0, P), -1, P) for off in (0, 1)]
    return any(sum(basis(xs, k, 0, P) * y for k, y in enumerate((point[0], point[1], own))) % P == true[0] for own in read)


check("the message of one honest signer leaves the coin shut, and opens it if terms travel with no pads", not any(opens(j, ()) for j in signers[2:]) and all(opens(j, ("pads",)) for j in signers[2:]))


def false_coin(drop, through):
    """The coordinator searches for a polynomial whose pick begins with 1, 1, through the points of both idle signers or of the lone honest worker. Says whether a signature on such a challenge is released."""
    g, work, signers, idle = setup(drop)
    lone, mu = next(i for i in work if i > 1), message_hash(g.pk, b"", b"m")
    for n, x in enumerate(g.stock(work, 12)):
        name = g.d1(signers, mu, num(n), [x])
        c, (u, v) = g.coin(signers, name, signers)[0], (j + 1 for j in idle)
        bent = lambda k: [(g.own(lone, name) - k * (lone + 1)) % P, k, 0] if through == "worker" else [(c[0] + k * u * v) % P, (c[1] - k * (u + v)) % P, (c[2] + k) % P]
        coin, p = next((y, p) for k in range(1, 9999) for y in [bent(k)] if (p := g.pick(mu, x, y, name)) and p[3][0] == p[3][1] == 1)
        if g.meets(lone, name, coin) and g.stage(x) and g.flag(x, lone, p[3]) and g.responds(lone, idle, name, coin, g.tags(idle, work, name, coin)):
            if g.finish(b"m", p, g.release(signers, x, p, g.calls(name, coin, signers, [0], [x], [p[2]])[0])):
                return True
    return False


check("a false coin through the points of both idle signers: refused under the test of the own point at the worker, and with no such test a signature on a challenge of the coordinator's choice", not false_coin((), "idle") and false_coin(("point",), "idle"))
check("a false coin through the point of the lone honest worker: no response without the tags of the idle signers, and with no tags such a signature", not false_coin((), "worker") and false_coin(("tags",), "worker"))
print("3. The two draws, on one coefficient")
for ratio in (1.37, 0.5):
    y = on_coset(rng.integers(0, 1000, 2000000), 1000, 1000 * ratio, 12)
    gap = (np.cos(2 * pi * y / 1000).mean() - exp(-2 * pi**2 * ratio**2)) / sqrt(0.5 / len(y))
    check(f"a uniform class at sigma/p1 = {ratio}: the first Fourier term is {gap:.1f} standard errors off the normal's", (abs(gap) < 4) == (ratio > 1))
a, half = np.arange(STEP), STEP**2 / 4
summed = lambda v: np.exp(-(a[:, None] - STEP * np.arange(-12, 13))**2 / (2 * v)).sum(1)      # the normaliser, as a sum over an even lattice of step STEP
gap = max(abs(keep(a[t:t + 1], V) - summed(V)[t] / summed(V)[0]) for t in range(0, STEP, 997))
check(f"the chance to keep is the sum of the weights on the grid over its largest value, which moves by {1 - summed(V).min() / summed(V)[0]:.1e}", gap < 1e-12)
aim = float(summed(half) @ np.cos(2 * pi * a / STEP) / summed(half).sum())
lean = [np.mean([np.cos(2 * pi * until_kept(lambda _: (None, rng.integers(0, Q - 1, 32)), half, drop)[1] / STEP).mean() for _ in range(100000)]) for drop in ((), ("keep",))]
check(f"at sigma/step = 0.5 the image follows the normaliser under the coin to keep, and not without it: {lean[0]:.4f}, {lean[1]:.4f}, aim {aim:.4f}", abs(lean[0] - aim) < .002 < abs(lean[1] - aim))
print("4. One commitment, J listings: the least share of attempts in which a simulator needs two responses")
for p, h in ((0.7794, 4), (0.7911, 5), (exp(-LN_M), 1)):
    print(f"   pass {p:.3f}, {h} honest: " + ", ".join(f"J = {j}: {max(0, j * p**h - 1) / (j - 1):.2f}" for j in (2, 3, 4)))
raise SystemExit(bool(bad))
