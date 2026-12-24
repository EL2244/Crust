"""Robust Graupel: after a disclosure, a twin shows its lasting point of the opening key in preprocessing.

Run: python3 randomness-graupel-robust.py   (numpy; about a minute)
Members take messages and follow the steps of robust Graupel in the field of M1: deal, echo and lock, vote and disclose, P2, a test, P6 and P7.
Real: the field, 60 ring elements of the opening key at degree f, 11 polynomials an attempt, dealing by streams and items, the counts of tags, and slots of f + 2 dealers.
Ideal: links deliver the keys of a dealing in private, all deal on degree f, and the coin gives the weights of P7 uniformly, in place of the evaluation. One blinded sum stands for P3 and P4.
Mixers, permutations, signs, open places, the least count of masks and the public constant of a sample are left out. A slot has 256 places, the coin is one summed row, and values travel in the transformed domain. No table is decrypted.
The move: the process of member 1 is copied after its echo. All first processes vote and show their seeds. The coordinator leads the twin on with tags that it forms from the shown seed of member 1.
A batch has T members, where the printed form bears this copy.
"""
import copy

from _mldsa65 import *

M1, PARTS, ROWS = 4398046504961, 60, 66      # six attempts


def mulmod(a, b):
    a, b = np.asarray(a, dtype=np.int64), np.asarray(b, dtype=np.int64)
    return (((a * (b >> 21) % M1) << 21) % M1 + a * (b & 2097151) % M1) % M1


def powmod(a, e):
    r = np.ones_like(a)
    while e:
        r, a, e = mulmod(r, a) if e & 1 else r, mulmod(a, a), e >> 1
    return r


root = next(r for r in (pow(g, (M1 - 1) // 512, M1) for g in range(2, 50)) if pow(r, 256, M1) == M1 - 1)
FWD = np.array([[pow(root, (2 * k + 1) * j, M1) for j in range(N)] for k in range(N)])
BWD = np.array([[pow(root, -(2 * k + 1) * j, M1) * pow(N, -1, M1) % M1 for k in range(N)] for j in range(N)])
transform = lambda m, v: np.array([mulmod(m, p[None, :]).sum(1) % M1 for p in v])
H = lambda *a: shake256(repr(a).encode(), 32)
digest = lambda v: shake256(np.ascontiguousarray(v).tobytes(), 32)
stream = lambda key, shape: np.random.default_rng(list(key)).integers(0, M1, shape)
at = lambda points, x: sum(mulmod(p, w) for p, w in zip(points.values(), lagrange(list(points), x, M1))) % M1


class Task:
    """The public data of a batch, and the public maps of its steps. A dealer deals W rows of masks, a blind and a coin."""

    def __init__(t, f, T, sid):
        t.f, t.T, t.sid, t.members = f, T, sid, range(1, T + 1)
        t.W = -(-ROWS * (f + 2) // T)

    def keys(t, seed): return {l: H(seed, "key", l) for l in t.members}
    def flow(t, key, i, l): return stream(H(key, t.sid, i, l), (t.W + 2, N))

    def items(t, seed, i):
        """The f + 1 members after i take their points from streams. Each other member gets its points less its stream."""
        r = {l: t.flow(k, i, l) for l, k in t.keys(seed).items()}
        base = {l: r[l] for l in [(i + d) % t.T + 1 for d in range(t.f + 1)]}
        return {l: (at(base, l) - r[l]) % M1 for l in r if l not in base}

    def points(t, l, keys, items): return {i: (t.flow(k, i, l) + items[i].get(l, 0)) % M1 for i, k in keys.items()}
    def coin(t, points): return sum(p[-1] for p in points.values()) % M1
    def test(t, points, tau): return sum(p[-2] + mulmod(p[:-2], stream(H("rows", tau, i), (t.W, 1))).sum(0) for i, p in points.items()) % M1
    def weights(t, tau): return stream(H("block", tau), (ROWS, PARTS, N))

    def masks(t, points):
        """Slot s adds the next unused row of f + 2 dealers in turn. A dealer whose points are not given adds nothing."""
        used, out = dict.fromkeys(t.members, 0), np.zeros((ROWS, N), dtype=np.int64)
        for s in range(ROWS):
            for d in ((s * (t.f + 2) + k) % t.T + 1 for k in range(t.f + 2)):
                out[s] += points[d][used[d]] if d in points else 0
                used[d] += 1
        return out % M1


def tag(key, t, name, view, body): return H(key, name, t.sid, view, body)
def seed_key(k): return H("tags", k)      # the key of tags from i to l under the key that l deals to i


class Member:
    def __init__(s, t, i, seed, links, point, lasting):
        s.t, s.i, s.seed, s.links, s.point, s.lasting = t, i, seed, links, point, lasting
        s.out, s.step = t.keys(seed), "deal"

    def key(s, i, l):
        """The key of tags from i to l: from the lasting link that l made to i, as printed, or from the key that l deals to i."""
        return H("theta", s.links[l, i], s.t.sid, i, l) if s.lasting else seed_key(s.out[i] if l == s.i else s.held[l])

    def tags(s, name, body=b""): return {l: tag(s.key(s.i, l), s.t, name, name != "vote" and s.view, body) for l in s.t.members if l != s.i}
    def count(s, name, tags, body=lambda i: b""): return 1 + sum(x == tag(s.key(i, s.i), s.t, name, name != "vote" and s.view, body(i)) for i, x in tags.items() if i != s.i)

    def send(s, name, share):
        s.step, s.share = name, share
        return share, s.tags(name, digest(share))

    def deal(s): return s.t.items(s.seed, s.i), s.out

    def echo(s, items, held):
        s.held, s.points, s.step = held, s.t.points(s.i, held, items), "echo"
        s.view = H(s.t.sid, [(i, l, digest(x)) for i in items for l, x in items[i].items()])
        return s.tags("echo")

    def vote(s):
        if s.step == "echo":
            s.step = "dead"
            return s.tags("vote")

    def disclose(s, votes):
        if s.step == "dead" and s.count("vote", votes) >= s.t.T:
            return s.seed

    def lock(s, echoes):
        if s.step == "echo" and s.count("echo", echoes) >= s.t.T:
            return s.send("P2", s.t.coin(s.points))

    def opened(s, vectors, tags):
        """A robust opening: f vectors of others and its own fix the polynomial, and 2f + 1 tags must pass on it."""
        if s.step not in ("P2", "P4") or len(vectors) != s.t.f or s.i in vectors:
            return None
        line = {**vectors, s.i: s.share}
        if s.count(s.step, tags, lambda i: digest(at(line, i))) < 2 * s.t.f + 1:
            return None
        if s.step == "P2":
            s.tau = H("coin", s.view, digest(at(line, 0)))
            return s.send("P4", s.t.test(s.points, s.tau))
        s.step = "P6"
        return None, s.tags("P6", s.tau)

    def convert(s, tags):
        if s.step == "P6" and s.count("P6", tags, lambda i: s.tau) >= s.t.T:
            return s.send("P7", (mulmod(s.t.weights(s.tau), s.point[None]).sum(1) + s.t.masks(s.points)) % M1)


def solve_point(alpha, values):
    """The point x with alpha x = values, by one elimination for each of the 256 places."""
    m = np.concatenate([alpha, values[:, None]], 1)
    for c in range(PARTS):
        m[c] = mulmod(m[c], powmod(m[c, c], M1 - 2)[None])
        factor = m[:, c].copy()
        factor[c] = 0
        m = (m - mulmod(factor[:, None], m[c][None])) % M1
    return m[:PARTS, -1]


def lead(t, twin, corrupt, items, echoes, seeds):
    """The coordinator leads the twin on. It forms all shares from the shown seeds, takes true tags from the corrupt members and forms the others under the keys that the twin dealt."""
    keys = {i: t.keys(x) for i, x in seeds.items()}
    points = {l: t.points(l, {i: keys[i][l] for i in keys}, items) for l in t.members}
    view, others = next(iter(corrupt.values())).view, [i for i in t.members if i != 1]
    tags = lambda name, body: {i: corrupt[i].tags(name, body(i))[1] if i in corrupt else tag(seed_key(keys[1][i]), t, name, view, body(i)) for i in others}
    twin.lock({i: echoes[i][1] for i in others})
    coin = {l: t.coin(points[l]) for l in t.members}
    tau = H("coin", view, digest(at({l: coin[l] for l in others[:t.f + 1]}, 0)))
    for name, shares in (("P2", coin), ("P4", {l: t.test(points[l], tau) for l in t.members})):
        twin.opened({l: shares[l] for l in others[:t.f]}, tags(name, lambda i: digest(shares[i])))
    return twin.convert(tags("P6", lambda i: tau)), tau, points[1]


def relay(t, members, corrupt, items, echoes):
    """The coordinator runs the batch truly, and knows the points that the corrupt dealers gave member 1."""
    toward = lambda sent, l: {i: x[l] for i, x in sent.items() if i != l}
    sent = {l: m.lock(toward(echoes, l)) for l, m in members.items()}
    for _ in range(2):
        sent = {l: m.opened({i: sent[i][0] for i in [i for i in t.members if i != l][:t.f]}, toward({i: x[1] for i, x in sent.items()}, l)) for l, m in members.items()}
    sent = {l: m.convert(toward({i: x[1] for i, x in sent.items()}, l)) for l, m in members.items()}
    return sent[1], next(iter(corrupt.values())).tau, t.points(1, {i: m.out[1] for i, m in corrupt.items()}, items)


def play(f, lasting, disclose):
    """Whether the coordinator and the last f members find the opening key, and the last step of the process of member 1 that they lead."""
    rng = np.random.default_rng(f)
    t = Task(f, 2 * f + 1, rng.bytes(32))
    ok = rng.integers(0, 2, (PARTS, N)) - rng.integers(0, 2, (PARTS, N))
    sharing = {0: transform(FWD, ok % M1), **{i: rng.integers(0, M1, (PARTS, N)) for i in range(1, f + 1)}}
    links = {(i, l): rng.bytes(32) for i in t.members for l in t.members}
    members = {i: Member(t, i, rng.bytes(32), {k: x for k, x in links.items() if i in k}, at(sharing, i), lasting) for i in t.members}
    corrupt = {i: members[i] for i in t.members[-f:]}
    dealt = {i: m.deal() for i, m in members.items()}
    items = {i: d[0] for i, d in dealt.items()}
    echoes = {l: m.echo(items, {i: d[1][l] for i, d in dealt.items()}) for l, m in members.items()}
    led = members[1]
    if disclose:
        led = copy.deepcopy(led)
        votes = {i: m.vote() for i, m in members.items()}
        seeds = {l: m.disclose({i: v[l] for i, v in votes.items() if i != l}) for l, m in members.items()}
        sent, tau, known = lead(t, led, corrupt, items, echoes, seeds)
    else:
        sent, tau, known = relay(t, members, corrupt, items, echoes)
    if not sent:
        return False, led.step
    points = {i: m.point for i, m in corrupt.items()} | {1: solve_point(t.weights(tau), (sent[0] - t.masks(known)) % M1)}
    return bool((centre(transform(BWD, at(points, 0)), M1) == ok).all()), led.step


for f in (1, 8):
    for kind, text, lasting, disclose, last in (("event", "tags keyed by the seed, a twin after a disclosure", False, True, "P7"), ("mend", "tags under lasting keys, the same move", True, True, "P2"),
                                                ("control", "tags keyed by the seed, no disclosure", False, False, "P7"), ("control", "tags under lasting keys, no disclosure", True, False, "P7")):
        found, step = play(f, lasting, disclose)
        assert step == last
        report(kind, f"f = {f}, {2 * f + 1} of {2 * f + 1}, six attempts, {text}: member 1 sends up to {step}", found)
