"""Parties of gyre_copies_inputs.py: the batch engine of helped Gyre with H1 and H2, on short vectors over F_q."""
import copy
import pickle
from functools import lru_cache

from _inputs_kit import *

Q, NB, NC, NT = 8380417, 6, 2, 12      # NC values of NB bits in a nonce, NT trits
BITS = NB * NC
FRESH, KEPT, SHOWS, PAIRS = BITS + NT, NT + NC + 1, BITS + 2 * NT + NC + 1, 2 * BITS + 4 * NT
HALF, ROOT3 = (Q + 1) // 2, 1898495
CHUNKS = 16                            # the first fold of the check cuts into 16 chunks, and the last fold takes the entries that are left


def arr(x): return np.array(x, np.int64) % Q
def vals(key, n, *label): return (np.frombuffer(flow(8 * n, "vals", key, label), "<u8") % Q).astype(np.int64)
def inv(x): return pow(int(x), -1, Q) if x % Q else 0
def mix(w, X): return (np.asarray(w, np.int64).reshape((-1,) + (1,) * (np.ndim(X) - 1)) * X % Q).sum(0) % Q


@lru_cache(None)
def bary(xs):
    out = []
    for a in xs:
        d = 1
        for b in xs:
            d = d * (a - b) % Q if b != a else d
        out.append(inv(d))
    return out


@lru_cache(None)
def lag(xs, z):
    if z in xs:
        return arr([x == z for x in xs])
    full = 1
    for x in xs:
        full = full * (z - x) % Q
    return arr([full * w % Q * inv(z - x) % Q for x, w in zip(xs, bary(xs))])


def root(a):
    """The root in [1, (q-1)/2], or 0 if there is none."""
    a = int(a)
    if a == 0 or pow(a, (Q - 1) // 2, Q) != 1:
        return 0
    z, x, b = pow(10, 1023, Q), pow(a, 512, Q), pow(a, 1023, Q)
    for k in range(12, 0, -1):
        g = pow(z, 1 << (12 - k), Q)
        if pow(b, 1 << (k - 1), Q) != 1:
            x, b = x * g % Q, b * g * g % Q
    return min(x, Q - x)


def cube_root(y): return (lambda s: s if y and pow(s, 3, Q) == y else 0)(pow(int(y), 1862315, Q))
def slots(k): return tuple(-s % Q for s in range(k))
def lanes(rows, k): return np.stack([mix(lag(tuple(range(1, len(rows) + 1)), s), np.array(rows)) for s in slots(k)], -1)
def fits(rows, d): return all((mix(lag(tuple(range(1, d + 2)), j + 1), np.array(rows[:d + 1])) == rows[j]).all() for j in range(d + 1, len(rows)))
def sized(x, *shape): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype == np.int64 and bool(((0 <= x) & (x < Q)).all())
def twin(p): return copy.deepcopy(p, {id(p.net): p.net})
def tag(net, key, i, j, node): return H("seal tag", key, (i, j) if "direction" not in net.drop else sorted((i, j)), node)


def forms(p, rule):
    """A rule on how a value is formed, which corrupt parties follow too unless a play says otherwise."""
    p.net.met.add(rule)
    return rule not in p.net.drop


def xor_all(xs):
    out = bytes(32)
    for x in xs:
        out = xor(out, x)
    return out


class Stops(Party):
    """A party that stops at its first refusal and takes its steps once, in order."""
    at = 0

    def need(s, **tests):
        try:
            Party.need(s, **tests)
        except Refused:
            s.at = -1
            raise

    def form(s, ok):
        if not ok:
            s.at = -1
            raise Refused("form")

    def turn(s, k):
        s.need(order=s.at == k)
        s.at = k + 1


class Helper(Stops):
    """rec is the stored key. The task, the number of groups and the seed come from the caller."""

    def __init__(s, net, rec, corrupt, task=b"", groups=1, seed=b""):
        Party.__init__(s, net, ("helper", rec["me"]), corrupt)
        s.rec, s.me, s.task, s.n, s.seed, s.keys = rec, rec["me"], task, groups, seed, rec["keys"]
        s.M, s.h, s.k = rec["M"], rec["h"], rec["k"]
        s.D, s.peers, s.spent, s.passed = s.h + s.k - 1, [j for j in range(s.M) if j != s.me], set(), False

    def seal(s, body, rule, peers=None):
        s.net.met.add("direction")
        node, out = s.dg, {j: tag(s.net, s.keys[j], s.me, j, s.dg) for j in s.peers}
        s.net.seen.update({(node, s.me, j): a for j, a in out.items()})
        if not forms(s, rule):
            return dict(node=node, tags=out, clear=body)
        among = s.peers if forms(s, "peers") or peers is None else peers
        raw = b"open" + pickle.dumps(wire(body), 4)
        return dict(node=node, tags=out, sealed=xor(raw, flow(len(raw), "G", node, s.me, xor_all(tag(s.net, s.keys[j], j, s.me, node) for j in among))))

    def macs(s, stage): return {j: H("echo", s.keys[j], s.rid, s.me, j, stage, s.dg) for j in s.peers}
    def hear(s, macs, stage):
        """The stages 2 and 5 follow the two folds, and one rule names both."""
        s.need(**{"echo_%d" % (2 if stage == 5 else stage): lambda: all(macs.get(j) == H("echo", s.keys[j], s.rid, j, s.me, stage, s.dg) for j in s.peers)})

    def absorb(s, x, rule=None): s.dg = H("common", s.dg, x if rule is None or forms(s, rule) else 0)
    def point(s, pub): return mix(lag(slots(s.k), s.me + 1), np.asarray(pub).T)
    def counts(s, R, C): return -(-R // (s.M - s.h)), -(-C // (s.M - s.h))
    def follow(s, i): return tuple((i + t) % s.M for t in range(1, s.D + 2))
    def solved(s, i): return tuple((i + t) % s.M for t in range(s.k))
    def length(s, i, j, a, b): return a * (j not in s.follow(i)) + b * (j in s.solved(i))

    def deal(s, phase, R, C):
        (a, b), me, st = s.counts(R, C), s.me, lambda j, use, n: vals(s.keys[j], n, s.rid, phase, use, s.me, j)
        fo, out = s.follow(me), tuple(j for j in range(s.M) if j not in s.solved(me))
        P, Z = np.array([st(j, 0, a) for j in fo]), np.array([st(j, 1, b) for j in out] + [np.zeros(b, np.int64)] * s.k)
        r = lambda j: mix(lag(tuple(x + 1 for x in fo), j + 1), P)
        z = lambda j: mix(lag(tuple(x + 1 for x in out) + slots(s.k), j + 1), Z)
        s.own = r(me), z(me)
        body = lambda j: np.concatenate([r(j)[:a * (j not in fo)], z(j)[:b * (j not in out)]])
        return {j: (body(j) + st(j, 2, s.length(me, j, a, b))) % Q for j in s.peers}

    def take(s, phase, part, digests, R, C):
        a, b = s.counts(R, C)
        s.form(sorted(part) == s.peers and all(sized(part[i], s.length(i, s.me, a, b)) for i in s.peers) and len(digests) == s.M)
        s.need(own_digest=digests[s.me] == H("part", part))
        if forms(s, "list"):
            s.absorb(digests)
        rs, zs = [], []
        for i in range(s.M):
            if i == s.me:
                rs.append(s.own[0]), zs.append(s.own[1])
                continue
            st = lambda use, n: vals(s.keys[i], n, s.rid, phase, use, i, s.me)
            got = (part[i] - st(2, len(part[i]))) % Q
            rs.append(st(0, a) if s.me in s.follow(i) else got[:a])
            zs.append(got[len(got) - b:] if s.me in s.solved(i) else st(1, b))
        ex = lambda X: np.stack([mix([pow(i + 1, o, Q) for i in range(s.M)], np.array(X)) for o in range(s.M - s.h)], 1).reshape(-1)
        s.rand, s.cover = ex(rs), ex(zs)

    def begin(s, rid):
        s.rid, s.dg, s.at = rid, rid, 2
        return s.deal(1, s.n * (FRESH + KEPT), s.n * SHOWS)

    @step("named?")
    def start(s, named=None):
        s.turn(0)
        s.need(task_form=(named is not None) == (s.rec["form"] == "b"))
        s.form(named is None or len(named[0]) == len(named[1]) == s.rec["T"])
        s.need(named_set=named is None or rising(named[0]) and set(named[0]) <= set(range(s.rec["N"])))
        s.named, s.nonce = named, H("nonce", s.keys[s.me], s.rec["kid"], s.me, s.seed, s.task)
        return s.nonce

    @step("nonces")
    def names(s, nonces):
        s.turn(1)
        s.form(len(nonces) == s.M)
        s.need(own_nonce=nonces[s.me] == s.nonce)
        return s.begin(H("batch", s.rec["kid"], s.task, s.n if forms(s, "groups") else 0, s.named if forms(s, "named in rid") else 0, nonces))

    def shows(s, r):
        """The shows of round r for all groups: pairs of factors, a linear part, and whether the show is kept."""
        out = []
        for g in range(s.n):
            a, t = s.prog[g * FRESH:g * FRESH + BITS], s.prog[g * FRESH + BITS:(g + 1) * FRESH]
            if r == 0:
                out += [([(x, x)], 0, False) for x in a] + [([(x, x)], 0, True) for x in t]
            elif r == 1:
                beta = np.array([[root(v) for v in row] for row in s.pub[0][g * FRESH:g * FRESH + BITS]])
                s.void[g] |= (beta == 0).any(0)
                f = s.point(arr([[inv(v) for v in row] for row in beta]))
                out += [([(s.res[0][g * FRESH + BITS + i], t[i])], 0, False) for i in range(NT)]
                out += [([(a[i], f[i] * HALF % Q * (1 << i % NB) % Q) for i in range(c * NB, c * NB + NB)], HALF * ((1 << NB) - 1) % Q, True) for c in range(NC)]
            else:
                cu = np.array([[cube_root(v) for v in row] for row in s.pub[1][g * (NT + NC):g * (NT + NC) + NT]])
                s.void[g] |= (cu == 0).any(0)
                f, f2 = (s.point(arr([[inv(v) ** e * w % Q for v in row] for row in cu])) for e, w in ((1, inv(ROOT3)), (2, -inv(ROOT3))))
                out += [([(t[i], f[i]) for i in range(NT)] + [(s.res[0][g * FRESH + BITS + i], f2[i]) for i in range(NT)], 0, True)]
        return out

    def show(s, r, peers):
        s.state[r] = s.state.get(r) or (s.dg, s.mask, s.cov, len(s.log))
        s.now, sent = [], []
        for pairs, c, kept in s.shows(r):
            m = int(s.prog[s.mask]) if kept else 0
            sent.append((sum(int(x) * int(y) for x, y in pairs) + c - int(s.pcov[s.cov]) - m) % Q)
            s.now.append((pairs, c, m))
            s.mask, s.cov = s.mask + kept, s.cov + 1
        return s.seal(arr(sent), "seal round", peers)

    @step("part", "digests", "peers?")
    def dealt(s, part, digests, peers=None):
        s.turn(2)
        s.take(1, part, digests, s.n * (FRESH + KEPT), s.n * SHOWS)
        s.mask, s.cov, s.log, s.pub, s.res, s.state, s.void = s.n * FRESH, 0, [], {}, {}, {}, np.zeros((s.n, s.k), bool)
        s.prog, s.pcov, s.sent = s.rand, s.cover, {}
        out = s.show(0, peers)
        s.sent[0] = s.now
        return out

    @step("round", "slots", "peers?")
    def reply(s, round, slots, peers=None):
        s.form(round in (0, 1, 2) and round in s.sent and sized(slots, len(s.sent[round]), s.k))
        s.turn(3 + round)
        if round + 1 in s.state:      # only where the order is dropped: the step is taken again
            s.dg, (_, s.mask, s.cov, n) = s.state[round][0], s.state[round + 1]
            s.log = s.log[:s.state[round][3]]
        s.absorb(slots, "slots enter")
        s.pub[round], s.res[round] = slots, (s.point(slots) + arr([m for _, _, m in s.sent[round]])) % Q
        s.log += [(p, (int(x) - c) % Q) for (p, c, _), x in zip(s.sent[round], s.res[round])]
        if round < 2:
            out = s.show(round + 1, peers)
            s.sent[round + 1] = s.now
            return out
        s.K = -(-s.n * PAIRS // CHUNKS)
        s.form(s.K <= CHUNKS)
        s.check = 6 + 2 * CHUNKS - 2 + 2 * s.K, 2 * CHUNKS - 2 + 2 * s.K      # three coins, two random chunks, the mask of the degree test, and a mask and a cover for each kept show
        return dict(macs=s.macs(0), deal=s.seal(s.deal(2, *s.check), "seal dealing"))

    @step("macs", "part", "digests")
    def echo1(s, macs, part, digests):
        s.turn(6), s.hear(macs, 0)
        s.take(2, part, digests, *s.check)
        s.used = [0, 0]
        return s.macs(1)

    def next(s, n, kind=0):
        """The next random sharings, or covers, of the check's dealing."""
        s.used[kind] += n
        return (s.rand, s.cover)[kind][s.used[kind] - n:s.used[kind]]

    def free(s, k, macs, stage, x):
        s.turn(k), s.hear(macs, stage)
        s.mine = arr(x())
        return s.mine

    def lists(s, k, lists):
        s.turn(k)
        s.form(len(lists) == s.M and all(sized(x, len(s.mine)) for x in lists))
        s.need(own_list=(lists[s.me] == s.mine).all(), fit=lambda: fits(lists, s.D))
        s.absorb(lists, "lists enter")
        return lanes(lists, s.k)

    def coin(s, k, lists):
        got = s.lists(k, lists)
        x = int(vals(s.dg, 1, "coin", k, got)[0])
        s.form(x > 2 * CHUNKS)
        return x

    def fold(s, u, v, first):
        """The kept shows of a fold. u and v hold one chunk in each row, at the nodes from first, which is 1, or 0 for a random chunk."""
        K = len(u) + first - 1
        s.u, s.v, s.base, s.all = u, v, tuple(range(first, K + 1)), tuple(range(first, 2 * K + 1 - first))
        h = arr([(mix(lag(s.base, c), u) * mix(lag(s.base, c), v) % Q).sum() for c in s.all if c != K])
        s.hmask = s.next(len(h))
        return s.seal((h - s.hmask - s.next(len(h), 1)) % Q, "seal fold")

    def folded(s, k, slots, stage):
        s.turn(k)
        s.form(sized(slots, len(s.hmask), s.k))
        s.absorb(slots)
        h, first, K = (s.point(slots) + s.hmask) % Q, s.base[0], s.base[-1]
        s.Hs = np.insert(h, K - first, (s.z - h[1 - first:K - first].sum()) % Q)
        return s.macs(stage)

    def reduce(s, rho): s.u, s.v, s.z = mix(lag(s.base, rho), s.u), mix(lag(s.base, rho), s.v), int(mix(lag(s.all, rho), s.Hs))

    @step("macs")
    def echo2(s, macs): return s.free(7, macs, 1, lambda: s.next(1))

    @step("lists")
    def coin1(s, lists):
        g, u, v, s.z = s.coin(8, lists), [], [], 0
        for t, (pairs, x) in enumerate(s.log):
            w = pow(g, t + 1, Q)
            u, v, s.z = u + [w * int(a) % Q for a, _ in pairs], v + [b for _, b in pairs], (s.z + w * x) % Q
        s.gamma, cut = g, lambda X: np.pad(arr(X), (0, CHUNKS * s.K - len(X))).reshape(s.K, CHUNKS).T      # entry p of chunk c is entry 16 p + c - 1
        return s.fold(cut(u), cut(v), 1)

    @step("slots")
    def folded1(s, slots): return s.folded(9, slots, 2)

    @step("macs")
    def echo3(s, macs): return s.free(10, macs, 2, lambda: s.next(1))

    @step("lists")
    def coin2(s, lists):
        s.reduce(s.coin(11, lists))
        a, b = s.next(2)
        return s.fold(np.append(a, s.u)[:, None], np.append(b, s.v)[:, None], 0)

    @step("slots")
    def folded2(s, slots): return s.folded(12, slots, 5)

    @step("macs")
    def echo4(s, macs): return s.free(13, macs, 5, lambda: s.next(1))

    @step("lists")
    def coin3(s, lists):
        rho = s.coin(14, lists)
        s.reduce(rho)
        s.delta = int(vals(s.dg, 1, "degree", rho)[0])
        return s.macs(3)

    @step("macs")
    def echo5(s, macs):
        """The last opening: both sides and the product of the last fold, and the degree test on all random sharings of the program."""
        R = s.prog[:s.n * (FRESH + KEPT)]
        return s.free(15, macs, 3, lambda: [s.u[0], s.v[0], s.z, (s.next(1)[0] + mix([pow(s.delta, i + 1, Q) for i in range(len(R))], R)) % Q])

    @step("lists")
    def last(s, lists):
        f, g, h, _ = s.lists(16, lists)
        s.need(product=(f * g % Q == h).all())
        return s.macs(4)

    @step("macs")
    def done(s, macs):
        s.turn(17), s.hear(macs, 4)
        s.passed = True
        s.out = [np.append(s.res[1][g * (NT + NC) + NT:(g + 1) * (NT + NC)], s.res[2][g]) for g in range(s.n)]
        return True

    @step("req")
    def hand(s, req):
        s.form(s.passed and s.me in req["senders"] and all(g in range(s.n) for g in req["groups"]))
        rules(s, s.rec, req)
        if s.named is not None:
            s.need(named_signers=list(req["S"]) == list(s.named[0]), named_nonces=list(req["nonces"]) == list(s.named[1]))
        s.need(spent=not s.spent & set(req["groups"]))
        s.spent |= set(req["groups"])
        lab, key = label(s.rec, s.rid, req, s.void), lambda j: s.keys[s.rec["off"] + j]
        return dict(vals={g: (s.out[g] - sum(vals(key(j), NC + 1, "hand", s.me, j, lab, g) for j in req["S"])) % Q for g in req["groups"]}, macs={j: H("mac", key(j), s.me, j, lab) for j in req["S"]})


def label(rec, rid, req, pub): return H("label", rec["kid"], rid, req, np.asarray(pub, np.int64))


def rules(p, rec, req):
    """The rules on a request, which senders and signers both test."""
    S, A = req["S"], req["senders"]
    p.form(set(req) - {"e0"} == {"groups", "S", "nonces", "senders"} and len(S) == len(req["nonces"]) and req["groups"] and rising(req["groups"]) and set(S) <= set(range(rec["N"])) and set(A) <= set(range(rec["M"])))
    e0 = rec["e0"] if forms(p, "e0 formed") else req.get("e0", rec["e0"])
    p.need(signers=len(S) == rec["T"] and rising(S), senders=rising(A), count=2 * len(A) > rec["M"] + rec["h"], e0=2 * len(A) > rec["M"] + rec["h"] + e0)
