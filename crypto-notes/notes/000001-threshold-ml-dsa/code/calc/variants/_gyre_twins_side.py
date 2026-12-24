"""Committees, a lying coordinator and its solvers for gyre_twins_inputs.py. They read messages, supplied draws and the state of corrupt parties. Only key() reads honest disks, to judge a play."""
from _gyre_twins_lead import *

inv = lambda x: pow(int(x), -1, p)


class Com:
    """A committee. told is the byte that callers choose, and shown the one in the purpose that the network brings."""

    def __init__(K, net, N, T, f, told, C=(), old=None, shown=0):
        K.net, K.C, K.good, K.pk, K.name = net, sorted(C), [j for j in range(1, N + 1) if j not in C], old and old.pk, None
        K.at, K.told = {j: Place(net, j, j in C) for j in range(1, N + 1)}, told
        what = dict(label=net.rng.bytes(32), src=old and (old.name, net.record(old.r)), N=N, T=T, f=f)
        K.r = what | dict(vk=[x.choose(**what, byte=told) for x in K.at.values()], byte=told if shown == 0 else shown)
        K.draws = {j: net.rng.bytes(64) for j in K.at}
        K.r["links"] = [None not in K.r["vk"] and x.link(r=K.r, draw=K.draws[j]) for j, x in K.at.items()]
        K.ok = all(K.r["links"])

    def task(K, kind, B=1, new=None, r=None):
        """A task that callers approve. Honest ones approve a move only to the byte that they chose."""
        t = dict(kind=kind, B=B, rec=r or K.r, name=K.name, pk=K.pk, new=new and new.r)
        [x.approved.add(K.net.task(t)) for Z in (K, new) if Z for x in Z.at.values() if x.corrupt or not new or new.r["byte"] == new.told]
        return t

    def approve(K, msg, who=None): [K.at[j].approved.add((K.net.record(K.r), K.name, msg)) for j in who or K.at]
    def approvals(K, msg): return {j: K.at[j].sign("approval", K.net.record(K.r), K.pk, msg) for j in sorted(K.at)[:K.r["T"]]}

    def born(K):
        K.pk, K.name, K.certs = Lead(K.net).serve(K.task("keygen"), K.at)
        return K

    def key(K):
        held = {j: K.at[j].disk["share"]["s"] for j in K.good if "share" in K.at[j].disk}
        return mul(lag(tuple(held), (0,)), np.array(list(held.values())))[0]

    def falls(K, guess): return guess is not None and bool((guess == K.key()).all())


def born(net, e=2, sealed=False, c=2, size=(7, 5, 2)): return Com(net, *size, (e, sealed), range(size[0] - c + 1, size[0] + 1)).born()


def hand(t, B, got, who=None, via="coordinator"):
    sid, V, gifts = got
    return {l: x and x[1] for l in who or B.at for x in [B.at[l].receive(t=t, sid=sid, V=V, gifts={i: (g[1], g[2], g[3][l - 1]) for i, g in gifts.items()}, via=via)]}


def move(A, B, lead=None):
    """A resharing under an honest coordinator, with erasure."""
    t = B.ok and A.task("reshare", new=B)
    got = t and (lead or Lead(A.net)).serve(t, A.at)
    if got:
        acks, B.name = hand(t, B, got), H("name", got[0], got[1], A.pk)
        return all([x.erase(t=t, sid=got[0], V=got[1], gifts={i: g[1:3] for i, g in got[2].items()}, acks=acks) for j, x in A.at.items() if j in A.good])


class Side:
    """Processes that get one sequence of messages."""

    def __init__(v, K, t, M=None, draws=None, **more):
        v.K, v.n, v.t, v.f, v.M, v.opened, v.tokens = K, K.net, t, K.r["f"], sorted(M or K.at), [], {}
        v.draws = draws or {j: v.n.rng.bytes(64) for j in v.M}
        got = {j: K.at[j].join(t, v.draws[j]) for j in v.M}
        v.ok = all(got.values())
        if v.ok:
            v.procs, v.seen, v.log = {j: x[0] for j, x in got.items()}, dict.fromkeys(v.M, 0), []
            v.dealt = v.send("start", dict(M=v.M, hellos={j: x[1] for j, x in got.items()}, objections=[]) | more)
            v.ok = len(v.dealt) == len(v.M)

    def send(v, kind, common={}, own={}, who=None):
        out = {}
        for j in v.procs if who is None else who:
            x = v.procs[j].deliver(row=[(v.seen[j], kind, common | own.get(j, {}))])
            if x and x[0] != "lack":
                v.seen[j] += 1
                out[j] = x
        v.log.append(dict(kind=kind, common=common, own=own, replies=out))
        return out

    def part(v, who, twins=()):
        """A side of these members. Corrupt processes and those in twins are copied."""
        w = copy.copy(v)
        w.procs = {j: v.procs[j].twin() if j in v.K.C or j in twins else v.procs[j] for j in sorted(who)}
        w.seen, w.log, w.opened = dict(v.seen), list(v.log), list(v.opened)
        return w

    def spy(v): return v.procs[min(set(v.procs) & set(v.K.C))]
    def req(v, S=None, active=None, blocks=None): return dict(active=sorted(active or v.procs), blocks=list(range(1, len(v.P) + 1)) if blocks is None else blocks) | ({} if S is None else dict(S=S))
    def S(v): return sorted(v.procs)[:v.spy().q["view"]] if v.spy().byte and v.spy().byte[1] else None

    def test(v, P=None, S=0):
        v.P = sorted(P or v.M)
        follow = v.t["kind"] != "reshare"
        v.last = v.req((v.S() if S == 0 else S) if follow else None)
        v.got = v.send("test", dict(P=v.P, headers={j: v.dealt[j][1:3] for j in v.P}, req=v.last), {l: dict(parcels={j: v.dealt[j][3][l] for j in v.P if j != l}) for l in v.P})
        return v

    def add(v, got, req, strip=True):
        """Sums of the blocks whose groups answered, with seals taken off by the tokens in hand. Missing tokens are guessed as made from a key of zeros."""
        x, S, out = v.spy(), req.get("S"), {}
        for j, y in got.items():
            v.tokens |= {(j, i): a for i, a in (y[2] or {}).items()}
        token = lambda j, i: v.n.token(v.procs[i].padk.get(j, ZERO), x.sid, x.V, S, j, i) if i in v.K.C else v.tokens.get((j, i)) or (None if v.n.part("token order", 1) else v.tokens.get((i, j))) or v.n.token(ZERO, x.sid, x.V, S, j, i)
        for b in req["blocks"]:
            G, at = group(req["active"], v.f, b), block(len(x.local), len(v.P), b)
            if all(b in got.get(i, (0, {}))[1] for i in G):
                off = lambda i: v.n.seal(xors(token(j, i) for j in S if j != i), x.sid, i, x.V, S, G, b, len(at)) if S and v.n.part("seals", 1) and (strip or i in v.K.C) else 0
                out[b] = sum(got[i][1][b] - off(i) for i in G) % p
        return out

    def next(v, sums=None, S=0, **how):
        """Sends sums, true ones unless others are given, and takes the next answers."""
        if sums is None:
            got = v.add(v.got, v.last)
            if len(got) < len(v.P):
                return None
            sums = np.concatenate([got[b] for b in sorted(got)])
        v.opened.append(sums)
        v.last = v.req((v.S() if S == 0 else S) if len(v.opened) < 3 else None, **how)
        v.got = v.send("sums", dict(sums=sums, req=v.last))
        return v

    def tags(v, got, times=1):
        tags = {j: x[-1] for j, x in got.items() if x[0] in ("tags", "shares")}
        return {l: dict(senders=[j for j in tags if j != l for _ in range(times if j in v.K.C else 1)], proofs=[x[l] for j, x in tags.items() if j != l for _ in range(times if j in v.K.C else 1)], signed=False) for l in v.P}

    def echoed(v, times=1):
        v.got = v.send("echoed", {}, v.tags(v.got, times))
        return v

    def value(v):
        vec = {j: x[1] for j, x in v.got.items() if x[0] == "shares"}
        return mul(lag(tuple(vec), (0,)), np.array(list(vec.values())))[0] if len(vec) > v.f and set(vec) - set(v.K.C) else None

    def open(v, times=1):
        vec = {j: x[1] for j, x in v.got.items() if x[0] == "shares"}
        v.got = v.send("opened", {}, {l: x | dict(vectors={j: vec[j] for j in [i for i in vec if i != l][:v.f]}) for l, x in v.tags(v.got, times).items()})
        return v

    def upto(v, stage):
        """True messages from the test on, until ends are shown or the batch locks."""
        while v and len(v.opened) < 3:
            v = v.next()
        return v and (v.echoed().open() if stage == "lock" else v.echoed())

    def sign(v, msg, times=1):
        """Gives the challenge and the response."""
        v.K.approve(msg, v.procs)
        v.got = v.send("sign", dict(msg=msg, approvals={}))
        w = v.echoed(times).value()
        psi = None if w is None else v.open(times).value()
        return None if psi is None else (challenge(v.t["pk"], msg, int(w[0])), psi)

    def seeds(v, votes=None, signed=None):
        """A call for votes, with other tags or signatures if they are given. Gives all seeds that show, with those of corrupt members."""
        got = v.send("vote")
        v.shown = v.send("voted", dict(senders=list(signed), proofs=list(signed.values()), signed=True)) if signed else v.send("voted", {}, v.tags(votes or got))
        return {j: x[1] for j, x in v.shown.items()}


def nonce(bits): return mul(np.array(bits[:2 * BITS]).reshape(2, BITS), 2 ** np.arange(BITS))
def from_nonce(bits, signed): return None if bits is None or signed is None else (signed[1] - nonce(bits)) * inv(signed[0]) % p
def from_two(a, b): return (a[1] - b[1]) * inv(a[0] - b[0]) % p if a and b and a[0] != b[0] else None


def solve(A, y):
    """The unique solution of A x = y, or None."""
    A = [list(map(int, r)) + [int(c)] for r, c in zip(A, y)]
    for c in range(len(A[0]) - 1):
        r = next((r for r in range(c, len(A)) if A[r][c] % p), None)
        if r is None:
            return None
        A[c], A[r] = A[r], A[c]
        A[c] = [x * inv(A[c][c]) % p for x in A[c]]
        A = [x if x is A[c] else [(a - x[c] * b) % p for a, b in zip(x, A[c])] for x in A]
    return [r[-1] for r in A[:len(A[0]) - 1]] if not any(r[-1] for r in A[len(A[0]) - 1:]) else None


def known(v, seeds): return {j: deal(v.n, v.t, tuple(v.M), v.spy().sid, j, x)[1][0] for j, x in seeds.items()}


def signs(views, rows0, f):
    """Bits of the first view from opened squares and the rows of known dealers. views holds pairs of dealers and squares. The signs of some roots fix a row, and the others test the choice."""
    U, w, bits = sorted({j for P, _ in views for j in P} - set(rows0)), len(views[0][0]) - f, []
    A = [[pow(i, g, p) * (i in P) for i in U] for P, _ in views for g in range(len(P) - f)]
    base = next((x for x in itertools.combinations(range(len(A)), len(U)) if solve([A[k] for k in x], [0] * len(U)) is not None), None)
    if base is None or len(A) == len(U):
        return None
    back = np.array([solve([A[k] for k in base], [int(a == b) for b in base]) for a in base], np.int64).reshape(len(U), len(U)).T
    full = mul(np.array(A, np.int64).reshape(len(A), len(U)), back)
    for t in range(-(-2 * BITS // w)):
        r = np.array([root(sq[t * (len(P) - f) + g]) for P, sq in views for g in range(len(P) - f)])
        const = np.array([sum(pow(i, g, p) * int(rows0[i][t]) for i in P if i in rows0) % p for P, _ in views for g in range(len(P) - f)])
        fits = [a for e in itertools.product((1, -1), repeat=len(U)) for a in [(mul(full, (np.array(e, np.int64) * r[list(base)] - const[list(base)]) % p) + const) % p] if (a * a % p == r * r % p).all()]
        if len(fits) != 1:
            return None
        bits += [int(x == y) for x, y in zip(fits[0][:w], r)]
    return bits


def moved(sq, false, k, b): return (1 + root(sq[k]) * inv(root(false[k])) * (2 * b - 1)) * inv(2) % p


def pairs(sq, false, true, seen):
    """Bits from the products of two views under one mask. seen holds sums of values of the false view, each as a list of places with signs and its value."""
    gap, bits = lambda k, a, b: moved(sq, false, 2 * k, a) * moved(sq, false, 2 * k + 1, b) - a * b + int(true[k]), {}
    for terms, value in seen:
        fits = [e for e in itertools.product((0, 1), repeat=2 * len(terms)) if (sum(s * gap(k, *e[2 * n:2 * n + 2]) for n, (k, s) in enumerate(terms)) - value) % p == 0]
        if len(fits) == 1:
            bits |= {2 * k + x: fits[0][2 * n + x] for n, (k, _) in enumerate(terms) for x in (0, 1)}
    return [bits[k] for k in range(2 * BITS)] if len(bits) == 2 * BITS else None
