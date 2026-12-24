"""Tools of the plays on slots: pools of attempts, moves on replies, and what a cheater computes from its memory and the messages."""
from _slots_inputs_world import *

SHORT = dict(K=tuple(range(0, 320, 2)), P=tuple(range(5, 21)), F=tuple(range(2, 9)))
LOW, FEW = dict(packs=("top", "fetch", "low"), multi=True), dict(T=3)
class Ended(Exception): pass
def play(f):
    def run(n):
        try: return f(n)
        except Ended: return False
    return run
class Pool:
    """A world with ready attempts. It ends the play if a holder refuses the profile, the set-up, the key or a batch."""
    def __init__(s, net, size=(4, 1, 2), prof={}, count=12, world={}, plant={}, **batch):
        s.w, s.count, s.batch, s.atts, s.gates, s.n = World(net, profile(*size, **prof), **world), count, batch, [], [], 0
        if not s.w.up: raise Ended("key")
        vars(s.w).update(plant); s.more()
    def more(s, **batch):
        made = s.w.batch(s.count, s.count // 2, **s.batch | batch)
        if made is None: raise Ended("batch")
        s.atts += made[0]; s.gates += made[1]
        return made
    def take(s, *why, test=lambda a, m: True):
        """Ready attempts, a free gate and a message on which the standard's passes end as asked."""
        while True:
            for n in range(8 * (len(s.gates) > 0)):
                s.n += 1; m, got = b"m%d" % s.n, []
                for x in why: got += [a for a in s.atts if a not in got and x in (None, s.w.stock(a, m, s.w.net.omega).why) and test(a, m)][:1]
                if len(got) == len(why): s.atts = [a for a in s.atts if a not in got]; return (*got, s.gates.pop(), m)
            s.more()
def tell(**false):
    """A move that changes the replies to places of these kinds."""
    def move(e, c, j):
        for k, v in e.get("values", {}).items():
            if k[0] in false: e["values"][k] = false[k[0]](k, v).astype(v.dtype)
    return move
zeros = tell(mark=lambda k, e: 0 * e)
def both(*moves): return lambda e, c, j: [m(e, c, j) for m in moves]
released = lambda c: c.z is not None and not ((c.z.z - c.w.true[c.z.a].y - times(c.z.c, c.w.g.s1, Q)) % Q).any()      # z opened, and it is y + c s1
refused = lambda c: released(c) and abs(c.z.z).max() >= G1 - BETA
signed = lambda w, c, m: c.z is not None and w.g.verify(w.g.signature(c.z), m)
def shown(c, name, i=0): v = [x for k, x in c.log.items() if k[0] == name and k[-1] == i]; return np.concatenate(v) if v else None
opened = lambda c: (V := shown(c, "low")) is not None and len(V) == 1536      # all of V
def eliminate(M, m):
    """Solves the system whose last column is the right side, modulo a prime. None if it has no single solution."""
    M, n = M % m, M.shape[1] - 1
    for i in range(n):
        r = np.nonzero(M[i:, i])[0]
        if not len(r): return None
        M[[i, i + r[0]]] = M[[i + r[0], i]]; M[i] = M[i] * pow(int(M[i, i]), -1, m) % m
        x = M[:, i].copy(); x[i] = 0; M = (M - x[:, None] * M[i]) % m
    return None if M[n:].any() else M[:n, n]
def kernel(M, m):
    """A basis of the vectors v with v M = 0 modulo a prime."""
    n = len(M); A, r = np.concatenate([np.array(M, object).reshape(n, -1), np.eye(n, dtype=int).astype(object)], 1) % m, 0
    for c in range(A.shape[1] - n):
        k = next((i for i in range(r, n) if A[i, c]), None)
        if k is None: continue
        A[[r, k]] = A[[k, r]]; A[r] = A[r] * pow(int(A[r, c]), -1, m) % m
        for i in range(r + 1, n): A[i] = (A[i] - A[i, c] * A[r]) % m
        r += 1
    return [A[i, -n:].astype(np.int64) for i in range(r, n)]
W1 = lambda ring, x, node, nodes: int(weight(ring.fam, x, node, tuple(nodes))[0])


def relations(w, ring, sent, used, model=""):
    """One cheater, holder 1. 'sent' lists (its own steps on a view, digest, round, sender, message) for honest senders of one bundle.
    Takes off known covers and gives the sums of messages that read no hidden cover and no hidden part of a mask in the slots in 'used'.
    'model' is what the play assumes of the hidden covers, whichever rules hold: "pairs" (two neighbouring bundles have one value), "one digest", "no last set" or "weak" (values 0 and 1)."""
    a, m, pairs, weak, rows, msgs = w.points.slots(ring.fam)[:w.p.kappa], ring.mod, model == "pairs", model == "weak", [], []
    for me, g, r, j, msg in sent:
        every = [b for b in family(w.h[1].store.setups[w.su].anchors, w.all) if j in b and set(b) <= set(me.made)]
        every = [b for b in every if not (model == "no last set" and b == me.made[-len(b):]) and b not in w.lost]
        for b in every:
            if 1 in b: msg = ring.sub(msg, me.cover(ring, len(msg), j, b, me.covers[b], r, g))
        msgs.append(msg)
        for half in range(1 + pairs):
            row = {("cover", b, 0 if model == "one digest" else g): int(word_at(ring.fam, j, b, a, me.made)[0]) for b in every if 1 not in b}
            rows.append(row | {("mask", t, half): W1(ring, j, a[t], a) * W1(ring, j, a[t], (a[t], 1)) % m for t in used})
    keys = sorted({k for r in rows for k in r if not (weak and k[0] == "cover")}, key=repr); null = kernel([[r.get(k, 0) for k in keys] for r in rows], m)
    return null, msgs, [sum(int(x) * y for x, r in zip(v, rows) for k, y in r.items() if k[0] == "cover") % m for v in null]


def fetch_key(pl, views, used, lanes_, model="", runs=24):
    """Runs up to Fetch on part w. At empty test slots a sum of messages with no hidden cover is linear in s2. views(a, gate, m) gives talks that have sent Fetch."""
    w, rows, pairs = pl.w, [[] for _ in range(6)], model == "pairs"; a0, e0 = w.points.slots(3)[:w.p.kappa], np.eye(64, dtype=np.int64)[0]
    for _ in range(runs):
        a, gate, m = pl.take(None); sent, mine = [], copy.copy(w.h[1].mem[a])
        for c in views(a, gate, m):
            for g, ts in c.order.items():
                for t in ts:
                    if t.members and any(x["name"] == ("fetch", "w", 0) for x in t.members):
                        tag = next((x for x, h in c.party.items() if h.j == 1 and c.steps(x).log.get(("g", t.r)) == g), None)
                        if tag is not None: sent += [(c.steps(tag), g, t.r, j, v) for j, v in c.msgs[g, t.name].items() if j != 1]
        if not sent: return False
        null, msgs, _ = relations(w, N_, sent, used, model); home = np.broadcast_to(mine.wb.s, 26); at = {t: np.nonzero(home == t)[0] for t in used}
        terms_ = []
        for me, g, r, j, _ in sent:      # the point of j on a wire with a known value, and the parts of its term
            c, mu = me.log["c", 0], me.log["mask", ("fetch", "w", 0)].reshape(26, 24); Mc = times(c, np.eye(256, dtype=np.int64), p).T; one = []
            for t in used:
                l1, ls, I = W1(N_, j, 1, (a0[t], 1)), W1(N_, j, a0[t], (a0[t], 1)), W1(N_, j, a0[t], a0); e1 = np.stack([times(c, w.h[1].keys[w.kid].p[i, t], p) for i in range(5, 11)]).reshape(24, 64)
                one.append((t, I, l1, ls, (mine.wb.v * l1 + e0 * ls) % p, e1, mu))
            terms_.append((Mc, one))
        for v in null:
            for lane in lanes_:
                for h in range(0, 24, 1 + pairs):
                    left, right = np.zeros(256, np.int64), 0
                    for i, ((Mc, one), msg) in enumerate(zip(terms_, msgs)):
                        for half in range(1 + pairs):
                            k, x = v[i * (1 + pairs) + half], h + half; right += k * msg[24 * lane + x]
                            for t, I, l1, ls, b, e1, mu in one:
                                j_ = at[t][lane]; left = (left + k * I * ls % p * (b[j_] @ Mc[x % 4 * 64:x % 4 * 64 + 64] % p)) % p
                                right -= k * I % p * l1 % p * ((b[j_] @ e1[x] - mu[j_, x]) % p)
                    rows[h // 4].append(np.r_[left, right % p])
        if min(map(len, rows)) >= 280: break
        if not null: return False
    got = [eliminate(np.array(r), p) for r in rows]
    return all(x is not None and (centre(x, p) == s).all() for x, s in zip(got, w.g.s2))


def squares(w, c, ring, kind, size, truth=None, weak=False, among=None):
    """Kept squares of hidden values under 'size', or among the 'size' values of a row of 'among', in bundles on two slots.
    With truth, the share of all pairs of values that the messages leave, or 1 if the true pair goes. Else the values, or their places in 'among', where one pair is left."""
    g, t = next(((g, t) for g, ts in c.order.items() for t in ts if t.members and t.ring is ring and t.members[0]["name"][0] == kind), (None, None))
    if t is None or len(c.msgs[g, t.name]) < len(t.senders): return None
    me, m, a0 = c.steps(), ring.mod, w.points.slots(ring.fam)[:2]; sent = [(me, g, t.r, j, v) for j, v in c.msgs[g, t.name].items() if j != 1]
    null, msgs, slack = relations(w, ring, sent, (0, 1), "weak" * weak); mine = [x for x in t.members if x["name"][0] == kind]
    if not null: return None
    by = lambda f: [np.concatenate([f(x)[x["home"] == u] for x in mine]) for u in (0, 1)]
    x1, mu, at, v = by(lambda x: me.log["x", x["name"]]), by(lambda x: me.log["mask", x["name"]]), by(lambda x: np.arange(x["n"]) + sum(y["n"] for y in mine[:mine.index(x)])), null[0]
    n = min(map(len, at)); guess, side = [np.arange(size) if among is None else among[x[:n]] for x in at], [0, 0]; right = sum(k * y[:n] % m for k, y in zip(v, msgs)) % m
    for k, (_, _, _, j, _) in zip(v, sent):
        for u in (0, 1):
            l1, ls, I = W1(ring, j, 1, (a0[u], 1)), W1(ring, j, a0[u], (a0[u], 1)), W1(ring, j, a0[u], a0); pt = (x1[u][:n, None] * l1 + guess[u] * ls) % m
            side[u] = (side[u] + k * I % m * ((pt * pt - mu[u][:n, None] * l1) % m)) % m
    gap = (side[0][:, :, None] + side[1][:, None, :] - right[:, None, None]) % m; fit = (gap == 0) | (weak & ((gap + slack[0]) % m == 0))
    if truth is not None: return fit.mean() if fit[np.arange(n), truth[at[0][:n]], truth[at[1][:n]]].all() else 1
    out = np.full(sum(x["n"] for x in mine), -1); one = fit.reshape(n, -1); sure = one.sum(1) == 1; pick = one.argmax(1)
    out[at[0][:n][sure]], out[at[1][:n][sure]] = pick[sure] // size, pick[sure] % size
    return out
def left(me, slot):
    """The public factor of each entry of a_j and b_j in this slot, and of the last mask, in the value that Open shows modulo p."""
    L = me.log["P"]; plan = [b for b, _ in L.coins]; size = [len(x[2]) if x[0] == "a" else x[4] for x in L.left[slot]]; cap = int(np.prod(plan)); at, c = np.arange(cap), None
    for i, (b, z) in enumerate(L.coins):
        x = np.concatenate(basis(W_, b, z.tobytes()))[at // int(np.prod(plan[i + 1:], dtype=int)) % b]; c = x if c is None else W_.mul(c, x)
    A_, B_, at = {}, {}, 0
    for x, n in zip(L.left[slot], size):
        part, J = x[1][1], SLOTS[x[1][1]][1]
        if x[0] == "a": A_.setdefault(part, np.zeros((J, 24, DEG), np.int64))[x[2], x[4]] = W_.mul(c[at:at + n], x[3])
        else: B_[part] = W_.mul(np.repeat(x[3], n, 0), np.tile(c[at:at + n], (J, 1))).reshape(J, n, DEG)
        at += n
    return A_, B_, c, at
def places(A_, B_, aim):
    """The places of the first two test slots of K that fit a value of Open, if all others are empty."""
    aim = (aim[0] - A_[:, 0].sum(0) - B_[:, 0].sum(0)) % p; D = (A_[:, :, None] - A_[:, :1, None] + B_[:, None] - B_[:, None, :1]).reshape(17, -1, DEG) % p
    key = lambda v: v % p @ p**np.arange(6); _, i, j = np.intersect1d(key(D[0][:, :6]), key(aim[:6] - D[1][:, :6]), return_indices=True)
    return list(zip(i, j))
def from_t(w, tail):
    """The key from t and the last five polynomials of s2, or None."""
    t = ((w.g.t1 << 13) + w.g.pub.t0) % Q; rhs = ntt((t[1:] - tail) % Q); s1 = [eliminate(np.concatenate([w.g.pub.A[1:, :, i], rhs[:, i:i + 1]], 1), Q) for i in range(256)]
    if any(x is None for x in s1): return None
    s1 = centre(intt(np.array(s1).T)); return np.concatenate([s1, centre(t - w.g.mv(s1))]).ravel()
def divide(x, c):
    """x over c modulo q, if c is a unit."""
    d = ntt(c[None] % Q)
    if not d.all(): return None
    return centre(intt(ntt(x % Q) * np.array([pow(int(t), -1, Q) for t in d[0]]) % Q))
