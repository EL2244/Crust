"""The adversary and the judges of the plays on sessions, ledgers and copies of Flurry, on the parties of _flurry_rules.py.

The adversary is the coordinator and holds the corrupt places. It sees all messages. Its own nonces are zero, since nothing tests them.
The hosts keep no cap on open nonces or entered states and no rate, which the specification demands without fixing their sizes, so such limits would bound the moves that need many of them.
A judge reads the true key only to compare. The leak of a session counts once the value that the adversary forms from messages is c s1 under short noise.
"""
from fractions import Fraction
from math import gcd, lcm, prod

from _flurry_rules import *
from _mldsa65 import intt, ntt
import _short_keys_kit as kit


def rej_q(st):
    """The reading of RejNTTPoly in whole blocks of 168 bytes, as in the reference. No polynomial takes fewer than five."""
    raw = st.read(840)
    while True:
        x = np.frombuffer(raw, np.uint8).reshape(-1, 3).astype(np.int64)
        v = x[:, 0] | x[:, 1] << 8 | (x[:, 2] & 127) << 16
        if len(v := v[v < Q]) >= 256: return v[:256]
        raw += st.read(168)
R.rej_q = rej_q
UNIT, SHORT = 1 << 32, 1 << 20


def token(g, k, i):
    """A commitment of the adversary for place i in the plain form, on the nonce zero."""
    cm, pad = unpads(k.kid, i, op := g.net.fresh(48), k.row)
    return Obj(op=op, made=cm + pack(pad, k.row.bw))
def share(g, k, j):
    """The share of a corrupt place, maker or not, from its pair keys and public values."""
    assert j in g.bad
    if j not in (held := vars(k).setdefault("held", {})): held[j] = g.host[j].form_share(k.D, k.F, k.kid, k.e[j])
    return held[j]
def image(g, k):
    """The vector t, which the openings of the key generation show."""
    total, ops = unpack(read(k.request, "set", (64,), 32, 4416, 64, "terms")[3], 23), [r[:48] for r in k.replies]
    return (total - sum(X(e, R.padded("share", g.lst.lid + b(i) + op, 23)[1]) for e, i, op in zip(k.a, k.D, ops))) % Q


def begin(g, k, S, who=None, at=None):
    """Commit at the honest signers, and tokens for the corrupt ones. who and at name other processes or states."""
    who, at, name = g.host | (who or {}), k.at | (at or {}), g.name()
    own = {i: token(g, k, i) for i in S if i in g.bad}
    made = [own[i].made if i in own else who[i].commit(k.by, at[i], name) for i in S]
    return None if None in made else Obj(name=name, names={}, lab=b"", S=S, own=own, made=made, who=who, at=at)
def renewed(g, k, c, i):
    """The same commitments, but for a new one of signer i."""
    made = c.who[i].commit(k.by, c.at[i], name := g.name())
    return Obj(**vars(c) | dict(names=c.names | {i: name}, made=[made if j == i else m for j, m in zip(c.S, c.made)]))
def bind_to(g, k, c, M, salt=None, shift=0, who=None):
    """Reveal at the honest signers, each with the approval of its application. shift is added to the sum."""
    who = c.who | (who or {})
    mu, rot, request = g.request(k, c.S, c, b"", M, salt)
    n = 192 * k.row.bw
    request = request[:-n] + pack((unpack(request[-n:], k.row.bw) + shift) % (1 << k.row.bw), k.row.bw)
    ops = []
    for i in c.S:
        if i not in c.own: who[i].approve(c.at[i], b"", M)
        ops.append(c.own[i].op if i in c.own else who[i].reveal(k.by, c.at[i], c.names.get(i, c.name), request, b"", M))
    return None if None in ops else Obj(c=c, S=c.S, mu=mu, g=dict(zip(c.S, rot)), request=request, ops=b"".join(ops), who=who)
def collect(g, k, s):
    """Answer at the honest signers. bare is the sum of their responses, less known masks, plus the part of the corrupt signers."""
    S, F, salt, total = read(s.request, "set", (64,), 32, 192 * k.row.bw)
    s.w = Dec(open_sum(Net(0), "", "nonce", k.kid, S, F, s.ops, list(s.g.values()), total, k.row.bw), k.row.bw)
    s.ch = Challenge(g.domain, s.w, s.mu, k.row)
    s.honest = [i for i in S if i not in s.c.own]
    s.z = {i: unpack(v, 23) for i in s.honest if (v := s.who[i].answer(k.by, s.c.at[i], s.c.names.get(i, s.c.name), s.ops))}
    s.whole = len(s.z) == len(s.honest)
    if s.whole: s.bare = (sum(g.unmask(k, s, i) for i in s.z) + mul(s.ch[3], sum((w * share(g, k, j) % Q for j, w in zip(S, weights(S)) if j in s.c.own), np.zeros((L, 256), np.int64)) % Q)) % Q
    return s
def session(g, k, S, M=b"approved", **more):
    """One whole session. It gives None if a Commit or a Reveal refuses."""
    return (c := begin(g, k, S, **more)) and (s := bind_to(g, k, c, M)) and collect(g, k, s)


class Meter:
    """The judge of the budget: the sum over answered sessions of |c|^2 / k at each root, for k fresh honest nonces."""
    def __init__(m, g, k): m.s1, m.B, m.sum, m.count = true_key(g, k), k.row.B, np.zeros(256), 0
    def add(m, s):
        if s and s.whole and R.size(centre(s.bare - mul(s.ch[3], m.s1), Q)) < SHORT:
            m.sum, m.count = m.sum + np.abs(at_roots(s.ch[3])) ** 2 / len(s.honest), m.count + 1
        return s
    def over(m): return m.sum.max() / m.B
def drain(g, k, S, meter, cap=10 ** 6, **more):
    """Sessions on the set S until a Reveal refuses, up to a cap. It gives the number of sessions whose Reveals passed."""
    n = 0
    while n < cap and meter.add(session(g, k, S, **more)): n += 1
    return n
def spare(g, k, i, host=None, state=None): return int((host or g.host[i]).secret(state or k.at[i]).ledger.min())  # ledgers are public
def false_gift(g, k, j, i, inv, amt=2 ** 55): assert j in g.bad; return b(j) + u64(amt) + gift(g.net, g.host[j].mem.K[i], k.kid, j, i, inv, amt)
def take(g, k, i, inv, entries, by=None): return g.host[i].take(by or k.by, k.at[i], inv + b"".join(sorted(e for e in entries if e)))


def share_from(g, k, one, two, i):
    """The share of signer i from two responses on one nonce, less the masks that the corrupt places know."""
    if not (one and two and i in one.z and i in two.z): return None
    lam = lambda s: weights(s.S)[s.S.index(i)]
    return divide(X(two.g[i], g.unmask(k, one, i)) - X(one.g[i], g.unmask(k, two, i)), X(two.g[i], one.ch[3]) * lam(one) - X(one.g[i], two.ch[3]) * lam(two))
def key_from(g, k, i, found): return None if found is None else interpolate({i: found} | {j: share(g, k, j) for j in g.bad[:g.lst.T - 1]})


# ---- the key modulo small numbers ----
def weight(nodes, m, x=0): return prod((Fraction(x - n, m - n) for n in nodes if n != m), start=Fraction(1))
def modq(f): return f.numerator * pow(f.denominator, -1, Q) % Q
def solve_mod(c, v, d):
    """The vector s with c s = v in the ring modulo the prime power d, or None if c has no inverse there."""
    p = next(p for p in range(2, d + 1) if d % p == 0)
    M = np.concatenate([np.array([X(j, c) for j in range(256)]).T, v.T], 1) % d
    for j in range(256):
        if not len(rows := np.flatnonzero(M[j:, j] % p)): return None
        M[[j, j + rows[0]]] = M[[j + rows[0], j]]
        M[j] = M[j] * pow(int(M[j, j]), -1, d) % d
        M = (M - np.outer(M[:, j], M[j]) * (np.arange(256) != j)[:, None]) % d
    return M[:, 256:].T
class Residues:
    """From values small + f c s1 modulo q, for a public fraction f = p / d, it collects s1 modulo d."""
    def __init__(r): r.mod, r.rest, r.used = 1, np.zeros((L, 256), np.int64), 0
    def gain(r, f): return lcm(r.mod, f.denominator) // r.mod
    def add(r, v, f, c):
        d, r.used = f.denominator, r.used + 1
        got = -((2 * d * (v % Q) + Q) // (2 * Q)) * Q * pow(f.numerator, -1, d) % d  # v lies near j q / d, and p c s1 = -j q modulo d
        for p in (p for p in range(2, d + 1) if d % p == 0 and all(p % x for x in range(2, p))):
            e = gcd(d, p ** 9)
            if r.mod % e == 0 or (s := solve_mod(c, got % e, e)) is None: continue
            old = r.mod // gcd(r.mod, p ** 9)
            r.rest, r.mod = (r.rest % old * e * pow(e, -1, old) + s * old * pow(old, -1, e)) % (old * e), old * e
    def key(r): return centre(r.rest, r.mod)


def fraction(g, S, i):
    """The share of i is alpha s1 plus a sum over T - 1 corrupt shares. This is alpha times the weight of i in S."""
    return weight(S, i) * weight((0, *g.bad[:g.lst.T - 1]), 0, i)
def stripped(g, k, s, i, c):
    """The response of i less known masks and less the part of its share that corrupt shares give: noise + fraction c s1, if no hidden mask is left."""
    C = g.bad[:g.lst.T - 1]
    known = sum(modq(weight(s.S, i) * weight((0, *C), j, i)) * share(g, k, j) % Q for j in C) % Q
    return (g.unmask(k, s, i) - centre(mul(c, known), Q)) % Q


# ---- least squares ----
class Squares:
    """The second part of the key from w + c t - A z, which is c s2 under the second part of the nonce and the error of Enc."""
    def __init__(q, g, k): q.g, q.t, q.num, q.den, q.count = g, image(g, k), 0, 0, 0
    def add(q, s):
        if s and s.whole:
            C, gap = at_roots(s.ch[3]), centre(s.w + mul(s.ch[3], q.t) - matvec(A_of(q.g.domain), s.bare), Q)
            q.num, q.den, q.count = q.num + C.conj() * at_roots(gap), q.den + np.abs(C) ** 2, q.count + 1
        return s
    def guess(q): return from_roots(q.num / q.den)
    def key(q):
        """s1 from five rows of A s1 = t - s2, for the first choice of rows that gives a short solution."""
        A, v = ntt(A_of(q.g.domain)), ntt(q.t - np.rint(q.guess()).astype(np.int64))
        for out in range(K):
            M = np.concatenate([np.delete(A, out, 0), np.delete(v, out, 0)[:, None]], 1)
            for j in range(L):
                M[j] = M[j] * inverse(M[j, j]) % Q
                for r in range(L):
                    if r != j: M[r] = (M[r] - M[r, j] * M[j]) % Q
            if R.size(s1 := centre(intt(M[:, L]), Q)) < 1 << 13: return s1
def second_part(g, k): return centre(image(g, k) - matvec(A_of(g.domain), true_key(g, k)), Q)  # for judges


def spread(f, jobs):
    """f on each job, in four processes."""
    kit.JOBS[:] = [(f, j) for j in jobs]
    with multiprocessing.get_context("fork").Pool(4) as pool: return pool.map(run_job, range(len(jobs)), 1)
def run_job(n): f, j = kit.JOBS[n]; return f(*j)


def figures(rows, seeds=2, form="%.2f"):
    """As table(), for plays that give a number. A row is (text, rules or (event, control), play, least, most): the move must reach least, and its control must stay within most."""
    def one(play, seed, drop, args): out = play(n := Net(seed, drop), *args); return out, set(n.refused), n.met
    sides = lambda how: [(how.split(", "), ()), ((), ())] if isinstance(how, str) else [((), (True,)), ((), (False,))]
    done = iter(spread(one, [(play, s, drop, args) for _, how, play, _, _ in rows for drop, args in sides(how) for s in range(seeds)]))
    for text, how, _, least, most in rows:
        got, kept = ([next(done) for _ in range(seeds)] for _ in range(2))
        first, second = ("without: " + how, "under all rules") if isinstance(how, str) else how
        why, show = sorted(set().union(*[r for _, r, _ in kept])), lambda side: ", ".join(form % o for o, _, _ in side)
        met = not isinstance(how, str) or all(r in m for r in how.split(", ") for _, _, m in got)
        check("%s | %s: %s | %s: %s, %s" % (text, first, show(got), second, show(kept), "refused at " + ", ".join(why) if why else "no refusal"),
              met and all(o >= least for o, _, _ in got) and all(o <= most for o, _, _ in kept))
