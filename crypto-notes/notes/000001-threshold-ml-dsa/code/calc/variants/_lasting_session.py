"""A small model of the session on a lasting engine key (proofs/glaze-lasting-pool.md, sections 2 and 3). The store is dealt, as Lemma T describes it.

Degree 8, rank 2, two samples, P = 257, L = 6, rows of 4 values on 9 columns with digits of 4 bits, 3 of 6. Parties take messages only.
A net with the field strict adds two rules that others back: the own opening at the own place, and the claims in vw.
The program makes two bits from slots 0 and 1 and opens their sum under the square mask in slot 2, and their product under the plain slot 3.
"""
import functools

import numpy as np

from _inputs_kit import H, Party, Refused, flow, step

P, L, Q, DEG, RANK, NC, T, N = 257, 6, 2**61 - 1, 8, 2, 2, 3, 6
K, D, B = 4, 2, 4
COLS, NS, M, S_G, CUT, BT = 2 * K - 1 + D, DEG * NC, 24, 16, 12, 14
SIG, SY, SPM, SLG, HL, ML, SW = 4.5 * P * L, 2.0**21, 2.0**40, 2.0**36, 2**44, 2**37, 2.0**30
B1, GRAM, BDI, BW, RADIX, LANES = 2.5 * M * (SY**2 + S_G**2 * NS * (SIG**2 + 4**CUT / 12)), S_G**2 * 150, 60**2, 2**35, 17, 3
ROOTS = [pow(3, (P - 1) // (2 * DEG) * (2 * i + 1), P) for i in range(DEG)]
PAIRS = [(a, b) for a in range(RANK) for b in range(a, RANK)]
O = lambda x: np.array([int(v) for v in x], object)
cen = lambda x, m: (x + m // 2) % m - m // 2
near = lambda x, y: x + cen(y - x, P)


def mul(a, b):
    c = np.convolve(a, b)
    return c[:DEG] - np.append(c[DEG:], 0)


def res(count, m, *label):
    raw = flow(16 * count, *label)
    return O(int.from_bytes(raw[16 * i:16 * i + 16], "little") % m for i in range(count))


def slots(x): return O(sum(int(x[DEG * j + k]) * pow(r, k, P) for k in range(DEG)) % P for j in range(len(x) // DEG) for r in ROOTS)
def lin(w): return O(cen(sum(int(w[DEG * j + i]) * pow(r, k, P) for i, r in enumerate(ROOTS)), P) for j in range(NC) for k in range(DEG))  # <lin(w), x> = <w, slots(x)> mod P
def unslot(w): return O(sum(int(v) * pow(r, -k, P) for v, r in zip(w, ROOTS)) * pow(DEG, -1, P) % P for k in range(DEG))
def lag(pts, x, m=Q): return O(np.prod([(x - b) * pow(a - b, -1, m) % m for b in pts if b != a] or [1], dtype=object) % m for a in pts)
def horner(co, x): return functools.reduce(lambda y, c: (y * x + int(c)) % Q, co, 0)
def cut(v): return [v[DEG * j:DEG * j + DEG] for j in range(len(v) // DEG)]
def weight(S, i): return lag([j + 1 for j in S], 0)[S.index(i)]


MSG, COL = list(range(1, K + 1)), list(range(K + 1, K + 1 + COLS))
ENC = np.array([lag(MSG, c) for c in COL], object)  # values at the points to values at the columns
EXT = np.array([lag(COL[:2 * K - 1], c) for c in COL], object)  # a polynomial of degree 2K - 2 is sent as its values at the first 2K - 1 columns
SUM = sum(lag(COL[:2 * K - 1], a) for a in MSG) % Q


def vec(store, sid): return [cut(res(RANK * DEG, Q, "vec", store, sid, j)) for j in range(NC)]
def inner(a, x): return np.concatenate([sum(mul(u, v) for u, v in zip(aj, cut(x))) % Q for aj in a])
def quad(a, t): return np.concatenate([sum((1 + (u != v)) * mul(mul(aj[u], aj[v]) % Q, y) for (u, v), y in zip(PAIRS, cut(t))) % Q for aj in a])
def times(x, y): return np.concatenate([mul(u, v) for u, v in zip(cut(x), cut(y))])
def ds(a, ct, f): return (quad(a, f[RANK * DEG:]) - 2 * times(ct, inner(a, f[:RANK * DEG]))) % Q
def matrix(fun, n): return np.array([fun(O(np.arange(n) == i)) for i in range(n)], object).T  # the matrix of a linear map


def leaves(seeds, count, *label):
    """u and the tag of each row and column, or with one seed missing the key part."""
    r = [[res(count, Q, "leaf", s, c, label) if s else O([0] * count) for s in col] for c, col in enumerate(seeds)]
    return np.array([sum(x) % Q for x in r], object).T, np.array([sum(i * y for i, y in enumerate(x)) % Q for x in r], object).T


def deal(net):
    """The ideal store: sk, its triangle, shares, trees and lasting rows. It returns the stores and the secret."""
    g = net.rng
    sk = O(g.integers(0, 2, RANK * DEG) - g.integers(0, 2, RANK * DEG))
    v = np.concatenate([sk] + [mul(cut(sk)[a], cut(sk)[b]) for a, b in PAIRS])
    co = [v] + [res(len(v), Q, g.bytes(16)) for _ in range(T - 1)]
    name, keys = g.bytes(16), {(i, j): g.bytes(32) for i in range(N) for j in range(i + 1, N)}
    st = [dict(key=b"signing key", name=name, f=sum(c * (i + 1) ** e for e, c in enumerate(co)) % Q, k={j: keys[min(i, j), max(i, j)] for j in range(N) if j != i}, p={}, v={}, marks=set()) for i in range(N)]
    for j in range(N):
        st[j]["seal"] = H("seal", name, st[j]["f"])  # stands for the keyed tag on all bytes
        for h in range(N):
            if h != j:
                seeds, dig = [[g.bytes(16) for _ in range(2**B)] for _ in COL], O(g.integers(0, 2**B, COLS))
                val, tag = st[j]["f"].reshape(-1, K).dot(ENC.T) % Q, res(10 * COLS, Q, g.bytes(16)).reshape(10, COLS)
                st[j]["p"][h] = seeds, tag
                st[h]["v"][j] = [[s if x != dig[c] else None for x, s in enumerate(col)] for c, col in enumerate(seeds)], dig, (dig * val - tag) % Q
    return st, sk


class Signer(Party):
    def __init__(s, net, i, store, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.st, s.at, s.disk = i, store, None, set(store["marks"])

    def uses(s, rule): return s.net.met.add(rule) or rule not in s.net.drop  # a rule on how all parties form a value
    def gauss(s, w, n): return O(np.rint(s.net.rng.normal(0, w, n)))
    def tag(s, j, frm, to, *m): return H("tag", s.st["k"][j], s.st["key"], frm, to, m)  # m holds the digest, which names the step by its place in the chain
    def zs(s, count, m, *label, over=None): return sum((1 if j > s.i else -1) * res(count, m, "zs", s.st["k"][j], label) for j in over or s.S if j != s.i) % m
    def toward(s, h, count, use): return s.zs(count, Q, s.sid, h, use, over=None if s.uses("pad over all") else [j for j in s.S if j != h] if h != s.i else [s.i]) + O([0] * count)
    def label(s, j, h, use): return (s.st["name"], s.sid if s.uses("labels") else 0, j, h, use)  # one stream of a leaf serves all rows and covers under a label
    def covers(s, group): return "check", group if s.uses("covers by group") else s.calls[group] if s.net.reading == "count" else 0
    def crash(s): s.st["marks"], s.at = set(s.disk), None

    def drop(s):
        """The caller drops the store. The session ends in the same act, and the marks go."""
        s.st, s.at = dict(s.st, marks=set()), None if s.keeps("drop ends sessions") else s.at

    def turn(s, *at):
        ok, s.at = s.at in at, None
        s.need(order=ok, unmarked_now=not s.st["marks"] & set(s.S))

    def tags(s, tags, rule, *m): s.need(**{rule: lambda: all(tags.get(j) == s.tag(j, j, s.i, *[x[j] if isinstance(x, dict) else x for x in m]) for j in s.o)})
    def view(s, *x): s.dg = H("view", s.dg, x)
    def call_view(s, claims): return H("vw", s.dg, claims) if getattr(s.net, "strict", False) and s.uses("claims in vw") else s.dg  # the caller's digest vw, which the first hash of Check reads

    @step("S", "form", "opened?")
    def start(s, S, form, opened=None):
        s.need(tag_on_the_store=s.st["seal"] == H("seal", s.st["name"], s.st["f"]))
        s.need(size=len(S) >= T and len(set(S)) == len(S) and s.i in S, unmarked=not s.st["marks"] & set(S))
        s.S, s.o, s.form, s.nonce, s.at = S, [j for j in S if j != s.i], form, s.fresh(), 0
        s.opened = [0, 1] if opened is None or s.keeps("task") else opened
        s.need(task=opened in (None, [0, 1]))
        return s.nonce

    @step("nonces", "a?", "lam?")
    def upload(s, nonces, a=None, lam=None):
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        s.sid = s.dg = H("sid", s.st["key"], s.st["name"] if s.uses("store in the task") else 0, s.S, s.form, s.opened, nonces)
        s.a = vec(s.st["name"], s.sid) if a is None or s.keeps("vectors") else a
        s.lam = weight(s.S, s.i) if lam is None or s.keeps("weights") else lam
        s.f, s.nz = s.lam * s.st["f"] % Q, s.gauss(SIG, NS)
        s.pad = s.zs(NS, Q, "upload", s.sid) if s.uses("pad on samples") else O([0] * NS)
        sa = (inner(s.a, s.f[:RANK * DEG]) + s.nz + s.pad) % Q
        s.ct = (sa >> CUT << CUT) + 2 ** (CUT - 1)
        s.ph, s.y, main = s.nz - (sa - s.ct), s.gauss(SY, M), s.form == "main"
        s.need(K1=sum((sa - s.ct) ** 2) <= 2 * NS * 4**CUT / 12)
        s.iv = O(s.net.rng.integers(-HL, HL, 2 * LANES))
        s.lm = s.iv + s.gauss(SLG, 2 * LANES)
        s.lm[0::2] = near(s.lm[0::2], -RADIX * s.lm[1::2])
        s.Y, s.groups, s.calls, s.open_calls = near(s.gauss(SW, 2 * LANES), 0), {0, 1}, {}, {}
        s.rnd = [s.fresh() for _ in range(4)]
        s.rows, s.cover, hand = {}, {}, {}
        for h in s.o:
            vals = np.concatenate([s.y, s.lm, O([0, 0])] if main else [s.y, s.Y + s.toward(h, 6, "zeta"), s.toward(h, 6, "zeta'")]) % Q
            hand[h] = s.commit(h, vals)
        s.at = 1
        return dict(ct=sa >> CUT, cm=[H("cm", s.sid, s.i, e, r) for e, r in enumerate(s.rnd)], hand=hand)

    def commit(s, h, vals):
        rows = vals.reshape(-1, K).dot(ENC.T) % Q
        u, tag = leaves(s.st["p"][h][0], len(rows) + 2, s.label(s.i, h, "rows"))
        cov = [s.mask(u[len(rows) + e], s.toward(h, 1, ("cover", e))[0]) for e in range(2)]
        s.rows[h], s.cover[h] = (rows, tag[:len(rows)]), [(c, tag[len(rows) + e]) for e, c in enumerate(cov)]
        diff = [(rows - u[:len(rows)]) % Q, [(c - u[len(rows) + e])[2 * K - 2:] % Q for e, c in enumerate(cov)]]
        return diff, s.tag(h, s.i, h, s.sid, diff)

    @staticmethod
    def mask(u, total):
        last = (total - SUM[:-1].dot(u[:2 * K - 2])) * pow(int(SUM[-1]), -1, Q) % Q
        return EXT.dot(np.append(u[:2 * K - 2], last)) % Q

    def keys(s, j, diff, use):
        """Keys on rows and covers of prover j."""
        seeds, dig, _ = s.st["v"][j]
        u, t = leaves(seeds, len(diff[0]) + len(diff[1]), s.label(j, s.i, use))
        full = list(diff[0]) + [np.append(O([0] * (2 * K - 2)), x) for x in diff[1]]
        return np.array([(dig * (u[r] + full[r]) - t[r]) % Q for r in range(len(full))], object)

    @step("ct", "cm", "hand")
    def toss1(s, ct, cm, hand):
        s.turn(1)
        s.need(own_commitment=cm.get(s.i) == [H("cm", s.sid, s.i, e, r) for e, r in enumerate(s.rnd)], differences_first=set(hand) == set(s.o))
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_differences", s.sid, {j: x[0] for j, x in hand.items()}) if set(hand) == set(s.o) else None
        s.sum, s.cm, s.key = (ct << CUT) + len(s.S) * 2 ** (CUT - 1), cm, {j: s.keys(j, x[0], "rows") for j, x in hand.items()}
        s.view(ct, cm)
        return s.opening(0, 2)

    def opening(s, e, at):
        s.at = at
        return s.rnd[e], {h: s.tag(h, s.i, h, s.dg, e, s.rnd[e]) for h in s.o}

    def total(s, e, rnd, tags):
        if set(rnd) != set(s.S):
            raise Refused("fields")
        if getattr(s.net, "strict", False):
            s.need(own_opening=rnd[s.i] == s.rnd[e])
        s.tags(tags, "echo", s.dg, e, rnd)
        s.need(commitments=all(s.cm[j][e] == H("cm", s.sid, j, e, rnd[j]) for j in s.S))
        s.view(rnd)
        return toss(s.sid, e, rnd)

    @step("rnd", "tags", "late?")
    def project(s, rnd, tags, late=None):
        s.turn(2)
        s.G = gmat(s.total(0, rnd, tags))
        for j, x in (late or {}).items():
            s.key.setdefault(j, s.keys(j, x[0], "rows"))
        g = s.G.astype(float)
        s.need(K2=np.linalg.eigvalsh(g @ g.T)[-1] <= GRAM)
        s.z, s.at = s.y + s.G.dot(s.ph), 3
        return s.z

    @step("z")
    def toss2(s, z):
        s.turn(3)
        s.need(K3=lambda: sum((z - s.z) ** 2) <= len(s.o) * B1)
        s.zsum = z
        s.view(z)
        return s.opening(1, 4)

    def open(s, h, wl, wf, cover, *ctx):
        """Opens the sum with weights wl on the share and wf on fresh places."""
        W = np.concatenate([wl, wf]).reshape(-1, K).dot(ENC.T) % Q
        val, tag = np.concatenate([s.st["f"].reshape(-1, K).dot(ENC.T), s.rows[h][0]]), np.concatenate([s.st["p"][h][1], s.rows[h][1]])
        return ((W * val).sum(0) + cover[0])[:2 * K - 1] % Q, H("tags", ctx, ((W * tag).sum(0) + cover[1]) % Q)

    def columns(s, j, wl, wf, key, R, digest, *ctx):
        s.need(count=len(R) == 2 * K - 1)
        W, (_, dig, lasting) = np.concatenate([wl, wf]).reshape(-1, K).dot(ENC.T) % Q, s.st["v"][j]
        at = EXT.dot(R) if len(R) == 2 * K - 1 else O(horner(R, c) for c in COL)
        ok = digest == H("tags", ctx, (dig * at - (W * np.concatenate([lasting, s.key[j][:len(wf) // K]])).sum(0) - key) % Q)
        if not ok and s.keeps("column test") and s.keeps("mark"):
            s.st["marks"].add(j)
            if s.keeps("write first"):
                s.disk.add(j)
        s.failed |= not ok
        return SUM.dot(R) % Q if len(R) == 2 * K - 1 else sum(horner(R, a) for a in MSG) % Q

    def test(s, e, wl, wf):
        s.w = wl, wf
        out = {h: s.open(h, s.lam * wl % Q, wf, s.cover[h][e], s.dg) for h in s.o}
        return {h: (x, s.tag(h, s.i, h, s.dg, x)) for h, x in out.items()}

    def verify(s, e, hand, target):
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, {j: x[0] for j, x in hand.items()})
        s.failed = False
        got = sum(s.columns(j, weight(s.S, j) * s.w[0] % Q, s.w[1], s.key[j][e - 2], *hand[j][0], s.dg) for j in s.o)
        s.need(column_test=not s.failed)
        return (got + s.toward(s.i, 1, ("cover", e))[0] - target) % Q == 0

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        s.chi = res(M, Q, s.total(1, rnd, tags))
        s.at = 5
        return s.test(0, *early_weights(s.a, s.G, s.chi, s.form))

    @step("hand")
    def multiply(s, hand):
        s.turn(5)
        s.need(order=hand is not None)
        if hand is not None:
            s.need(K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad))))
        hw = res(NS, P, s.fresh())
        hw[s.opened] = 0
        s.ow, s.hw = times(s.ph, s.ph), hw
        pf = ds(s.a, s.sum, s.f) - s.ow + near(s.gauss(SPM, NS), s.ow + np.concatenate([unslot(x) for x in cut(hw)]))
        pf += times(s.sum, s.sum) * (s.i == s.S[0]) + (s.zs(NS, Q, "product", s.dg) if s.uses("pad on products") else 0)
        s.at = 6
        return ((pf * pow(P, -1, Q) % Q << BT) + Q // 2) // Q % 2**BT

    @step("squares", "hidden")
    def program1(s, squares, hidden):
        s.turn(6)
        roots = [next((r for r in range(1, P // 2 + 1) if r * r % P == v), None) for v in squares[:2]]
        s.need(C7=None not in roots)
        s.sq, s.sh, s.inv, s.squares = -s.hw % P, slots(s.ph), [pow(2 * (r or 1), -1, P) for r in roots], squares
        for p, v in hidden.items():
            s.sq[p] += v
        s.view(squares)
        s.at = 7
        return s.share(*formulas(s.inv)[0], 7)

    def share(s, wa, ws, c, rd): return (wa.dot(s.sh) + ws.dot(s.sq) + c * (s.i == s.S[0]) + s.zs(1, P, "prep", rd, s.dg)[0]) % P

    @step("t")
    def program2(s, t):
        s.turn(7)
        s.t = t
        s.view(t)
        s.at = 8
        return s.share(*formulas(s.inv, t)[1], 8)

    @step("t")
    def toss3(s, t):
        s.turn(8)
        s.t2 = t
        s.view(t)
        s.at = "ready"
        return s.opening(2, 9) if s.form == "main" else True

    @step("rnd", "tags")
    def lanes(s, rnd, tags):
        s.turn(9)
        s.di, s.lnw, s.tot = lane_weights(s.total(2, rnd, tags), s.inv, s.squares, s.opened, s.t, s.t2)
        s.need(K5=all(sum(abs(mul(x, np.append(x[0], -x[:0:-1])))) <= BDI for d in s.di for x in cut(d)), K6=all(-HL + ML <= v + const(d, s.ow) < HL - ML for v, d in zip(s.iv, s.di)))
        s.A = lane_matrix(s.a, s.sum, s.di, s.lnw)
        s.c, s.at = (s.A.dot(s.f) + s.lm) % Q, 10
        return (s.c + (s.zs(6, Q, "lanes", s.dg) if s.uses("pad on lanes") else 0)) % Q

    @step("cl")
    def toss4(s, cl):
        s.turn(10)
        ls = cen(cl + lane_public(s.sum, s.di, s.lnw), Q)
        s.need(K7_bound=all(abs(ls) <= (len(s.S) + 1) * HL), K7_class=all((ls[0::2] + RADIX * ls[1::2] - s.tot) % P == 0))
        s.cl = cl
        s.view(cl)
        return s.opening(3, 11)

    @step("rnd", "tags")
    def final(s, rnd, tags):
        s.turn(11)
        s.chi = res(6, Q, s.total(3, rnd, tags))
        s.at = 12
        return s.test(1, s.chi.dot(s.A) % Q, np.concatenate([O([0] * M), s.chi, O([0, 0])]))

    @step("hand")
    def done(s, hand):
        s.turn(12)
        s.need(K8=s.verify(1, hand, s.chi.dot(s.cl - s.c)))
        s.at = "passed"
        return True

    @step("group", "claims")
    def check(s, group, claims):
        """claims lists pairs of weights on slots and a value. The caller's digest vw is the session's digest, and on a strict net it also covers the claims."""
        s.turn("ready")
        s.need(group=group in s.groups)
        s.groups.discard(group)
        s.calls.setdefault(group, len(s.calls))
        s.ck = s.open_calls[group] = group, claims, check_weights(s.a, s.call_view(claims), group, claims, s.uses("claims hashed"), s.uses("beta"))
        out, (Wl, Wf, _, _) = {}, s.ck[2]
        for h in s.o:
            vals = s.rows[h][0][:, :K].dot(np.array([lag(COL[:K], a) for a in MSG], object).T).reshape(-1) % Q
            out[h] = s.claim(h, (Wl.dot(s.f) + Wf.dot(vals)) % Q)
        s.at = "ready"  # calls on other groups may start before this one is answered
        return out

    def claim(s, h, om, fit=None):
        group, claims, (Wl, Wf, _, _) = s.ck
        u, tag = leaves(s.st["p"][h][0], 2, s.label(s.i, h, s.covers(group)))
        cov = [s.mask(u[e], 0) for e in range(2)]
        diff = [(c - u[e])[2 * K - 2:] % Q for e, c in enumerate(cov)]
        xi = second(s, s.i, h, om, diff)
        if fit is not None:  # a cheater that moves the sums of its covers after the hash
            cov = [s.mask(u[e], xi[e].dot(fit) % Q) for e in range(2)]
            diff = [(c - u[e])[2 * K - 2:] % Q for e, c in enumerate(cov)]
        x = [om, diff, [s.open(h, s.lam * xi[e].dot(Wl) % Q, xi[e].dot(Wf) % Q, (cov[e], tag[e]), s.dg) for e in range(2)]]
        return x, s.tag(h, s.i, h, s.dg, (group, claims) if s.uses("tag names the group") else 0, x)

    @step("group", "hand")
    def accept(s, group, hand):
        if group not in s.open_calls:
            raise Refused("fields")
        s.turn("ready")
        s.ck = s.open_calls.pop(group)
        group, claims, (Wl, Wf, Phi, t) = s.ck
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, (group, claims) if s.uses("tag names the group") else 0, {j: x[0] for j, x in hand.items()})
        s.failed, sums = False, True
        for j in s.o:
            om, diff, R = hand[j][0]
            xi, key = second(s, j, s.i, om, diff), s.keys(j, [[], diff], s.covers(group))
            got = [s.columns(j, weight(s.S, j) * xi[e].dot(Wl) % Q, xi[e].dot(Wf) % Q, key[e], *R[e], s.dg) for e in range(2)]
            sums &= all((got[e] - xi[e].dot(om)) % Q == 0 for e in range(2))  # the model sends R whole and tests its sum; the text sends 2k - 2 values and takes the sum as <xi, omega>
        s.need(column_test=not s.failed, sum_of_R=sums)
        own = Wf[:, M:].dot(np.concatenate([s.toward(s.i, 6, "zeta"), s.toward(s.i, 6, "zeta'")]))
        W = cen(sum(hand[j][0][0] for j in s.o) + own + Phi.dot(s.sum - s.ct + s.pad), Q)
        s.need(K9_bound=all(abs(W) <= len(s.o) * BW), K9_class=all((W + Phi.dot(s.ph) - t) % P == 0))
        s.at = "ready"
        return True


def toss(sid, e, rnd): return H("toss", sid, e, sum(int.from_bytes(H("piece", r), "little") for r in rnd.values()) % 2**256)
def gmat(seed): return np.rint(np.random.default_rng(list(seed)).normal(0, S_G, (M, NS))).astype(int).astype(object)
def const(x, y): return sum(mul(u, v)[0] for u, v in zip(cut(x), cut(y)))
def second(s, j, h, om, diff): return res(2 * LANES, Q, "xi", s.dg, s.ck[0], s.ck[1], j, h, om, diff if s.uses("differences hashed") else 0).reshape(2, LANES)


def early_weights(a, G, chi, form):
    A = matrix(lambda x: inner(a, x), RANK * DEG)
    return np.concatenate([-chi.dot(G).dot(A) % Q, O([0] * 3 * DEG)]), np.concatenate([chi, O([0] * (8 if form == "main" else 12))])


def formulas(inv, t=0):
    """Weights on slots and on squares, and a constant, for the two opened values."""
    e = lambda **k: O(k.get("s%d" % i, 0) for i in range(NS))
    h = pow(2, -1, P)
    return (e(s0=inv[0], s1=inv[1], s2=-1), e(), 1), (e(s2=(2 * t - 1) * h, s3=-1), e(s2=h), (t * t - t) * h)


def lane_weights(seed, inv, squares, opened, t, t2):
    di, lnw, tot, back = [], [], [], lambda w: np.concatenate([np.append(x[0], -x[:0:-1]) for x in cut(lin(w))])  # const(back(w) x) = <w, slots(x)>
    for l in range(LANES):
        w, ws = res(len(opened) + 2, P, seed, l), O([0] * NS)
        ws[opened] = w[2:]
        f = formulas(inv, t)
        q = back((ws + w[0] * f[0][1] + w[1] * f[1][1]) % P)
        low = cen(q, RADIX)
        di += [low, (q - low) // RADIX]
        lnw.append(back((w[0] * f[0][0] + w[1] * f[1][0]) % P))
        tot.append((w[2:].dot(O(squares)) + w[0] * (t - f[0][2]) + w[1] * (t2 - f[1][2])) % P)
    return di, lnw, O(tot)


def lane_matrix(a, ct, di, lnw): return matrix(lambda f: O((const(d, ds(a, ct, f)) - (c % 2 == 0) * const(lnw[c // 2], inner(a, f[:RANK * DEG]))) % Q for c, d in enumerate(di)), 5 * DEG)
def lane_public(ct, di, lnw): return O(const(d, times(ct, ct) % Q) + (c % 2 == 0) * const(lnw[c // 2], ct) for c, d in enumerate(di))


def lanes_of(vw, group, claims, hashed=True): return res(LANES * len(claims), P, "lanes", vw, group, claims if hashed else 0).reshape(LANES, -1)


def check_weights(a, vw, group, claims, hashed=True, beta=True):
    chi, b = lanes_of(vw, group, claims, hashed), res(LANES, Q, "beta", vw, group, claims) * beta
    Phi = np.array([lin(sum(x * w for x, (w, _) in zip(row, claims)) % P) for row in chi], object)
    C = np.array([[0, 0, FIELD], [1, 0, 1], [0, 1, 0]], object)  # the root of X^3 - X - FIELD
    beta, Wf = (b[0] * np.eye(3, dtype=object).astype(int) + b[1] * C + b[2] * C.dot(C)) % Q, np.zeros((LANES, M + 12), object)
    Wf[:, M + 3 * group:M + 3 * group + 3], Wf[:, M + 6 + 3 * group:M + 9 + 3 * group] = np.eye(3, dtype=int), beta
    Wl = np.concatenate([-Phi.dot(matrix(lambda x: inner(a, x), RANK * DEG)) % Q, np.zeros((LANES, 3 * DEG), object)], 1)
    return Wl, Wf, Phi, chi.dot(O(t for _, t in claims)) % P


FIELD = 5
