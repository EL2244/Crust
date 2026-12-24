"""What copies, known sources and one fault show in Frazil for large groups (security/randomness-seeds.md, proofs/frazil-large.md).

Run:  python3 randomness-frazil-large.py   (about four minutes)

It runs on the toy of that form, variants/tables_large_toy.py. Part 1 adds the places that keep u in a batch and Gamma in key generation, on points, masks and pads.
Part 2 copies marks after the pass, knows own keys, or flips one bit in memory. A copy is a second run of one party on its old state. Each kind of play has a control, and each key is
compared with the true one. The engine does not run: wires are dealt as points, a false slice moves a point, and drafts of masks and covers are drawn. The plays on known noise
run on values. Each list counts as approved. As in the toy, most kits are picked so that their coins give the verdict that a play needs.
"""
import re
import sys
from itertools import combinations
from pathlib import Path

from numba import njit

TOY = Path(__file__).resolve().parent.parent / "variants"
sys.path.insert(0, str(TOY))
exec((TOY / "tables_large_toy.py").read_text().split('print("1. Signatures')[0])
N17 = U(2 ** 17 - 1)
IDX = (np.arange(256)[None, :] + np.arange(256)[:, None])      # (x s*)_k is the sum of +- x_(m+k) s_m
SGN, IDX = np.where(IDX < 256, 1, -1).astype(I).astype(U), IDX % 256


class Batch:
    """The nonces of one batch, one for each slot, and the messages for u. 'bind' puts a digest of a party's slices into the chain."""

    def __init__(b, g, ks, bind=False):
        b.g, b.ks, b.bind, b.rows, b.name = g, ks, bind, -(-1280 // g.L), g.rng.bytes(16)
        b.xs = [CON.nonce(g.rng) for _ in range(g.k)]
        b.px = g.deal(np.array([np.r_[g.lane(x[:1280] % 2 ** 17), g.lane(2 * x[1280:] % 2 ** 17)] for x in b.xs]), 17)
        b.mask = g.rng.integers(0, 2 ** 17, (g.M, g.k, 256)).astype(U)      # each sender's weighted draft of the masks
        b.wr, b.seen = g.over(list(range(g.M)), True), [H(b.px[j]) for j in range(g.M)]

    def factors(b, j, slot, x):
        """For each place and each coordinate t of a point of the key: out(L x(j) e_t) in the lane of the place."""
        g, y = b.g, b.g.by(b.wr[slot, j], x)
        z = np.array([g.by(e, y) @ g.R.OUT for e in np.eye(g.R.w, dtype=U)])
        return np.concatenate([z[:, :b.rows].reshape(g.R.w, -1)[:, :1280], z[:, b.rows:].reshape(g.R.w, -1)[:, :1536]], 1).reshape(g.R.w, 11, 256)

    def send(b, j, slot, shift=None):
        g, x = b.g, b.px[j] if shift is None else (b.px[j] + shift) & N17
        v, s = b.factors(j, slot, x), b.ks[j].reshape(11, 256, g.R.w)
        t = sum((v[a, l][IDX] * SGN) @ np.ascontiguousarray(s[l, :, a]) for a in range(g.R.w) for l in range(11))
        d = H("chain", b.name, *([H(x) if i == j else b.seen[i] for i in range(g.M)] if b.bind else []))
        pad = sum(np.frombuffer(H(g.pair[j, l], "u", d, slot, size=2048), U) * U(1 if j < l else 2 ** 64 - 1) for l in range(g.M) if l != j)
        return (t - b.mask[j, slot] + pad) & N17

    def place(b, l):
        """Wire and lane of coefficient 0 of polynomial l."""
        i = 256 * (l if l < 5 else l - 5)
        return i // b.g.L + b.rows * (l >= 5), i % b.g.L


def keyed(g): return g.deal(np.array([g.plain(g.K.s % 2 ** 17)] * g.k), 17)
def split_point(g, known, j):
    """On equal slots a point of j is a known part plus lam times the value. Gives v and the inverse of the unit u in lam = 2^v u, and the weights of the known points."""
    w = weights(np.r_[g.sl, g.pt[known]], g.pt[[j]], g.R.taps)[0]
    lam = w[:g.k].sum(0)
    v = next((i for i in range(64) if (lam >> U(i) & U(1)).any()), 64)
    return v, inv(lam >> U(min(v, 63)), g.R.taps), w[g.k:]
def unstar(d): return np.r_[d[:1], -d[:0:-1]]      # from (s*)_k back to s
def fill(g, cheats, j): return cheats + [c for c in range(g.M) if c not in cheats and c != j][:g.f - len(cheats)]


@njit(cache=False)
def solve_q(m, v):
    """x with m x = v modulo q, and whether m is invertible."""
    a, n = np.concatenate((m, v), 1) % 8380417, len(m)
    for i in range(n):
        p = i
        while p < n and a[p, i] == 0: p += 1
        if p == n: return a[:, n:], False
        row = a[p].copy(); a[p] = a[i]
        r, e, x = 1, 8380415, row[i]
        while e:
            r, x, e = r * x % 8380417 if e & 1 else r, x * x % 8380417, e >> 1
        a[i] = row * r % 8380417
        for t in range(n):
            c = a[t, i]
            if t != i and c:
                for u in range(i, a.shape[1]): a[t, u] = (a[t, u] - c * a[i, u]) % 8380417
    return a[:, n:], True


def rows_of_A(g, at): return (g.K.A.low[at].astype(I) + (g.K.A.high[at].astype(I) << 11)) % q


def one_copy(g, j, cheats, bind=False, read=(0, 1, 2, 3, 4)):
    """One batch and one resumption, on false slices for one wire of each polynomial in 'read'. Base 9 holds five polynomials in the nonce of the first slot.
    If 4, 8 or 16 divides lam it holds four. Then the last shift lies in the kernel of out at this slot, and shows in another."""
    ks, (v, undo, w), R = keyed(g), split_point(g, fill(g, cheats, j), j), g.R
    each = sum(9 ** n << v <= 2 ** 17 for n in range(1, 6))
    if each < 4: return False
    part, b = apply(w[None, :len(cheats)], np.ascontiguousarray(ks[cheats]), R.taps)[0].reshape(11, 256, -1), Batch(g, ks, bind)
    shift, back, unit = np.zeros_like(b.px[j]), mul(inv(b.wr[0, j], R.taps), undo, R.taps), inv(undo, R.taps)
    for i, l in enumerate(read[:each]):
        row, lane = b.place(l)
        shift[row] += mul(R.IN[lane] * U(9 ** i), back, R.taps)
    poly = lambda x, l: sum(x[a, l] * unit[a] for a in range(R.w))      # the factor of polynomial l of the key, over 2^v
    for slot, e in ((s, e) for s in range(1, g.k) for e in np.eye(R.w, dtype=U)) if each == 4 else ():
        z = np.zeros_like(shift); z[b.place(read[4])[0] + 1] = mul(e - (e @ R.OUT) @ R.IN, back, R.taps)
        if int(poly(b.factors(j, slot, z), read[4]).sum()) & 1: shift += z; break
    def gap(s):
        x = b.factors(j, s, shift)
        return x, ((b.send(j, s, shift) - b.send(j, s) - sum((x[a, l][IDX] * SGN) @ np.ascontiguousarray(part[l, :, a]) for a in range(R.w) for l in range(11))) & N17) >> U(v)
    y = unstar(centre(gap(0)[1].astype(I), 2 ** (17 - v))) + 4 * (9 ** each - 1) // 8
    got = {l: y // 9 ** i % 9 - 4 for i, l in enumerate(read[:each])}
    if each == 4:
        x, y = gap(slot)
        y = lift((poly(x, read[4])[IDX] * SGN) & N17, (y - sum((poly(x, l)[IDX] * SGN) @ got[l].astype(U) for l in read[:4])) & N17)
        got[read[4]] = centre((y % U(2 ** (17 - v))).astype(I), 2 ** (17 - v))
    if 4 not in got:      # the first polynomial of t gives the missing polynomial of s_1 from one of s_2
        A, rest = rows_of_A(g, slice(256)), np.concatenate([got[l] for l in range(4)])
        got[4] = centre(solve_q(A[:, 1024:].copy(), ((g.K.t[:256] - got[5] - A[:, :1024] @ rest) % q)[:, None])[0][:, 0], q)
    return bool((np.concatenate([got[l] for l in range(5)]) == g.K.s[:1280]).all())


def points(g, ks, j):
    """With no cheater a copy shows its own points of s_1, one coordinate of one polynomial for each batch."""
    got, used = np.zeros((5, 256, g.R.w), U), 0
    for l in range(5):
        eq, val = [], []
        for t in range(g.R.w):
            b = Batch(g, ks)
            shift = np.zeros_like(b.px[j])
            shift[b.place(l)[0] + 1] = mul(np.eye(g.R.w, dtype=U)[t], inv(b.wr[0, j], g.R.taps), g.R.taps)      # a wire inside polynomial l
            v = b.factors(j, 0, shift)[:, l]
            eq.append(np.concatenate([(v[a][IDX] * SGN) for a in range(g.R.w)], 1)); val.append(b.send(j, 0, shift) - b.send(j, 0)); used += 1
        got[l] = lift(np.concatenate(eq) & N17, np.concatenate(val) & N17).reshape(g.R.w, 256).T
    return got.reshape(1280, -1), used


def lift(m, v):
    """x with m x = v modulo 2^17, for m invertible modulo 2."""
    r = solve2((m & U(1)).astype(B8), np.eye(len(m), dtype=B8)).astype(float)
    x, m = np.zeros(len(m), U), m.astype(U)
    for i in range(17):
        bit = (((v - m @ x) & N17) >> U(i)) & U(1)
        x += (np.rint(r @ bit.astype(float)).astype(U) & U(1)) << U(i)
    return x


print("1. Before the message: 25 holders, eight corrupt, five slots")
g = small(1); ks = keyed(g); b = Batch(g, ks)
total = (sum(b.send(j, 0) for j in range(g.M)) + b.mask[:, 0].sum(0)) & N17
check("the 25 true messages sum to u less the mask", (total == (g.K.u(b.xs[0]) % 2 ** 17).astype(U)).all())
runs = lambda **kw: [one_copy(small(20 + i), 9 + 5 * i, kw.get("cheats", C), kw.get("bind", False)) for i in range(3)]
x = runs(), runs(cheats=C[:7]), runs(bind=True)
check("one copy on false slices gives s_1 after one resumption: %d of 3; beside seven cheaters %d; with slices in the digest %d" % tuple(sum(bool(v) for v in y) for y in x), all(x[0]) and not any(x[1] + x[2]))
n = [sum(one_copy(small(24 + i), 9 + 5 * i, c, read=(0, 1, 2, 3, 5)) for i in range(3)) for c in (C, C[:7])]
check("the same if the copy takes no slice on the last polynomial of x_1, from one polynomial of s_2 and t: %d of 3; beside seven cheaters %d" % tuple(n), n == [3, 0])
big = Group(50, 16, 34, 8, 4, 9, 25, 36, 13, 2)
check("the same among 50 with 16 corrupt and nine slots: %s" % (y := one_copy(big, 30, list(range(1, 17)))), y)
rng, sets = np.random.default_rng(5), {}
for _ in range(20000):
    p = rng.permutation(25).tolist()
    sets.setdefault(split_point(g, p[:8], p[8])[0], []).append(p[:9])
print("   of 20,000 random sets of eight cheaters and one copy among 25, lam is a unit on %.3f, and 2, 4 or 8 times a unit on %d, %d and %d; the move bears 2^4, and the largest is 2^%d" % (
    len(sets[0]) / 20000, *(len(sets.get(v, ())) for v in (1, 2, 3)), max(sets)))
n = [sum(one_copy(small(27 + i), p[8], p[:8]) for i, p in enumerate(sets[v][:3])) for v in (1, 2, 3)]
check("the same on sets where lam is twice a unit, in one nonce: %d of 3; four times a unit, in two nonces of one batch: %d of 3; eight times: %d of 1" % tuple(n), n == [3, 3, 1] and max(sets) <= 4)
g = Group(9, 2, 6, 5, 3, 2, 4, 5, 12, 31); ks = keyed(g)
got = {j: points(g, ks, j) for j in range(9)}


def joined(known, j, n=2):
    v, undo, w = split_point(g, list(known), j)
    x = g.by(undo, got[j][0] - apply(w[None, :n], np.array([got[l][0] for l in known[:n]]), g.R.taps)[0]) & N17
    return bool((centre(x[:, 0].astype(I) >> v, 2 ** (17 - v)) == g.K.s[:1280]).all())


trios = list(combinations(range(9), 3))
n = [sum(joined(x[:2], x[2], k) for x in trios) for k in (2, 1)]
check("no cheater, nine holders, f = 2: three copies, on %d batches of their own each, give s_1 on %d of %d sets; two give it on %d" % (got[0][1], n[0], len(trios), n[1]), n == [len(trios), 0])


def gamma(g, j, cheats, bind=False, single=False):
    """Key generation keeps Gamma from wires over 64 bits, with equal slots, or single in the form with a link. One resumption, with false slices at two places of each polynomial of s_1."""
    R, ks = g.R, g.deal(np.array([g.plain(g.K.s)] * (1 if single else g.k)), 64)
    L, e = g.over(list(range(g.M)), True, True)[0, j], np.eye(R.w, dtype=U)
    T = np.array([[mul(L, mul(a, b, R.taps), R.taps) @ R.OUT[:, 0] for b in e] for a in e])
    star = lambda x, y: sum(T[a, b] * U(12 if l >= 5 else 1) * ((x[l, :, a][IDX[:128]] * SGN[:128]) @ np.ascontiguousarray(y[l, :, b])) for l in range(11) for a in range(R.w) for b in range(R.w))
    send = lambda x: star(x, x) + np.frombuffer(H("pads and mask", x if bind else 0, size=1024), U)
    if single: w = weights(np.r_[g.sl[:1], g.pt[fill(g, cheats, j)]], g.pt[[j]], R.taps)[0]; v, undo, w = 0, inv(w[0], R.taps), w[1:]
    else: v, undo, w = split_point(g, fill(g, cheats, j), j)
    if v > 23: return False      # ten digits in base 17 fill 41 bits
    p, d = ks[j].reshape(11, 256, R.w), np.zeros((11, 256, R.w), U)
    for i in range(10): d[i // 2, 128 * (i % 2)] = mul(inv(L, R.taps), undo, R.taps) * U(17 ** i)
    part = apply(w[None, :len(cheats)], np.ascontiguousarray(ks[cheats]), R.taps)[0].reshape(11, 256, R.w)
    y = [((int(x) >> v) + 8 * (17 ** 10 - 1) // 16) % 2 ** (64 - v) for x in send(p + d) - send(p) - star(d, part) - star(part, d) - star(d, d)]
    sg, out = SGN[:128].astype(I), []
    for l in range(5):
        m, x = np.zeros((2, 128, 256)), [[x // 17 ** (2 * l + i) % 17 - 8 for x in y] for i in range(2)]
        for n, i in enumerate((0, 128)):
            for k in range(128):
                m[n, k, IDX[k, i]] += sg[k, i]; m[n, k, (i - k) % 256] += sg[k, (i - k) % 256]
        out.append(np.rint(np.linalg.lstsq(m.reshape(-1, 256), np.ravel(x), rcond=None)[0]))
    return bool((np.concatenate(out) == g.K.s[:1280]).all())


for single in (False, True):
    n = [sum(gamma(small(40 + i), 9 + 5 * i, c, bind, single) for i in range(3)) for c, bind in ((C, False), (C[:7], False), (C, True))]
    check("key generation, %s: one copy on false slices gives s_1 after one resumption: %d of 3; beside seven cheaters %d; with slices in the digest %d" % (("equal slots", "single wires")[single], *n), n == [3, 0, 0])
n = [sum(gamma(small(43 + i), p[8], p[:8]) for i, p in enumerate(sets[v][:3])) for v in (1, 2, 3)]
check("the same on equal slots where lam is 2, 4 and 8 times a unit: %d of 3, %d of 3 and %d of 1" % tuple(n), n == [3, 3, 1])


def squares(g, j, cheats, m=13, seal=False):
    """A lift modulo 2^m: the square goes less a draft of a cover, with no pad. One false slice shows the point, and a search over the 15 bits of the wire ends."""
    R, top, half = g.R, U(2 ** m - 1), U(2 ** (m - 1) - 1)
    v = g.rng.integers(0, 2 ** m, (g.k, g.L)).astype(U)
    p, cover, d = g.deal((v @ R.IN)[:, None], 17)[:, 0], g.rnd((), 17), g.plain(1)
    send = lambda x: (mul(x, x, R.taps) + x - cover + (np.frombuffer(H("seal", x, size=8 * R.w), U) if seal else U(0))) & top
    point = ((send(p[j] + d) - send(p[j]) - U(2) * d) & top) >> U(1)
    w = weights(np.r_[g.sl, g.pt[fill(g, cheats, j)]], g.pt[[j]], R.taps)[0]
    root = np.where(v & U(1), -U(1) - v, v)      # the even root of y^2 + y, which the opened square gives
    term = lambda x: np.array([mul(w[s], R.IN[b] * x[s, b], R.taps) for s in range(g.k) for b in range(g.L)])
    bits = (np.arange(2 ** (g.k * g.L))[:, None] >> np.arange(g.k * g.L) & 1).astype(U)
    rest = point - apply(w[None, g.k:g.k + len(cheats)], np.ascontiguousarray(p[cheats][:, None]), R.taps)[0, 0] - term(root).sum(0)
    fits = np.flatnonzero(~((bits @ term(-U(1) - U(2) * root) - rest) & half).any(1))
    return len(fits) == 1 and (bits[fits[0]] == (v & U(1)).ravel()).all()


n = [sum(bool(squares(small(60 + i % 3), 9 + i, c, 13, seal)) for i in range(12)) for c, seal in ((C, False), (C[:7], False), (C, True))]
check("the square of a lift modulo 2^13: one resumption shows all 15 bits of a wire: %d of 12; beside seven cheaters %d; under a seal %d" % tuple(n), n[0] >= 11 and n[1:] == [0, 0])


def known_noise(g, hidden, n=4):
    """n responses less the noise of all members of a panel of 13 but 'hidden': what is left, modulo the step, is c s_1 plus roundings."""
    num, den, f = 0, 0, lambda x: np.fft.fft(x.reshape(-1, 256) * TW)
    for _ in range(n):
        c = np.zeros(256, I); c[g.rng.permutation(256)[:49]] = 1 - 2 * g.rng.integers(0, 2, 49)
        x, a, e = CON.nonce(g.rng)[:1280], g.rng.integers(0, 2 ** 17, (13, 1280)), g.rng.normal(0, g.V[0] ** .5, (13, 1280))
        a[0] = (CON.k1 * x - a[1:].sum(0)) % 2 ** 17
        z = centre((np.rint(q * a / 2 ** 17 + e).astype(I).sum(0) + times(c, g.K.s[:1280])) % q, q)
        r = (z - e[hidden:].sum(0) + q / 2) % q - q / 2
        r -= CON.d1 * np.rint(r / CON.d1)
        num, den = num + f(r) * f(c).conj(), den + abs(f(c)) ** 2
    return bool((np.rint((np.fft.ifft(num / den) * TW.conj()).real).ravel() == g.K.s[:1280]).all())


n = [sum(known_noise(small(50 + i), h) for i in range(3)) for h in (0, 1)]
check("all own keys and bytes of Commit known: four responses give s_1: %d of 3; with one noise hidden %d" % tuple(n), n == [3, 0])

print("2. After the pass, with signers 1 to 8 corrupt")


def again(g, copies, S, cheats=C, mimic=None, keys=False, **adv):
    """A list that passes among 0 to 16. Then the copies hold its attempt as free, and a second list names it.
    The coordinator may speak for a signer that refuses. The play grants it the points of this signer, and its keys only in a control."""
    for _ in range(9):
        x = g.run(b"%d" % next(IDS), None, [(g.attempt(), g.kit("p"))], dict(cheats=cheats))
        if x.z: break
    a, k = x.pos[0]
    for j in copies:
        g.mark[j][a.id] = g.mark[j][k.id] = "free"
    if mimic is not None:
        g.mark[mimic][a.id], adv["coin"] = "free", lambda v: [x.coin] * g.T
        g.pair.update({(mimic, l): g.rng.bytes(32) for l in range(g.M) if l not in cheats and not keys})
    mu = message_representative(g.K.pk, b"second")
    while True:      # the coin has shown, so the coordinator names a kit on which Pick gives a challenge
        k = g.kit("p")
        if g.pick(Box(pos=[(a, k)], mu=mu, d1=H("list", S, mu, a.coin.name, H(a.name, a.w, k.name))), x.coin, 0): break
    y = g.run(b"second", S, [(a, k)], dict(adv, cheats=cheats))
    return key_from(g, x.z.get(0), y.z.get(0))


S25 = sorted(C + [16] + list(range(17, 25)))
n = [sum(bool(again(small(100 + i), c, S25)) for i in range(3)) for c in ([16], [])]
check("17 of 25: one copy in the meet of two signer sets gives s_1 from two releases: %d of 3; with no copy %d" % tuple(n), n == [3, 0])
n = [sum(bool(again(small(110 + i), [0] + list(range(9, 16)), list(range(17)), mimic=x, keys=k)) for i in range(3)) for x, k in ((None, False), (16, False), (16, True))]
check("the same signer set, all honest signers but one copied: %d of 3; if the coordinator speaks for the last one %d, and with its keys %d" % tuple(n), n == [0, 0, 3])
g24 = lambda i: Group(24, 8, 17, 5, 3, 4, 13, 19, 12, i, (), 0, 1 + i % 3)
S24 = sorted(C + [15, 16] + list(range(17, 24)))
n = [sum(bool(again(g24(120 + i), c, S24)) for i in range(3)) for c in ([15, 16], [16])]
check("17 of 24, where 2T - M = f + 2: two copies %d of 3, one copy %d" % tuple(n), n == [3, 0])
n = sum(bool(again(small(130 + i), range(25), list(range(17)), cheats=[])) for i in range(3))
check("all hit and none corrupt: %d of 3" % n, n == 3)


def after_list(g):
    """All honest signers are copied after List. The same list runs again on a false coin, once on its own sums and once on the keys that showed."""
    pos, got, out = [(g.attempt(), g.kit("p"))], {}, False
    x = g.run(b"m", None, pos, dict(cheats=C, wraps=lambda v, log: got.setdefault("wraps", v)))
    if not x.z: return None
    for old in ({}, dict(wraps=lambda v, log: got["wraps"], locks=lambda v, log, lab: x.lock)):
        g.mark = [dict.fromkeys(m, "free") for m in g.mark]
        y = g.run(b"m", None, pos, dict(old, coin=flip, cheats=C))
        if y.stage == 2: return None      # Pick gave none
        out |= bool(key_from(g, x.z.get(0), y.z.get(0)))
    return out


part = Group.part
for what, rule, digest in (("under all rules", (), True), ("with no blind on the coin", ("coin",), True), ("with keys that do not read the digest", (), False)):
    Group.part = part if digest else lambda s, use, d, i, l, j: part(s, use, b"", i, l, j)
    r, i = [], 0
    while len(r) < 3 and i < 30:
        i += 1
        v = after_list(small(140 + i, *rule))
        if v is not None: r.append(v)
    check("all honest signers copied after List, on a false coin, %s: s_1 from a second response in %d of %d" % (what, sum(r), len(r)), r == [bool(rule) or not digest] * 3)
Group.part = part


def known_locks(g, n):
    """The own keys of n honest signers are known. Their points, those of the cheaters and the empty slots fix a refused response."""
    while True:
        x = move(g, "r")
        if x.stage == 3 and not truth(g, x): break
    who, size, a, c = C + HON[:n], g.B * g.T, x.pos[0][0], x.st[0].picks[0][3]
    Z = [(x.open["0"][j][size:size + 5120 // g.kz].view(np.int32) - qstream(g.key("lock", x.st[j].d, 0, j, x.S).tobytes(), ("lock", x.st[j].d, 0, j), 1280 // g.kz)) % q for j in who]
    w = qweights([g.qp[j] for j in who] + g.qs[g.kz:], g.qs[:g.kz])[:, :len(who)]
    return not x.z and (centre((w @ np.array(Z) % q).T.ravel() + a.e, q) == centre(a.Y[:1280] + times(c, g.K.s[:1280]), q)).all()


n = [sum(bool(known_locks(small(150 + i), k)) for i in range(3)) for k in (4, 3)]
check("known own keys at four honest signers open a refused response: %d of 3; at three %d" % tuple(n), n == [3, 0])


def one_key(g, cheats, known=True, j=None):
    """The own key of holder j is known, by default the last. After each release among the first T others a second list names its items at j alone. With f + 1 lower numbers in this list j is no keeper."""
    j, at, rows, values = g.M - 1 if j is None else j, np.arange(256), [], []
    others = [l for l in range(g.M) if l != j][:g.T]
    S, w = sorted(others[:-1] + [j]), qweights(g.qs + [g.qp[l] for l in cheats], [g.qp[j]])[0]
    while len(rows) < g.kz:
        x = g.run(b"%d" % next(IDS), others, [(g.attempt(), g.kit())], dict(cheats=cheats))
        if not x.z: continue
        st = g.step1(j, S, b"%d" % next(IDS), x.pos, x.pos[0][0].coin)
        star = next(c for c in (raw(g.B, "coin", i) for i in count()) if g.pick(st, c, 0))      # Pick is public
        g.step2(st, star)
        body, label = g.step3(st, [0], 1), ("lock", st.d, 0, j)
        if body is None: return False      # a keeper sends no Release
        body = body[0]
        lock = g.key(*label, S) if known else raw(g.B, "another key", st.d)
        two = body[g.B * g.T:].view(np.int32) - qstream(lock.tobytes(), label, 1280 // g.kz)
        one = (qweights([g.qp[l] for l in x.S], [g.qp[j]])[0][:, None] * np.array([x.Z[l] for l in x.S]) % q).sum(0)
        ours = (g.number(*x.pos[0], *st.picks[0][3:])[2][cheats] - np.array([x.Z[l] for l in cheats])) % q
        d = st.picks[0][3] - x.z[0][1]
        m = d[(at[:, None] - at) % 256] * np.where(at[:, None] >= at, 1, -1)
        rows.append((m.reshape(-1, g.kz, 256) * w[:g.kz, None]).sum(1))
        values.append((two - one - (w[g.k:, None] * ours % q).sum(0)).reshape(5, -1).T)
        g.known = {}
    s, good = solve_q(np.concatenate(rows), np.concatenate(values))
    return good and bool((centre(s.T.ravel(), q) == g.K.s[:1280]).all())


g26 = lambda i: Group(26, 8, 18, 5, 3, 5, 13, 19, 12, i, (), 0, 1 + i % 3)
n = [sum(one_key(make(160 + i), C, known) for i in range(3)) for make, known in ((small, True), (g26, True), (small, False))]
check("one known own key outside the signer set gives s_1 after four releases: %d of 3 at 17 of 25, %d of 3 at 18 of 26, where 2T - M = f + 2; with the key unknown %d" % tuple(n), n == [3, 3, 0])
n = [sum(one_key(small(163 + j), c, True, j) for j in x) for x, c in (((9, 12, 16), C), (range(9), HON))]
check("the same at holders 9, 12 and 16: %d of 3; at holders 0 to 8, who keep in each signer set, %d of 9" % tuple(n), n == [3, 0])
y = one_key(big, list(range(1, 17))), one_key(Group(100, 33, 67, 8, 4, 17, 50, 70, 13, 3), list(range(1, 34)))
check("the same at 34 of 50 with 16 corrupt, after eight releases: %s; at 67 of 100 with 33, after 16: %s" % y, all(y))


def fault(g, j, n=30):
    """Bit 3 flips in the point of Gamma_0 at the honest signer j. With no flip the polynomial goes through f honest points and a value that is lower by 36 cells. The wraps open on the true coin, and the cheaters bend their points and MACs through f + 1 honest points.
    A first list shows the fault, which moves D by an amount that the set of signers fixes, and the coordinator picks a set that lowers D by 32 to 40 cells. Kits are taken as they come.
    Gives the lists on which the honest keeper went on under a false D, the refused responses that opened, all refusals and all lists."""
    if j is not None: g.pgam[j, 0, 0] ^= U(1 << 3)
    def one(hon, use):
        S, keeper = sorted(C + hon), min(hon)
        def bend(log):
            x = g.through(np.array([log.pts[l] for l in use]), use, C)
            if j is not None: return x
            w = weights(np.r_[g.pt[use[:-1]], g.sl[:1]], np.r_[g.pt[C], g.sl[:1]], g.R.taps)
            return apply(w, np.array([log.pts[l] for l in use[:-1]] + [x[-1] - g.R.one * U(36 << 57)]), g.R.taps)
        def hand(v, who, D, macs, log):
            if who != keeper: return v
            total = xor([macs[l][S.index(who)] for l in hon if l != who] + [g.mac(l, who, log.st[who].d, x) for l, x in zip(C, bend(log))])
            return C, bend(log)[:-1], total      # the points of the other keepers
        while True:
            a, k = g.attempt(), g.kit()
            x = g.run(b"%d" % next(IDS), S, [(a, k)], dict(cheats=C, hand=hand, D=lambda v, log: [[int(bend(log)[-1, 0] @ g.R.tr)]] * g.T))
            if x.stage == 3: break
        c, w = x.st[keeper].picks[0][3:]
        D, ours = (2 ** 47 * int(c @ a.u) + G64 * int(w @ g.K.gam) + k.rho) % 2 ** 64, [x.st[l].pts for l in C]
        g.known = {}
        return x, ours, (x.true[keeper] and int(bend(x)[-1, 0] @ g.R.tr) != D, bool(x.z) and not k.b[first(D)], not k.b[first(D)], 1)
    hon = [0] + list(range(9, g.T))
    x, ours, _ = one(hon, hon[:g.f + 1])
    off = {l: x.pts[l][0] - y[0] for l, y in zip(hon[1:], g.through(np.array(ours + [x.pts[0]]), C + [0], hon[1:]))}
    use, ill = hon[:g.f + 1], next((l for l, e in off.items() if e.any()), None)
    while ill is not None:
        hon = sorted([ill] + g.rng.permutation([l for l in range(g.M) if l not in C and l != ill])[:g.T - g.f - 1].tolist())
        use = hon[:1] + sorted(hon[1:], key=lambda l: l != ill)[:g.f]
        if 88 <= int(mul(g.over(use, True, True)[0, use.index(ill)], off[ill], g.R.taps) @ g.R.tr) >> 57 < 96: break
    return np.sum([one(hon, use)[2] for _ in range(n)], 0)


n = [sum(fault(make(170 + i), j) for i in range(3)) for make, j in ((small, 12), (small, None), (g26, 12))]
check("one flipped bit in an honest point of Gamma_0, at 17 of 25 on three keys: the honest keeper goes on under a false D in %d of %d lists, and %d of %d refused responses open; with no flip, on a D that is lower by 36 cells, %d and %d of %d; at 18 of 26 %d and %d of %d" % (
    n[0][0], n[0][3], n[0][1], n[0][2], *n[1][:3], *n[2][:3]), n[0][0] == n[0][3] and 2 * n[0][1] > n[0][2] and not any(n[1][:2]) and not any(n[2][:2]))

print("3. Seals on all rounds of a batch and digests of slices: kB more per later signature, sent; received whole; received by a Merkle path")
ROWS, src, out = ((25, (30, 255), (97, 101)), (50, (36, 288), (76, 79)), (100, (68, 272), (57, 59)), (200, (70, 280), (58, 59))), (TOY / "tables_large_costs.py").read_text(), (TOY / "tables_large_costs.out").read_text()
stands = lambda M, size, sent: bool(re.search(r"\(%d, [\d, ]+\([\d, ]+\), \(%d, %d\)\)" % (M, *size), src)) and all(" | %d (" % x in next(l for l in out.splitlines() if " of %d, GF" % M in l) for x in sent)
check("batch sizes and plain bytes are those of the cost model, and a changed size is not; a batch of kits is taken at 26 rounds", all(stands(*r) for r in ROWS) and not stands(25, (31, 255), (97, 101)))
for M, size, sent in ROWS:
    out = []
    for rounds, plain in zip((76, 29), sent):
        r = 1.78 * (rounds / size[0] + 26 / size[1])
        out.append("%.1f (%.0f%%); %.1f; %.1f" % (32 * (M - 1) * r / 1e3, 3.2 * (M - 1) * r / plain, (48 * M + 32) * r / 1e3, (48 * (ceil(log2(M)) + 1) + 32) * r / 1e3))
    print("   %d holders: %s, on short circuits %s" % (M, *out))


def test_off(g, cut, n):
    """Nobody is corrupt and every attempt is released. A response and its commitment show c s_2 under the nonce and the noise of 19 holders, here with both cut by a factor."""
    num, den, f = 0, 0, lambda x: np.fft.fft(x.reshape(-1, 256) * TW)
    for _ in range(n):
        c = np.zeros(256, I); c[g.rng.permutation(256)[:49]] = 1 - 2 * g.rng.integers(0, 2, 49)
        r = times(c, g.K.s[1280:]) + CON.d2 / cut * (CON.tab[1].draw(g.rng, 1536) + g.rng.normal(0, (1.7 * 19 / 11) ** .5, 1536))
        num, den = num + f(r) * f(c).conj(), den + abs(f(c)) ** 2
    s = (np.fft.ifft(num / den) * TW.conj()).real.ravel()
    sure = np.argsort(abs(s - np.rint(s)))[:1280]      # the surest 1,280 places of s_2 give s_1 from t
    x, good = solve_q(rows_of_A(g, sure), ((g.K.t - np.rint(s).astype(I))[sure] % q)[:, None])
    return (s - g.K.s[1280:]).std(), good and bool((centre(x[:, 0], q) == g.K.s[:1280]).all())


need = (8 + 1.7 * 19 / 11) * CON.d2 ** 2 / (49 * 0.15 ** 2)
print("4. Releases until least squares give s_2, if the test is off, at a deviation of 0.15 for a coefficient: 2^%.1f, which scales with the square of the width" % log2(need))
for cut in (256, 512):
    x, y = test_off(small(180), cut, int(need / cut ** 2)), test_off(small(180), cut, int(need / cut ** 2 / 8))
    check("widths cut by %d: %d releases leave the deviation %.2f and give s_1: %s; an eighth of them leave %.2f and give it: %s" % (cut, need / cut ** 2, *x, *y), abs(x[0] - 0.15) < 0.015 and x[1] and not y[1])
sys.exit(1 if bad else 0)
