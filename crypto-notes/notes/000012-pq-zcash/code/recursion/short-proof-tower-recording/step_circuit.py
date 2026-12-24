# One step of the recording table, built from gates and counted: the bucket update, the cell step S O S, the cipher's
# step in the mode G, and the last reading.
# Gates act on one or two wires, or are Toffoli or Fredkin gates, and each counts one. Names: lam = lambda, lp =
# lambda', th = theta.
import random, itertools
import numpy as np
from math import ceil, log2
from table_counts import ROWS, sh


class C:  # reversible circuit on basis states
    def __init__(s):
        s.b = []
        s.n = 0
        s.log = None

    def new(s, k):
        i = len(s.b)
        s.b += [0] * k
        return list(range(i, i + k))

    def g(s, op, *a):
        s.n += 1
        b = s.b
        if s.log is not None:
            s.log.append((op, a))
        if op == 'x':
            b[a[0]] ^= 1
        elif op == 'cx':
            b[a[1]] ^= b[a[0]]
        elif op == 'aff':
            b[a[1]] ^= (b[a[0]] & a[2]) ^ a[3]  # two wires: target ^= u * control + w
        elif op == 'ccx':
            b[a[2]] ^= b[a[0]] & b[a[1]]
        elif op == 'csw':
            if b[a[0]]:
                b[a[1]], b[a[2]] = b[a[2]], b[a[1]]

    def rec(s, f):
        old = s.log
        s.log = []
        f()
        l = s.log
        s.log = old
        return l

    def undo(s, l):
        for op, a in reversed(l):
            s.g(op, *a)


def setb(c, w, v):
    for j, i in enumerate(w):
        c.b[i] = (v >> j) & 1


getb = lambda c, w: sum(c.b[i] << j for j, i in enumerate(w))


# 1. The bucket update. A slot is [full, key (stored negated), in H, input, value]; cell() acts on (full, in H, value)
#    of the spare slot ex.
def bucket(c, B, K, lam, lp, slots, ex, key, x, anc, cell):
    lt, cand, cf, f, ch, cy = anc

    def cmp(i):  # lt[i] ^= slot i is full with a key below ours
        ks = slots[i][1 : 1 + K]

        def fw():
            p = cy
            for j in range(K):
                c.g('cx', key[j], ks[j])
                c.g('cx', key[j], p)
                c.g('ccx', p, ks[j], key[j])
                p = key[j]

        l = c.rec(fw)
        c.g('ccx', slots[i][0], key[K - 1], lt[i])
        c.undo(l)

    def present():  # f ^= the first slot with lt = 0 is full with our key
        def sel():
            for i in range(B + 1):
                sl = slots[i] if i < B else ex

                def pick():
                    c.g('x', ch[0]) if i == 0 else c.g('cx', lt[i - 1], ch[0])
                    if i < B:
                        c.g('cx', lt[i], ch[0])

                pick()
                c.g('ccx', ch[0], sl[0], cf)
                for j in range(K):
                    c.g('ccx', ch[0], sl[1 + j], cand[j])
                pick()
            for j in range(K):
                c.g('cx', key[j], cand[j])
            p = cf
            for j in range(K):
                c.g('ccx', p, cand[j], ch[1 + j])
                p = ch[1 + j]

        l = c.rec(sel)
        c.g('cx', ch[K], f)
        c.undo(l)

    def rot(rev):  # under f, move that slot to ex and close the gap
        for i in (reversed(range(B)) if rev else range(B)):
            nx = slots[i + 1] if i + 1 < B else ex
            c.g('x', lt[i])
            c.g('ccx', f, lt[i], ch[0])
            for u, v in zip(slots[i], nx):
                c.g('csw', ch[0], u, v)
            c.g('ccx', f, lt[i], ch[0])
            c.g('x', lt[i])

    def head():  # under the flag of ex, clear or set its key and input, and f
        for j in range(K):
            c.g('cx', ex[0], ex[1 + j])
            c.g('ccx', ex[0], key[j], ex[1 + j])
        for j in range(lam):
            c.g('ccx', ex[0], x[j], ex[2 + K + j])
        c.g('cx', ex[0], f)

    for i in range(B):
        cmp(i)
    present()
    rot(False)
    head()
    cell()
    head()
    rot(True)
    present()
    for i in range(B):
        cmp(i)


def build(B, K, lam, lp):
    c = C()
    W = lam + lp + K + 2
    slots = [c.new(W) for _ in range(B)]
    ex = c.new(W)
    key = c.new(K)
    x = c.new(lam)
    return c, slots, ex, key, x, (c.new(B), c.new(K), c.new(1)[0], c.new(1)[0], c.new(K + 1), c.new(1)[0])


def test_bucket(B, K, lam, lp, steps):
    c, slots, ex, key, x, anc = build(B, K, lam, lp)
    pts = random.sample(range(2**K), B + 2)
    xs = {p: random.randrange(2**lam) for p in pts}
    M = {}
    bad = done = 0
    for _ in range(steps):
        p = random.choice(pts)
        if len([q for q in M if q != p]) >= B:
            continue
        new = random.choice([None, (random.randrange(2), random.randrange(2**lp))])

        def cell():  # any change of the cell: check what is shown, then overwrite it
            nonlocal bad
            h, v = M.get(p, (0, 0))
            bad += (c.b[ex[0]], c.b[ex[1 + K]], getb(c, ex[2 + K + lam :])) != (int(p in M), h, v) or any(
                c.b[i] for i in ex[1 : 1 + K] + ex[2 + K : 2 + K + lam]
            )
            c.b[ex[0]] = int(new is not None)
            c.b[ex[1 + K]] = new[0] if new else 0
            setb(c, ex[2 + K + lam :], new[1] if new else 0)

        setb(c, key, p)
        setb(c, x, xs[p])
        bucket(c, B, K, lam, lp, slots, ex, key, x, anc, cell)
        done += 1
        if new:
            M[p] = new
        else:
            M.pop(p, None)
        want = []
        for q in sorted(M):
            want += (
                [1]
                + [1 - ((q >> j) & 1) for j in range(K)]
                + [M[q][0]]
                + [(xs[q] >> j) & 1 for j in range(lam)]
                + [(M[q][1] >> j) & 1 for j in range(lp)]
            )
        got = [c.b[i] for s in slots for i in s]
        want += [0] * (len(got) - len(want))
        bad += (
            got != want
            or any(c.b[i] for i in ex + anc[0] + anc[1] + [anc[2], anc[3]] + anc[4] + [anc[5]])
            or getb(c, key) != p
        )
    return done, bad


def bucket_gates(B, K, lam, lp):
    c, slots, ex, key, x, anc = build(B, K, lam, lp)
    bucket(c, B, K, lam, lp, slots, ex, key, x, anc, lambda: None)
    return c.n


# 2. The reflection S on (full, value), switched off by the bit "in H". The empty symbol is (0, 0).
def S_gates(n):  # wires: 0 full, 1 in H, 2.. value, then n work wires
    v = lambda j: 2 + j
    w = lambda j: 2 + n + j
    up = [('x', 1)] + [('ccx', w(j - 1) if j else 1, v(j), w(j)) for j in range(n)]
    return (
        [('chx', 0, v(j)) for j in range(n)]
        + up
        + [('cx', w(n - 1), 0)]
        + up[::-1]
        + [('xch', 0, v(j)) for j in range(n)]
    )


def run(gates, psi, N):
    idx = np.arange(2**N)
    bit = lambda i: (idx >> i) & 1

    def ch(psi, a, t):
        lo, hi = psi[idx & ~(1 << t)], psi[idx | (1 << t)]
        return np.where(bit(a) == 1, np.where(bit(t) == 0, lo + hi, lo - hi) / np.sqrt(2), psi)

    for op, *a in gates:
        if op == 'x':
            psi = psi[idx ^ (1 << a[0])]
        elif op == 'cx':
            psi = psi[idx ^ (bit(a[0]) << a[1])]
        elif op == 'ccx':
            psi = psi[idx ^ ((bit(a[0]) & bit(a[1])) << a[2])]
        # controlled Hadamard, then NOT on the target: one gate on two wires
        elif op == 'chx':
            psi = ch(psi, *a)[idx ^ (1 << a[1])]
        elif op == 'xch':
            psi = ch(psi[idx ^ (1 << a[1])], *a)
    return psi


def test_S(n):
    N = 2 + 2 * n
    err = 0
    d = 2**n
    a = np.r_[np.ones(d) / np.sqrt(d), -1]
    S = np.eye(d + 1) - np.outer(a, a)
    for h in (0, 1):
        pos = [1 | h << 1 | y << 2 for y in range(d)] + [h << 1]
        for k, i in enumerate(pos):
            e = np.zeros(2**N)
            e[i] = 1
            want = np.zeros(2**N)
            want[pos] = (np.eye(d + 1) if h else S)[:, k]
            err = max(err, np.abs(run(S_gates(n), e, N) - want).max())
    return err


# 3. The step O for a caller of the cipher when each key has one point x0 on the slice: d = 1 backward, r the state
#    asked, v the cell's value.
def cipher_O(c, n, x0, d, r, v, ans, junk, t, ch, hf, background):
    def hit():
        for j in range(n):
            u = (x0 >> j) & 1
            c.g('ccx', d, v[j], t[j])
            c.g('cx', r[j], t[j])
            c.g('aff', d, t[j], u, u ^ 1)
        c.g('cx', t[0], ch[0])
        for j in range(1, n):
            c.g('ccx', ch[j - 1], t[j], ch[j])

    l = c.rec(hit)
    h = ch[n - 1]
    # junk is in uniform superposition, so it absorbs the background's answer
    for j in range(n):
        c.g('csw', h, ans[j], junk[j])
    background()
    for j in range(n):
        c.g('csw', h, ans[j], junk[j])
    c.g('ccx', h, d, hf)
    for j in range(n):
        if (x0 >> j) & 1:
            c.g('cx', hf, ans[j])
    c.g('cx', h, hf)
    for j in range(n):
        c.g('ccx', hf, v[j], ans[j])
    c.g('cx', h, hf)
    c.g('ccx', h, d, hf)
    c.undo(l)


def cipher(n, x0, dv, rv, vv, E, Ei):
    c = C()
    d = c.new(1)[0]
    r, v, ans, junk, t, ch = [c.new(n) for _ in range(6)]
    hf = c.new(1)[0]
    c.b[d] = dv
    setb(c, r, rv)
    setb(c, v, vv)
    cipher_O(c, n, x0, d, r, v, ans, junk, t, ch, hf, lambda: setb(c, ans, getb(c, ans) ^ (Ei if dv else E)(rv)))
    return getb(c, ans), c.n, not any(c.b[i] for i in t + ch + [hf]) and getb(c, r) == rv and getb(c, v) == vv


def test_cipher(n):
    P = random.sample(range(2**n), 2**n)
    bad = 0
    for x0, dv, rv, vv in itertools.product(range(2**n), (0, 1), range(2**n), range(2**n)):
        a, _, ok = cipher(n, x0, dv, rv, vv, P.__getitem__, P.index)
        bad += not ok or a != ((x0 if rv == vv else P.index(rv)) if dv else (vv if rv == x0 else P[rv]))
    return bad


# 4. The last reading, by hand count. reading: gates for each entry. spill: gates for each step that the table is sized
# for, besides one gate a bucket, when at most one entry in 32 repeats the first mu + 20 bits of a digest; it must fit
# in 2^(th+1).
reading = lambda mu, th: 1500 + 7 * mu + 3 * th + 100
spill = lambda mu, th, W, l1: ceil(ceil(l1 / 20) * (8 * mu + 72) / 16) + ceil((W + mu + th) / 8)
memory = lambda mu, th, l1: (mu + th + 5) * (2.0 ** (mu + 20) + ceil(l1 / 20) * 2.0 ** (mu + 16))
lookup = lambda mu, th, W, l1: 6 * mu + 3 * th + 100 + ceil(l1 / 20) * (8 * mu + 72) + 3 * W + 2 * (mu + th)

if __name__ == '__main__':
    random.seed(2)
    for pr in ((1, 3, 2, 2), (3, 4, 3, 2), (5, 5, 4, 3), (10, 8, 6, 4)):
        print('bucket B, K, lam, lp =', pr, 'steps, mismatches', test_bucket(*pr, 2000))
    for n in (1, 2, 3, 4):
        print('S on', n, 'value bits: largest error %.1e,' % test_S(n), 'gates', len(S_gates(n)), '= 4 lp + 3')
    for n in (1, 2, 3):
        print('cipher step on', n, 'bits: mismatches', test_cipher(n))
    print(
        'row: bucket with swaps = formula; cell step; last reading, for each entry and spill; sum with hashing <= s of Lemma 5(a); a look-up after the reading; its arrays, in bits over 2^mu'
    )
    for nm, (lam, lp, (mu, l0, th, t1, A, K, B), *idx) in ROWS:
        W = lam + lp + K + 2
        b = bucket_gates(B, K, lam, lp) + 2 * (mu + th + B * W)
        f = B * (4 * W + 16 * K + 30) + 16 * K + 2 * lam + 2 * (mu + th) + 16
        O = cipher(lp, 2**lp - 1, 0, 0, 0, lambda y: 0, lambda y: 0)[1] if nm.startswith('G: states') else lp
        cell = 2 * len(S_gates(lp)) + O
        l1 = 518 if lam == 774 else 320
        rd = reading(mu, th)
        sp = spill(mu, th, W, l1)
        h = sh(lam, mu, l0, th, t1, A, K)
        s = h + B * (4 * W + 16 * K + 20) + 2 ** (th + 2) + 3 * W + 2 * (mu + th + lam) + 16 * K + 17 * lp + 64
        tot = h + b + cell + 2 ** (th + 2) + rd
        print(
            '%-44s %d = %d; %d; %d, %d; %d <= %d %s; 2^%.1f; 2^%.1f'
            % (
                nm,
                b,
                f,
                cell,
                rd,
                sp,
                tot,
                s,
                'ok' if b == f and tot <= s and sp <= 2 ** (th + 1) else 'FAIL',
                log2(lookup(mu, th, W, l1)),
                log2(memory(mu, th, l1)) - mu,
            )
        )
    print(
        'base of the amplitude for one entry in 32 repeating a prefix: %.4f < 1/4' % (np.e * 32 * np.sqrt(8 * 2.0**-20))
    )
