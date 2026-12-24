"""Section C in plain Python, with exact integers and 400-bit decisions. It shares only the tables with the device code."""
import struct, hashlib
import numpy as np
from blake3 import blake3
from mpmath import mp, mpf
from tables import build, ORDER, UNIT, FRAC, STEP, CTX
SPEND, CHANGE, PAY = 0, 1, 2
u32 = lambda *a: struct.pack('<%dI' % len(a), *a)


def matrix(a):
    """Multiplication by a in Z[x]/(x^d + 1)."""
    d = len(a)
    i = np.subtract.outer(np.arange(d), np.arange(d))
    return np.where(i >= 0, 1, -1) * np.asarray(a)[i % d]


class Scheme:
    def __init__(S, i, hash):
        S.b = b = build(i, hash)
        S.A = np.block([[matrix(a) for a in row] for row in (b.A + b.q // 2) % b.q - b.q // 2])
        a, u = np.arange(b.d // 2), np.arange(1, b.d // 2)
        S.C = np.array(b.cos, object)[np.outer(u, 2 * a + 1) % (2 * b.d)]
        S.log, S.exits = [], []     # exact quotients of the tests; for each list, whether the pick hit and how many bytes its query read

    def X(S, role, *fields, n=None, seek=0):
        m, n = S.b.pid + role.encode().ljust(8, b'\0') + b''.join(fields), n or S.b.lam
        if S.b.hash == 'blake3' and role in 'krshx':     # long outputs: fill the block, and add a block of zeros
            m += bytes(-len(m) % 64 + 64)
        return hashlib.shake_256(m).digest(n) if S.b.hash == 'shake' else blake3(m).digest(n, seek=seek)

    words = lambda S, role, *f, n: np.frombuffer(S.X(role, *f, n=4 * n), '<u4').astype(np.int64)
    rows = lambda S, x: np.asarray(x).reshape(-1, S.b.d)
    times = lambda S, c, x: (S.rows(x) @ matrix(c).T).ravel()
    star = lambda S, x, y: sum(matrix(a).T @ v for a, v in zip(S.rows(x), S.rows(y)))     # sum of x^* y

    def enclosure(S, g):
        g = g.astype(object)
        mid = 2 * (g[1:S.b.d // 2] @ S.C)
        return g[0] << 16, mid - S.b.d // 2 * g[0], mid + S.b.d // 2 * g[0]

    def ok(S, r):
        g0, lo, hi = S.enclosure(S.star(r, r))
        return g0 + hi.max() <= S.b.Bs ** 2 << 16

    def filter(S, s):
        b = S.b
        f = [v * b.U for v in b.filter]
        g0, lo, hi = S.enclosure(b.w1 * S.star(s[:b.m1], s[:b.m1]) + b.w2 * S.star(s[b.m1:], s[b.m1:]))
        return g0 <= f[0] and g0 + lo.min() >= f[1] and lo.min() >= f[2] and hi.max() <= f[11] and \
            all(2 * sum(max(v - f[2 + j], 0) for v in hi) <= f[11 + j] for j in range(1, 9))

    def keygen(S, seed, id):
        b = S.b
        for n in range(2 ** 16):
            x = np.unpackbits(np.frombuffer(S.X('k', seed, u32(id, n), n=(b.lk + b.l2) * b.d // 2), np.uint8), bitorder='little')
            x = x.reshape(-1, 4).sum(1).astype(np.int64) - 2
            s = np.concatenate([x[:b.lk * b.d], np.zeros((b.l1 - b.lk) * b.d, np.int64), x[b.lk * b.d:]])
            if S.filter(s):
                t = (S.A @ s[:b.m1] + s[b.m1:]) % b.q
                packed = sum(int(v) << b.qbits * j for j, v in enumerate(t)).to_bytes(b.n * b.qbits // 8, 'little')
                return s, t, S.X('K', packed), S.X('n', seed, u32(id))

    def rand_try(S, t, rs, i):
        b = S.b
        v = S.words('r', rs, u32(i, 0), n=b.m1 + 4 * b.d) * b.a0 ** 3
        v = v[v % 2 ** 32 >= 2 ** 32 % b.a0 ** 3][:b.m1] >> 32
        r1 = v % b.a0 + v // b.a0 % b.a0 + v // b.a0 ** 2 - 3 * (b.a0 - 1) // 2
        x = (t + S.A @ r1 - b.b + b.delta // 2) % b.q
        r = np.concatenate([r1, b.delta // 2 - x % b.delta])
        return (r, x // b.delta) if (x // b.delta).max() < b.Jr and S.ok(r) else None

    def rand(S, t, rs):
        for i in range(2 ** 16):
            o = S.rand_try(t, rs, i)
            if o:
                return (i, *o)

    pack = lambda S, tau: sum(int(v) * S.b.Jr ** j for j, v in enumerate(tau)).to_bytes(S.b.taulen, 'little')

    def unpack(S, x):
        x, tau = int.from_bytes(x, 'little'), []
        for _ in range(S.b.n):
            x, v = divmod(x, S.b.Jr)
            tau.append(v)
        return np.array(tau) if x == 0 else None

    def H(S, w, mu, j, cache):
        """Exponents e of the terms x^e of the challenge."""
        b = S.b
        if 'g' not in cache:
            cache['g'] = S.X('H', bytes(w.astype(np.uint8)), mu, n=64)
        g = cache['g']
        out = lambda t, more, n: S.X('h', g, struct.pack('<HH', t, more), n=n) if b.hash == 'shake' else S.X('h', g, n=n, seek=2 ** 22 + 512 * t if more else n * t)
        if j // 3 not in cache:
            cache[j // 3] = out(j // 3, 0, b.out)
        p = cache[j // 3][j % 3 * b.part:][:b.part]
        signs, p = (struct.unpack('<II', p[:8]), p[8:]) if b.d == 256 else (0, p)
        for p in (p, None):
            p = p or last + out(j, 1, 384) + bytes(range(b.d))
            last, e = p, {}
            for cache['read'], v in enumerate(p):
                e.setdefault(v % b.d, v)
                if len(e) == b.k:
                    e = list(e.values())
                    return e if b.d == 128 else [v + 256 * (signs[n // 32] >> 31 - n % 32 & 1) for n, v in enumerate(e)]

    def dense(S, e, turn=0):
        d = S.b.d
        c = np.zeros(d, np.int64)
        for v in e:
            v = (v + turn * d // 2) % (2 * d)
            c[v % d] = 1 - 2 * (v // d)
        return c

    @staticmethod
    def below(u, ratio):
        return sum(int(v) << 32 * j for j, v in enumerate(u)) + 1 <= ratio * mpf(2) ** 192

    def trial(S, s, ck, mu, n):
        """Returns 0 (weight test), 1 (rejected later) or (j, c, z, w)."""
        b = S.b
        x = S.words('s', ck, mu, u32(n, 0), n=64 + b.m1 + b.n)
        head, v1, v2, cdf = x[:64], x[64:64 + b.m1], x[64 + b.m1:], np.array(b.cdf)
        a = np.searchsorted(cdf[:-1], v1, 'right') - 1
        f1 = (cdf[a + 1] - cdf[a]) * (1 + (a == 0))
        a = np.where(a == b.nb, a + v1 - cdf[b.nb], a)
        y1 = a * (1 - 2 * (head[np.arange(b.m1) // 32] >> 31 - np.arange(b.m1) % 32 & 1))
        u = (S.A @ y1 - b.bp) % b.q
        j, c = b.step(u)
        a = (v2 >= c[1:8]).sum(0)
        f2, o = c[a + 1, np.arange(b.n)] - c[a, np.arange(b.n)], np.array(ORDER)[a]
        for i in np.nonzero(v2 >= 2 ** 32 - b.tail)[0]:
            o[i], f2[i] = b.far(int(v2[i]) - 2 ** 32 + b.tail)
        y, w = np.concatenate([y1, b.rep(j + o) - u]), (j + o) % b.J
        wt = np.repeat([b.w1, b.w2], [b.m1, b.n])
        P = 1
        for f in np.concatenate([f1, f2]):
            P *= int(f)
        ratio = b.K * mpf(2) ** (-mpf(int(wt @ (y * y))) / 2 ** 28) / P
        S.log.append((0, ratio))
        if not S.below(head[40:46], ratio):
            return 0
        any, cache = int(head[53]) % b.L, {}
        if s is None:
            return any // 4, S.dense(S.H(w, mu, any // 4, cache), any % 4), y, w
        g = S.star(s, wt * y) + 2 ** 16 >> 27 - FRAC
        g = np.concatenate([g, -g])
        point, total, hit = sum(int(v) << 32 * j for j, v in enumerate(head[46:53])) * b.R >> 224, 0, None

        def bounds(e):
            h = [(int(g[(np.array(e) + t) % (2 * b.d)].sum()) + 2 ** 15) % 2 ** 16 - 2 ** 15 >> STEP for t in (0, b.d // 2)]
            return [b.up[t] if t >= 0 else b.down[~t] for t in h + [~h[0], ~h[1]]]
        for j in range(b.NL):
            for t, ua in enumerate(bounds(S.H(w, mu, j, cache))):
                total += ua
                if total > point:
                    hit = j, t
                    break
            if hit:
                break
        j, t = hit or divmod(any, 4)
        e = S.H(w, mu, j, cache)
        S.exits.append((bool(hit), cache['read'] + 1))
        c = S.dense(e, t)
        cs = S.times(c, s)
        ratio = mpf(2) ** (UNIT - mpf(int(wt @ (cs * (2 * y + cs)))) / 2 ** 28) / bounds(e)[t]
        S.log.append((1, ratio))
        return (j, c, y + cs, w) if S.below(head[54:60], ratio) and hit else 1

    def context(S, u):
        a = 2 * S.b.J * u + S.b.q
        return a // (2 * S.b.q), a % (2 * S.b.q) * CTX // (2 * S.b.q)

    def encode(S, j, c, z1, w, u):
        """u is A Z_1 - c rk - b'. Returns the bytes and the length used, or None."""
        b = S.b
        near, ctx = S.context(u)
        h, hi = (w - near + b.J // 2) % b.J - b.J // 2, z1 >> b.zbits
        if abs(h).max() > b.hlo or hi.min() < -b.zlo or hi.max() >= b.zlo:
            return None
        sym, left = [], b.k
        for i, v in enumerate(c):
            if left:
                f = (left << 15) // (b.d - i)
                sym.append({1: (0, f), -1: (f, f), 0: (2 * f, 65536 - 2 * f)}[v])
                left -= abs(int(v))
        sym += [(b.zc[s], b.zc[s + 1] - b.zc[s]) for s in hi + b.zlo] + [(b.hc[t][s], b.hc[t][s + 1] - b.hc[t][s]) for s, t in zip(h + b.hlo, ctx)]
        x, out = j, []
        for c0, f in sym[::-1]:
            while x >= f << 15:
                out.append(x & 255)
                x >>= 8
            x = (x // f << 16) + x % f + c0
        out = x.to_bytes((x.bit_length() + 7) // 8, 'big') + bytes(out[::-1])
        low = sum(int(v) << b.zbits * i for i, v in enumerate(z1 % 2 ** b.zbits)).to_bytes(b.raw, 'little')
        return (low + out.rjust(b.siglen - b.raw, b'\0'), b.raw + len(out)) if b.raw + len(out) <= b.siglen else None

    def loops(S, s, r, seed, id, mu, salt, rnd, tables):
        b = S.b
        s0 = np.zeros(b.m1 + b.n, np.int64) if s is None else s
        ck = S.X('c', seed, u32(b.ver, id), np.delete(s0, range(b.lk * b.d, b.m1)).astype('i1').tobytes(), r.astype('<i2').tobytes(), mu, salt, rnd, tables, n=64)
        n = 0
        for _ in range(8):
            for t in range(b.nT):
                o = S.trial(s, ck, mu, n)
                n += 1
                if o not in (0, 1):
                    break
            else:
                return None
            j, c, z, w = o
            Z = z + S.times(c, r)
            e = Z @ Z <= b.B ** 2 and S.encode(j, c, Z[:b.m1], w, (b.rep(w) - Z[b.m1:]) % b.q)
            if e:
                return e[0]

    def verify(S, tau, tag, m, sig, seen=None):
        b = S.b
        if len(tau) != b.taulen or len(sig) != b.siglen or S.unpack(tau) is None:
            return False
        mu, rk, p, x = S.X('T', S.X('R', tau), tag) + m, b.b + b.delta * S.unpack(tau), iter(sig[b.raw:]), 0

        def get(cum):
            nonlocal x
            while x < 2 ** 23 and (v := next(p, None)) is not None:
                x = x << 8 | v
            if cum:
                s = int(np.searchsorted(cum, x & 65535, 'right')) - 1
                x = (cum[s + 1] - cum[s]) * (x >> 16) + (x & 65535) - cum[s]
                return s
        c, left = np.zeros(b.d, np.int64), b.k
        for i in range(b.d):
            if left:
                f = (left << 15) // (b.d - i)
                c[i] = (1, -1, 0)[get([0, f, 2 * f, 65536])]
                left -= abs(int(c[i]))
        low = int.from_bytes(sig[:b.raw], 'little')
        z1 = np.array([(get(b.zc) - b.zlo << b.zbits) + (low >> b.zbits * i) % 2 ** b.zbits for i in range(b.m1)])
        u = (S.A @ z1 - S.times(c, rk) - b.bp) % b.q
        near, ctx = S.context(u)
        w = (near + np.array([get(b.hc[t]) for t in ctx]) - b.hlo) % b.J
        get(None)
        V = (b.rep(w) - u + b.q // 2) % b.q - b.q // 2
        if x >= b.NL or z1 @ z1 + V @ V > b.B ** 2 or (S.encode(x, c, z1, w, u) or [0])[0] != sig:
            return False
        if seen is not None:
            seen.update(j=x, c=c, z=z1, w=w)
        e = S.H(w, mu, x, {})
        return any((S.dense(e, t) == c).all() for t in range(4))

    # The group. An entry is (index, type, value, psi, nk or payee, rho, theta).
    def tags(S, group, ak, nk):
        head = lambda e: struct.pack('<HB5x', *e[:2])
        cm = [S.X('C', e[4] if e[1] == PAY else S.X('P', ak, e[4] if e[1] == SPEND else nk), struct.pack('<Q', e[2]), e[3]) for e in group]
        gd = S.X('D', *(head(e) + c for e, c in zip(group, cm)))
        n = 16 + 3 * S.b.lam
        fill = bytes(-n % 136 if S.b.hash == 'shake' else -(n + S.b.lam + 34) % 64)     # theta lies in the last block
        return [S.X('G', head(e), c, gd, fill, e[6]) for e, c in zip(group, cm)]

    def request(S, id, n, index, rs, salt, derived, group):
        pad = bytes(-(16 + 4 * S.b.lam + 34) % 4)
        return struct.pack('<IIHHHH', id, n, index, len(group), len(derived), 0) + rs + salt + b''.join(derived) + \
            b''.join(struct.pack('<HB5xQ', *e[:3]) + b''.join(e[3:]) + pad for e in group)

    def seal(S, id, rs, salt, rnd, mu, x):
        return bytes(a ^ b for a, b in zip(x, S.X('x', u32(S.b.ver, id), rs, salt, rnd, mu, n=S.b.siglen)))

    def sign(S, seed, id, n, index, rs, salt, derived, group, fields, rnd, tables):
        """The device's reply, or None if a check fails."""
        s, t, ak, nk = S.keygen(seed, id)
        o = S.rand_try(t, rs, n)
        if not o:
            return None
        r, tau = o
        rho = S.X('R', S.pack(tau))
        idx = [e[0] for e in group]
        if idx != sorted(set(idx)) or any(S.X('T', e[5], g) != derived[e[0]] for e, g in zip(group, S.tags(group, ak, nk))) \
                or not any(e[0] == index and e[1] == SPEND and e[5] == rho for e in group):
            return None
        mu = derived[index] + S.X('M', *derived, fields)
        return rnd + S.seal(id, rs, salt, rnd, mu, S.loops(s, r, seed, id, mu, salt, rnd, tables) or bytes(S.b.siglen))

    def sign_output(S, r, mu, salt):
        return S.loops(None, r, b'', 0, mu, salt, bytes(32), bytes(32))


def payment(S, R, seed, id, found=None):
    """A payment with two spends, change and one payee, from the random source R. Returns the arguments of sign for the first spend, its tau and its tag."""
    s, t, ak, nk = S.keygen(seed, id)
    rs, lam = R.randbytes(64), S.b.lam
    n = found(rs) if found else S.rand(t, rs)[0]
    tau = S.pack(S.rand_try(t, rs, n)[1])
    rho = [S.X('R', tau)] + [R.randbytes(lam) for _ in range(3)]
    group = [(i, ty, v, R.randbytes(lam), nk if ty == SPEND else R.randbytes(lam) if ty == PAY else bytes(lam), rho[i], R.randbytes(lam + 34))
             for i, (ty, v) in enumerate([(SPEND, 700), (SPEND, 500), (CHANGE, 190), (PAY, 1000)])]
    tags = S.tags(group, ak, nk)
    derived = [S.X('T', a, g) for a, g in zip(rho, tags)]
    return dict(id=id, n=n, index=0, rs=rs, salt=R.randbytes(64), derived=derived, group=group), tau, tags[0]
