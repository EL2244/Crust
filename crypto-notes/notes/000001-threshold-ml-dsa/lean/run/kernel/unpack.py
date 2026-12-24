# unpack.py: the decoder of Refine.Aggregate.Packed, for the generator packed.py. Nothing rests on it, since the kernel tests what it gives. The format takes its range coding, with the constants, from LZMA (Igor Pavlov).
def clmul(a, b):
    r = 0
    while b:
        low = b & -b; r ^= a * low; b ^= low
    return r
def kmul(x, y):
    r = clmul(x, y)
    for _ in range(2): h = r >> 64; r = (r & (1 << 64) - 1) ^ h ^ h << 1 ^ h << 3 ^ h << 4
    return r
class Coder:
    def __init__(s, b):
        i = 4
        while b[i] >= 128: i += 1
        s.body = b[i + 1:]; s.pos = 5; s.offset = int.from_bytes(s.body[1:5], "big"); s.width = (1 << 32) - 1; s.probs = [1024] * 26112; s.out = []; s.marks = []
    def byte(s, base):
        # Eight decisions. Each cuts the window in two by the weight of a zero and keeps the part that holds the offset.
        w = s.probs; y = 0
        for depth in range(8):
            if s.width < 1 << 24: s.offset = s.offset % (1 << 24) * 256 + sum(s.body[s.pos:s.pos + 1]); s.width *= 256; s.pos += 1
            node = base + (1 << depth) + y; lower = s.width // 2048 * w[node]; one = s.offset >= lower
            w[base] ^= lower & 65535  # entry 0 is never read, and serves as in turnK
            s.offset, s.width = (s.offset - lower, s.width - lower) if one else (s.offset, lower)
            w[node] += -(w[node] // 32) if one else (2048 - w[node]) // 32
            y = 2 * y + one
        return y
    def v(s, ch):
        x = k = 0
        while True:
            y = s.byte(256 * (3 * ch + min(k, 2))); x |= (y & 127) << 7 * k & (1 << 64) - 1; k += 1
            if y < 128 or k == 10: break
        s.out.append((ch, x, k)); return x
    def z(s, ch):
        x = s.v(ch); return x >> 1 if x % 2 == 0 else -(x >> 1) - 1
def frob(x, a):
    for _ in range((64 - a) % 64 if a <= 64 else 0): x = kmul(x, x)
    return x
def cantor():
    piv = [(0, 0)] * 64
    def elim(v, p):
        for k in range(63, -1, -1):
            if v >> k & 1: v ^= piv[k][0]; p ^= piv[k][1]
        return v, p
    for j in range(1, 64):
        r = elim(kmul(1 << j, 1 << j) ^ 1 << j, 1 << j); piv[max(r[0].bit_length() - 1, 0)] = r
    b = [1] * 64
    for i in range(1, 64): b[i] = elim(b[i - 1], 0)[1]
    return b
def decode(b, mul):
    s = Coder(b); v, z = s.v, s.z; R = {}; mark = lambda n: s.marks.append((n, len(s.out)))
    R["head"] = [v(0) for _ in range(3)]; R["types"] = [(v(0), v(0), v(0)) for _ in range(v(0))]; ct = cantor(); mark("k")
    kv = []
    for _ in range(v(3)):
        f, x = v(1), v(2); kv.append(x if f == 0 else 1 << x if f == 1 else ct[x] if f == 2 else frob(1 << x // 64, x % 64))
    mark("coef"); coefs = []; at = lambda l, x: tuple(x if l == j else 0 for j in range(4))
    for _ in range(v(3)):
        l = v(4)
        coefs.append(at(l, kv[v(5)]) if l < 4 else tuple((lambda r: kv[r - 1] if r else 0)(v(5)) for _ in range(4)))
    coef = lambda i: coefs[i - 1] if i else (1, 0, 0, 0)
    mark("pat"); pats = []
    for _ in range(v(3)):
        items = []
        for _ in range(v(6)):
            r = v(7); pay = r >> 8; c = r & 63; kind = r >> 6 & 3
            if kind == 0: items.append((c, coef(pay)))
            elif kind == 1: items += [(c + l, mul(coef(pay), at(l, 1))) for l in range(4)]
            else: items += [(c + j, at(pay & 3, frob(1 << (pay >> 8) + j, pay >> 2 & 63))) for j in range(v(8))]
        pats.append(items)
    mark("tpl"); T = []
    def rows():
        n = v(10); r = []; key = None
        while len(r) < n:
            op = v(11)
            if op % 2 == 0: key = (key or 0) + op // 2; r.append((key, v(12), v(13)))
            else:
                key = (key or 0) + v(11); p, sh, st, ss = v(12), v(13), v(14), z(15)
                for j in range(op // 2):
                    if j: key += st; sh += ss
                    r.append((key, p, max(sh, 0)))
        return r
    def rising(c, ch):
        a = []
        for _ in range(v(c)): a.append((a[-1] if a else 0) + v(ch))
        return a
    for _ in range(v(3)):
        mark("t"); h = v(9)
        if h % 2 == 0: T.append((h // 2, rows()))
        else:
            base = T[len(T) - h // 2]; drop = set(rising(16, 17)); r = rows()
            T.append((base[0], sorted(r + [x for i, x in enumerate(base[1]) if i not in drop])))
    mark("set"); sets = [rising(18, 19) for _ in range(v(18))]
    mark("term"); keys = []; near = []; far = []; r0 = off = 0
    def mtf(l, ch, signed):
        i = v(ch); x = (z(ch + 1), z(ch + 2), z(ch + 3) if signed else v(ch + 3)) if i == 16 else l[i]
        l[:] = [x] + (l[:i] + l[i + 1:])[:15]; return x
    states = []
    for tp in range(len(T)):
        mark("b"); states.append((len(keys), list(near), list(far), r0, off)); before = []
        for _ in range(v(20)):
            st = sets[v(21)]; block = []
            for k in range(v(22)):
                h = v(23)
                if k < len(before): x = mtf(near, 24, True); a = tuple(p + q for p, q in zip(before[k], x))
                else: x = mtf(far, 28, False); a = (r0 + x[0], r0 + x[0] + off + x[1], x[2])
                kind = h % 8; sr, sc = [(0, 0), (1, 1), (1, 0), (0, 1)][kind] if kind < 4 else (v(32), v(32))
                c = v(33) if h >= 8 else 0
                r0, off = a[0], a[1] - a[0]; block.append(a)
                keys += [(ty, tp, a[0], sr, a[1], sc, a[2]) + coef(c) for ty in st]
            before = block
    R.update(kv=kv, coefs=coefs, pats=pats, T=T, sets=sets, keys=keys, states=states, last=(len(keys), near, far, r0, off), s=s); return R
