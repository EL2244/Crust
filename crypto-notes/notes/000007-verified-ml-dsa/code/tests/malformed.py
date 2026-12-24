"""Changed keys and signatures: bits, lengths, values of z at the bound, and each rule of HintBitUnpack."""
from impl import F, ZB, ZS, HZ, HH
CT, OM, K = F.CT_LEN, F.OMEGA, F.K
def setz(s, i, v):
    x = int.from_bytes(s[CT:HZ], 'little'); x = x & ~((1 << ZB) - 1 << ZB * i) | v << ZB * i
    return s[:CT] + x.to_bytes(ZS, 'little') + s[HZ:]
def hints(s):
    y, rows, a = s[HZ:], [], 0
    for i in range(K): rows.append(list(y[a:y[OM + i]])); a = y[OM + i]
    return rows
def put(s, rows, pad=0, cnt=None):
    f, c = [], []
    for r in rows: f += r; c.append(len(f))
    return s[:HZ] + bytes((f + [pad] * OM)[:OM]) + bytes(cnt or c)
def variants(pk, s, R):
    flip = lambda b, i, m=1: b[:i] + bytes([b[i] ^ m]) + b[i + 1:]
    v = [(pk, flip(s, R.below(CT))), (pk, flip(s, CT + R.below(ZS))), (pk, flip(s, HZ + R.below(OM + K), 1 << R.below(8))), (pk, s[:-1]), (pk, s + b'\0'), (pk, b''),
         (flip(pk, R.below(32)), s), (flip(pk, 32 + R.below(320 * K)), s), (pk[:-1], s), (pk + b'\0', s)]
    v += [(pk, setz(s, R.below(256 * F.L), x)) for x in (0, F.BETA, F.BETA + 1, 2**ZB - F.BETA - 1, 2**ZB - F.BETA, 2**ZB - 1)]
    rows = hints(s); k = max(range(K), key=lambda i: len(rows[i])); r = rows[k]; w = sum(map(len, rows)); c = list(s[HH:])
    sub = lambda q: rows[:k] + [q] + rows[k + 1:]
    if len(r) > 1: v += [(pk, put(s, sub(r[::-1]))), (pk, put(s, sub([r[0]] + r[:-1]))), (pk, put(s, sub(r[1:])))]      # order, repeat, a hint less
    if w < OM and r: v += [(pk, put(s, sub(r + r[-1:]))), (pk, put(s, rows, pad=1)), (pk, s[:HH - 1] + b'\1' + s[HH:])]   # the same hints with a repeat; padding
    v += [(pk, put(s, rows, cnt=c[:-1] + [OM + 1])), (pk, put(s, rows, cnt=c[:-1] + [255])), (pk, put(s, rows, cnt=c[:2] + [max(c[1] - 1, 0)] + c[3:])),
          (pk, put(s, rows, cnt=[255] + c[1:])), (pk, s[:HZ] + bytes(OM + K)), (pk, s[:HZ] + R(OM + K)), (R(len(pk)), R(len(s)))]
    return v
