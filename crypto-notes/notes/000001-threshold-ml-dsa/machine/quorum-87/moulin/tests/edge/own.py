"""own.py PHASE BATCH: small procedures that only the coordinator has, against Python integers. The arguments are drivers (kit/drv/procs.c) on gen-phase and gen-batch, or - ."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../../../kit'); import impl
P, Q = 16291530649, 8380417; R = random.Random(3); D = [x != '-' and impl.Driver([x]) for x in sys.argv[1:3]]; n = bad = 0
w8 = lambda v: b''.join(x.to_bytes(8, 'little') for x in v)
def t(on, name, numbers, arrays, result, *outs):
    global n, bad
    for d in filter(None, (D[k] for k in on)):
        o = d.ask(' '.join(['proc', name, *('%x' % x for x in numbers), *map(impl.hx, arrays)]))[-1]; n += 1
        if o[0] != 'out' or (result is not None and int(o[1], 16) != result) or any(impl.un(a)[:len(b)] != b for a, b in zip(o[2:], outs)): bad += 1; print('FAIL', name, numbers, str(o)[:80], result)
for k in 1, 2, 3:
    for last, step in itertools.product((0, 1023, 1024, 1047, 1048, 65535), (0, 1, 31, 32, 33, 500)):
        for first in 0, 1023 - step * (k - 1), 1024 - step * (k - 1):
            c = [first + step * i for i in range(k)] + [last]; ok = 1024 <= last < 1048 and all(a < 1024 and a < b for a, b in zip(c, c[1:])) and len({a % 32 for a in c[:-1]}) == k
            t([0], 'r_shape', [k], [b''.join(x.to_bytes(2, 'little') for x in c)], ok)
for a, b in itertools.product(range(4), range(4)): t([0], 'r_slot', [a, b], [], b - (b > a))
for o, named, quiet, ended, done in itertools.product((0, 1, 2), *[(0, 1)] * 4): t([0], 'r_waits', [], [bytes([o, 0, 0, 0, 0, named, quiet, ended]) + bytes(24), bytes([0, done]) + bytes(14)], o != 0 and not named and not (done and ended))
for m, k in (1, 1), (4, 3), (9, 2):
    for _ in range(9):
        a, x, w = [R.randrange(Q) for _ in range(m * k)], R.sample(range(1, 129), m), [R.choice([0, 1, 7]) for _ in range(m)]; keep = [i for i in range(m) if w[i]]
        t([0, 1], 'r_keep', [k], [w8(a), w8(x), w8(w)], len(keep), w8(v for i in keep for v in a[k * i:k * i + k]), w8(x[i] for i in keep))
for p, g, m, k in (P, 1, 5, 3), (Q, 2, 7, 4), (P, 126, 128, 2), (Q, 3, 4, 2):      # the last column that is off in the first row that is off
    for _ in range(8):
        x = R.sample(range(1, 129), m); f = [[R.randrange(p) for _ in range(g + 1)] for _ in range(k)]; a = [sum(c * pow(y, e, p) for e, c in enumerate(h)) % p for y in x for h in f]
        off = sorted(R.sample(range(k * (g + 1), k * m), min(R.randrange(4), k * (m - g - 1))))
        for i in off: a[i] = (a[i] + 1) % p
        t([0, 1], 'r_miss', [g, k, p], [w8(a), w8(x)], max(i % k for i in off if i // k == off[0] // k) if off else k)
for p, m in itertools.product((P, Q), (1, 4)):
    a, b, x, k = *([R.randrange(p) for _ in range(m)] for _ in 'abx'), m - 1
    t([0], 'r_step', [k, p], [w8(a), w8(b), w8(x)], None, *[b''] * (p == P), *[w8(u * (y - x[k]) % p for u, y in zip(a, x))] * (p == Q), w8((v * a[k] - u * b[k]) % p for u, v in zip(a, b))); t([1], 'r_step', [k, p], [w8(a), w8(b), w8(x)], None)
for p, g, m in itertools.product((P, Q), (1, 2, 3), range(4, 10)):      # decoding up to half the distance
    for e in range((m - g + 1) // 2):
        x = R.sample(range(1, 129), m); f = [R.randrange(p) for _ in range(g + 1)]; off = R.sample(range(m), e); a = [(sum(c * y**k for k, c in enumerate(f)) + (i in off) * R.randrange(1, p)) % p for i, y in enumerate(x)]
        t([0, 1], 'r_sift', [g, m - e, 1, p], [w8(a), w8(x)], m - e, b'', w8(y for i, y in enumerate(x) if i not in off)); t([0, 1], 'r_sift', [g, m - e + 1, 1, p], [w8(a), w8(x)], 0)
for lim, marks in itertools.product((1, 2, 128), itertools.product((0, 1), (0, 1, 2), (0, 1), (1, 2))):
    sec = bytearray(2 * 262144); hd = bytearray(512); hd[4] = 2; hd[384:386] = 5, 9; rows = []
    for u in 0, 1: sec[262144 * u + 5], sec[262144 * u + 12] = marks[2 * u:2 * u + 2]; sec[262144 * u + 131584] = 7 + u; rows += [u] * (marks[2 * u:2 * u + 2] == (0, 1))
    rows = rows[:lim]; t([0], 'r_zrows', [lim], [bytes(8 * 229376), bytes(1024), bytes(sec), bytes(hd)], len(rows), b''.join(w8([7 + u] + [0] * 1791) for u in rows), w8([6, 10][u] for u in rows))
sec = bytearray(3 * 262144); hd = bytearray(1 << 20); hd[2:6] = 1, 3, 3, 1; hd[384:387] = 0, 1, 2; sec[11] = 2; sec[18] = 1; sec[1024:1027] = 1, 1, 1
t([0], 'r_row', [0, 0, 0], [bytes(sec), bytes(51600), bytes(hd[:512])], None, bytes(sec))      # a row with its key rests
sec = bytearray(3 * 262144); sec[12::262144] = 1, 1, 1; st = bytes([0, 1, 0, 0, 0, 1, 1, 0, 1]) + bytes(7)
t([0], 'r_think', [], [bytes(sec), st, bytes(51600), bytes(1536), bytes(192), bytes(4627), bytes(hd)], None, bytes(sec), st[:8], b'', b'', b'', bytes(4627))      # and so does a phase with its signature
for me, j, k in itertools.product(range(5), range(6), (0, 2, 4)): hd = bytearray(608); hd[2] = me; hd[16:20] = 0, 1, 3, 4; t([1], 'l_among', [k, j], [bytes(hd)], j in hd[16:16 + k] and j != me)
for f in range(1, 12):      # the sums begin after the symbols modulo P
    k = -(-3840 // (f + 1)); hd = bytearray(608); hd[1:8] = 4, 0, f, f, 32, 2, 2 * f + 1; hd[16:144] = range(128)
    t([1], 'l_sum', [], [bytes(400000), bytes(hd), b'\1' * (9 * (k // 2) + 5 * (k % 2)) + bytes(120000), bytes(8 * 1288)], 1, bytes(400000))
for g in 0, 1, 5:
    tags = R.randbytes(64 * g); x = 0
    for u in range(g): x ^= int.from_bytes(tags[64 * u:64 * u + 64], 'little')
    t([1], 'l_xor', [g], [R.randbytes(64), tags], None, x.to_bytes(64, 'little'))
for k, top in itertools.product((1, 2, 5), range(-1, 5)):
    p, q = ([m - 1 + (i == top) for i in range(k)] for m in (P, Q)); t([0, 1], 'j_valid', [k, Q], [b''.join(x.to_bytes(3, 'little') for x in q)], not 0 <= top < k)
    t([0, 1], 'j_valid', [k, P], [b''.join((p[i] + (p[i + 1] << 34)).to_bytes(9, 'little') if i + 1 < k else p[i].to_bytes(5, 'little') for i in range(0, k, 2))], not 0 <= top < k)
for s, claim, again, asked, named, votes in itertools.product(range(4), (0, 1), (0, 1), (0, 1), range(3), ((), (1,), (1, 1), (2,), (2, 2), (0, 0, 2), (1, 2, 2))):      # a step of a dispute of 3 with 2 among five, f = 1
    z = bytearray(1100); z[1:7] = s, 1, 5, 3, 2, claim; z[512] = again; z[258] = asked; z[517 + named] = 1; z[900:900 + len(votes)] = votes; y = bytearray(z); no, yes = votes.count(1), votes.count(2)
    to, step = ({3}, 1) if s == 0 else ({0, 1, 2, 4}, 2) if s == 1 and again else ({2}, 3) if s == 2 and no <= 1 and claim and not asked else (set(), 4)
    if step == 4 and s == 2 and no > 1: y[519] = 1
    elif step == 4 and s != 1 and claim and not named: y[647] = z[902] != 2 and yes < 2; y[646] = 1
    y[1], y[514] = step, step == 4; y[256:384] = y[772:900] = bytes(i in to for i in range(128)); t([0], 'h_step', [], [bytes(z)], None, bytes(y))
if D[1]:      # a cover that does not open leaves the store as it was
    bk = bytearray(25984); bk[0] = 2; bk[65], bk[67], bk[71] = 3, 1, 3; bk[80:83] = 0, 1, 2; pub, sec = bytes(1 << 20), b'\1' + bytes(1 << 20); n += 1
    if D[1].call('l_tell', (pub, sec), (bytes(448), bytes(129), bytes(bk)), bytes(384)) != [('commit', (pub, sec)), ('reply', (b'\0', b''))]: bad += 1; print('FAIL l_tell')
print(n, 'calls,', bad, 'differ'); sys.exit(bad > 0)
