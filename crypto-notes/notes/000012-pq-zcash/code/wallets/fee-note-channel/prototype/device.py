# device.py N: writes tags.h, runs device.c natively against payment.check (honest, hostile, flips; N traces); writes cases.json for cycles.py
# Bytes 3-10 of a request are vbal and bytes 11-42 are id. The device hashes both into the txid that it outputs, so a flip there can pass, as a request for another transaction.
import subprocess, json
from simulate import *
os.chdir(os.path.dirname(os.path.abspath(__file__))); small(q=4096, life=9); K.H('nk', Z); IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
def cv(b):
    m = list(struct.unpack('<16I', b)); v = IV + IV[:4] + [0, 0, 64, 1]; rr = lambda x, n: (x >> n | x << 32 - n) & 0xffffffff
    for r in range(7):
        for i, (a, b_, c, d) in enumerate(((0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14))):
            for y, p, q in ((m[2 * i], 16, 12), (m[2 * i + 1], 8, 7)): v[a] = v[a] + v[b_] + y & 0xffffffff; v[d] = rr(v[d] ^ v[a], p); v[c] = v[c] + v[d] & 0xffffffff; v[b_] = rr(v[b_] ^ v[c], q)
        m = [m[i] for i in (2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
    return [v[i] ^ v[i + 8] for i in range(8)]
def gm(a, b, r=0):
    while b: r ^= a * (b & 1); a = a << 1 ^ (a >> 7) * 0x11b; b >>= 1
    return r
SB = [(lambda y: (y ^ y >> 8 ^ 99) & 255)((lambda x: x ^ x << 1 ^ x << 2 ^ x << 3 ^ x << 4)(next((b for b in range(256) if gm(a, b) == 1), 0))) for a in range(256)]; ts = 'ow nk pk k cm sp out f rk B L A m mm rng key ta tm au hv sk se sm sc sx stx sco fl fd fr fh ff'.split(); L = lambda x: '{' + ','.join(map(str, x)) + '}'
open('tags.h', 'w').write('enum %s;\nstatic const u32 CV[][8] = %s;\nstatic const u8 SB[256] = %s, PARF[32] = %s, STX0[32] = %s;\n#define MAXV %dull\n#define VER %d\n' % (L('t_' + t for t in ts), L(L('%du' % x for x in cv(struct.pack('<4Q', 0x00687361682d7170, 0, K.T[t], 1) + K.P.chain)) for t in ts), L(SB), L(PAR), L(H('stx')), K.MAX, VER))
subprocess.run(['clang', '-O1', '-w', 'device.c', '-o', 'device'], check=True)
def req(p, ev):
    ac = p['acts']; n = len(ac); x = b'\1' + num(n, 2) + num(p['vbal'] % 2**64, 8) + N(p['coin']) + num(p['x1'], 4) + num(p['w'], 8) + num(p['cap'], 8) + K.rho(p); s = un(p['co'][:8]) - p['vbal']; ow = not p['coin']
    for a in ac: x += a[1] + bytes([a[0] == 'sp']) + a[2] + (num(a[3][0], 8) + a[3][4] + a[3][3] + pkOf(p['au'], a[3][2], K.nh(a[3][1])) if a[0] == 'sp' else num(a[3], 8) + H('pad', K.rho(p), a[5]))
    x += b''.join(p['fb'][:-n % 4]) + ev
    for j, A in enumerate(labels(p)[0]): y = ac[4 * j:4 * j + 4]; s += sum(a[3][0] if a[0] == 'sp' else -a[3] for a in y) - (4 * j + 4 >= n) * p['w']; ow = ow and not any(a[0] == 'sp' for a in y); x += num(s % 2**64, 8) + bytes([ow]) + p['ze'][j] + A
    return x + num(len(p['memo']) // 32, 2) + p['memo']
def ref(w, p, ev):
    try: return num(p['w'], 8) + num(p['cap'], 8) + b''.join(f + num(v, 8) + t for f, v, t in check(seed(w), p, ev)) + K.msg(K.publish(p, 0, 0))
    except Fail: return None
def dev(w, x): r = subprocess.run('./device', input=seed(w) + x, capture_output=True); assert r.returncode in (0, 1), 'the device crashed'; return None if r.returncode else r.stdout
s = World(3); s.mine([s.pay(1, 0, [], [], v) for v in (500, 400, 300)]); a = [s.issue(2) for _ in range(5)]; out = [('show', seed(2).hex(), '00' + s.adr[0][3].hex(), s.adr[0][2].hex())]; G = collections.Counter(show=dev(2, b'\0' + s.adr[0][3]) == s.adr[0][2])
for nm, to, t, i, vin in (('fat, 1 in', [0], 0, [0], 0), ('thin, 1 in', [0], 0, [0], 0), ('thin, 2 in', [0], 0, [0, 1], 0), ('thin, text 512', [0], 512, [0], 0), ('fat, 2 in', [1], 0, [0, 1], 0), ('fat, text 512', [2], 512, [0], 0), ('thin + 2 fat', [0, 3, 4], 32, [0], 0), ('coin, thin', [0], 0, [], 9), ('coin, self', [], 0, [], 9), ('self', [], 0, [0], 0)):
    s.mine([s.pay(1, 0, [(y, 3, s.R.randbytes(t)) for y in to], i, vin)]); p, ev = s.ap[-1][1:3]; x = req(p, ev); e = ref(1, p, ev); G['honest equal'] += dev(1, x) == e; out.append((nm, seed(1).hex(), x.hex(), e.hex()))
    for _ in range(150): j = s.R.randrange(1, len(x)); y = x[:j] + bytes([x[j] ^ 1 << s.R.randrange(8)]) + x[j + 1:]; d = dev(1, y); G['flip refused' if d is None else 'flip passed at %d' % j] += 1; out += [('', seed(1).hex(), y.hex(), None)] * (d is None and _ < 5)
pr = World.press
def press(s, w, p, ev, h=True):
    if len(p['acts']) <= 12 and ev: x = req(p, ev); e = ref(w, p, ev); G['trace ' + ('pass' if e else 'refuse') + ' DIFFER' * (dev(w, x) != e)] += 1; out.extend([('', seed(w).hex(), x.hex(), e and e.hex())] * (s.R.random() < .1))
    return pr(s, w, p, ev, h)
World.press = press; [trace(i, 60) for i in range(int(sys.argv[1]))]; print(dict(G)); json.dump(out, open('cases.json', 'w'))
