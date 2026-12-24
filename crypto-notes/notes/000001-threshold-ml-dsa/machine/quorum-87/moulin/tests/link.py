"""The links of the calling program (../caller/README.md): Link is the end of the coordinator. As a program, link.py KEY NUMBER INDEX RULE COMMAND.. stands for a corrupt party:
it passes frames to COMMAND, changes answers by RULE (a Python expression in e, inp, c and n (answers to this and to each entry since the last start) and a; None: no answer) and tags them anew."""
import sys, os, re, time, struct, hmac, hashlib, subprocess as S
mac = lambda k, x: hmac.new(k, x, 'sha3_512').digest()
dig = lambda x: hashlib.shake_256(x).digest(64)
sha = lambda x: hashlib.sha3_512(x).digest()
ARCH = 'a64' if os.uname().machine == 'aarch64' else 'x64'
must = lambda line: S.run(['sh', '-ec', line], check=True)      # a step that prepares a test
class Link:
    mark = b''.join(re.search(p + rb' "([^"]*)', open(os.path.dirname(os.path.abspath(__file__)) + '/../caller/system.h', 'rb').read())[1] for p in (b'MARK', b'PRINT'))
    def __init__(s, key, d, i, r, w, hello=True):
        s.key, s.r, s.w, s.no, s.th, s.id, s.q = open(key, 'rb').read()[:64], r, w, 0, bytes(64), {}, []; n = os.urandom(32); s.put(n); s.who = n + r.read(32) + struct.pack('<QB', d, i)
        if hello: assert s.ask(16) == b''
    def put(s, x): s.w.write(x); s.w.flush()
    def frame(s, e, inp=b'', msg=b'', slot=0, other=0, id=None):
        x = bytes([e, slot]) + (struct.pack('<QQ', other, 0) if 0 < e < 5 else id or s.id.get(slot, bytes(16))) + struct.pack('<II', len(inp), len(msg)) + inp + msg
        t = mac(s.key, b'\0' + s.mark + s.who + struct.pack('<Q', s.no) + dig(x)); s.no += 1; s.q.append(dig(x))
        if 0 < e < 5: s.id[slot] = t[:16]
        return x + t
    def answer(s):
        """the bytes; None if the call was declined; False if the link has ended"""
        h = s.r.read(5)
        if len(h) < 5: return False
        a = s.r.read(struct.unpack('<I', h[:4])[0]); s.th = sha(s.th + s.q.pop(0) + dig(h + a)); assert s.r.read(64) == mac(s.key, b'\1' + s.who + s.th) and (not h[4] or not a)
        return None if h[4] else a
    def ask(s, *a, **k):
        try: s.put(s.frame(*a, **k))
        except BrokenPipeError: return False
        return s.answer()
def held(key, d, i, c, k):
    """plays the party on the socket c and passes all frames on to the Link k, up to the first request; then k serves a ready store"""
    key, r, ns, th = open(key, 'rb').read()[:64], c.makefile('rb'), os.urandom(32), bytes(64); c.sendall(ns); who = r.read(32) + ns + struct.pack('<QB', d, i)
    while len(h := r.read(26)) == 26 and h[0] != 7:
        n, m = struct.unpack('<II', h[18:]); b = r.read(n + m); r.read(64); a = k.ask(h[0], b[:n], b[n:]); g = struct.pack('<IB', len(a or b''), a is None) + (a or b'')
        th = sha(th + dig(h + b) + dig(g)); c.sendall(g + mac(key, b'\1' + who + th))
    return len(h) == 26
MASK = (1 << 64) - 1
def rot(v, n):
    n %= 64
    return (v << n | v >> (64 - n)) & MASK
def rc(t):  # Algorithm 5, with R[i] as bit i
    r = 1
    for _ in range(t % 255):
        r <<= 1
        if r >> 8:
            r ^= 0x171
    return r & 1
def offsets():  # Algorithm 2
    off, x, y = [0] * 25, 1, 0
    for t in range(24):
        off[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return off
RHO = offsets()
RC = [sum(rc(j + 7 * i) << (2**j - 1) for j in range(7)) for i in range(24)]  # Algorithm 6
XY = [(x, y) for y in range(5) for x in range(5)]
def keccak(a):
    """Keccak-f[1600] of FIPS 202, with lane (x, y) at a[x + 5 * y]"""
    for i in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        a = [rot(a[x + 5 * y] ^ d[x], RHO[x + 5 * y]) for x, y in XY]  # theta, rho
        a = [a[(x + 3 * y) % 5 + 5 * x] for x, y in XY]  # pi
        a = [a[x + 5 * y] ^ ~a[(x + 1) % 5 + 5 * y] & a[(x + 2) % 5 + 5 * y] for x, y in XY]  # chi
        a[0] ^= RC[i]  # iota
    return a
def C(label, x, n=64):
    """the first n bytes of block 0 of a call of cSHAKE256"""
    x = bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-87 v1' + bytes(113) + bytes([label, 0, 0]) + x + b'\4'; x = bytearray(x + bytes(-len(x) % 136)); x[-1] |= 128; x += bytes(n // 136 * 136); a = [0] * 25; o = b''
    for p in range(0, len(x), 136):
        for j in range(17): a[j] ^= int.from_bytes(x[p + 8 * j:p + 8 * j + 8], 'little')
        a = keccak(a)
        o += b''.join(y.to_bytes(8, 'little') for y in a[:17])
    return o[-(n // 136 + 1) * 136:][:n]
def text(d, sizes, key='-', owner='o', use='u', who='p', family='1'):
    """the text of committee d; key: - or the hash of pk; who: a prefix or the list of operators"""
    g = sizes.split(', '); l = [f'{who}{i}' for i in range(int(g[d % len(g)].split()[2]))] if isinstance(who, str) else who
    return f'owner {owner}\nuse {use}\nfamily {family}\nsizes {sizes}\nnumber {d}\nkey {key}\n' + ''.join(f'{i} {x}\n' for i, x in enumerate(l))
shown = lambda d, D='.', mark=None: sha((mark or Link.mark) + sha(sha(open(f'{D}/{d}.text', 'rb').read()) + sha(open(f'{D}/{d}.committee', 'rb').read()))).hex()      # the hash in the line of show
def flip(a, *at):
    a = bytearray(a)
    for x in at: a[x] ^= 1
    return bytes(a)
if __name__ == '__main__':
    sys.excepthook = lambda t, *a: issubclass(t, OSError) or sys.__excepthook__(t, *a)
    key = open(sys.argv[1], 'rb').read()[:64]; p = S.Popen(sys.argv[5:], stdin=S.PIPE, stdout=S.PIPE); i, o, th, n = sys.stdin.buffer, sys.stdout.buffer, bytes(64), {}
    ns = p.stdout.read(32); o.write(ns); o.flush(); nr = i.read(32); p.stdin.write(nr); who = nr + ns + struct.pack('<QB', int(sys.argv[2]), int(sys.argv[3]))
    while len(h := i.read(26)) == 26:
        k, m = struct.unpack('<II', h[18:]); b = i.read(k + m); p.stdin.write(h + b + i.read(64)); p.stdin.flush(); g = p.stdout.read(5)
        if len(g) < 5: break
        a = p.stdout.read(struct.unpack('<I', g[:4])[0]); t = p.stdout.read(64); n = {} if h[0] < 5 else n; n[h[0]] = n.get(h[0], 0) + 1
        a = eval(sys.argv[4], dict(e=h[0], inp=b[:k], c=n[h[0]], n=n, a=a, flip=flip, sleep=time.sleep))
        if a is None: i.read(); break
        g = struct.pack('<I', len(a)) + g[4:]; th = sha(th + dig(h + b) + dig(g + a)); o.write(g + a + (t if os.environ.get('NETWORK') else mac(key, b'\1' + who + th))); o.flush()      # NETWORK: the tag is not made anew
