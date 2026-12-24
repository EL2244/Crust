"""checks.py MOULIN WORK COUNT [BUILD...]: the tests of the calling program in the folder MOULIN against a reference in plain C (quorum.c, chained.c) and, for hashes and tags, Python's hashlib and hmac.
Each case is a well-formed call with up to three changes, after which hashes are closed again or not. Builds: asan (printed C under both sanitizers), gcc, x64, a64 (the binaries; the one for another
processor runs under qemu), and gcc, clang or a binary with -taint (under valgrind: no branch or address may depend on secrets). PRINT: another folder of printed code. The reply (at a refusal its byte), its secret part and what is revealed are compared; from 4,000 cases on, every kind of answer must occur."""
import sys, os, re, random, struct, hashlib, hmac, subprocess as S
from collections import Counter
K = os.path.dirname(os.path.abspath(__file__)); M, W = map(os.path.abspath, sys.argv[1:3]); count = int(sys.argv[3]); builds = sys.argv[4:] or ['asan']; os.makedirs(W, exist_ok=True); os.chdir(W)
src = open(M + '/caller/system.h').read() + open(M + '/caller/sheet.h').read(); Q = 'C_NONCE' in src; G = os.environ.get('PRINT', M + '/gen-caller')
names = sorted(set(re.findall(r'\b(?:[SC]_\w+|EK|SK|FP|FS|PK|HEAD|ML|DESC|SHEET)\b', src)))
open('n.c', 'w').write('#include <stdio.h>\n#include "system.h"\n#include "sheet.h"\nint main(void) {' + ''.join('printf("%%d\\n", %s);' % n for n in names) + '}')
sh = lambda c: S.run(c, shell=True, check=True); sh(f'gcc -w -I{M}/caller n.c -o n'); globals().update(zip(names, map(int, S.check_output('./n').split())))
sh(f'gcc -O2 -w -DOLD -I{M}/caller {K}/drive.c {K}/{"quorum" if Q else "chained"}.c -o old'); here = 'a64' if os.uname().machine == 'aarch64' else 'x64'; run = {}
for b in builds:
    if b.endswith('-taint'): sh(f'{b[:-6] if b[1] in "cl" else "gcc"} -O2 -w -DTAINT -c {K}/drive.c -o {b}.o'); D, V = b + '.o', ['valgrind', '-q', '--error-exitcode=9', '--exit-on-first-error=yes']
    else: D, V = K + '/drive.c', []
    a = b.split('-')[0]
    if a in ('asan', 'gcc', 'clang'): sh(f'{"gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all" if a == "asan" else a + " -O2"} -w -I{G} {D} {M}/caller/checks.c -o {b}'); run[b] = V + ['./' + b]; continue
    I, t = f'{M}/binary/gen-caller/{a}', {'x64': 'x86_64', 'a64': 'aarch64'}[a]; os.makedirs('s' + b, exist_ok=True)
    open(f's{b}/prog.c', 'w').write('#include <checks.h>\n#define prog_work checks_work\n#define prog_io checks_io\n' + ''.join(f'#define prog_{w[1]} checks_{w[1]}\n' for w in map(str.split, open(I + '/image.spec'))if w[0] == 'entry'))
    sh(f'{"gcc" if a == here else t + "-linux-gnu-gcc -static"} -O2 -w -Is{b} -I{I} {D} {M}/caller/checks.c {I}/image.s -o {b}'); run[b] = V + ['qemu-' + t] * (a != here) + ['./' + b]
class Proc:
    def __init__(s, cmd): s.p = S.Popen(cmd, stdin=S.PIPE, stdout=S.PIPE, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
    def send(s, x):
        try: s.p.stdin.write(x); s.p.stdin.flush()
        except BrokenPipeError: pass
    def get(s):
        o = []
        for _ in range(3):
            h = s.p.stdout.read(4)
            if len(h) < 4: return None
            o.append(s.p.stdout.read(struct.unpack('<I', h)[0]))
        return o
old, new = Proc('./old'), {b: Proc(c) for b, c in run.items()}
R = random.Random(int(os.environ.get('SEED', 1))); sha = lambda x: hashlib.sha3_512(x).digest(); dig = lambda x: hashlib.shake_256(x).digest(64); mac = lambda k, x: hmac.new(k, x, 'sha3_512').digest()
le = lambda n, x: (x % 256 ** n).to_bytes(n, 'little'); rb = R.randbytes; pick = R.choice; chance = lambda p: R.random() < p
def key(): return b''.join(le(3, R.randrange(3329) + 4096 * R.randrange(3329)) for _ in range((EK - 32) // 3)) + rb(32)
pool = [key() for _ in range(257)]
def sizes():
    f = pick([1, 1, 1, 2, 2, 3, 9, 63] if chance(.03) else [1, 1, 2]); N = min(128, pick([2 * f + 1, 2 * f + 2, 2 * f + 3, 2 * f + 4, 128 if chance(.02) else 2 * f + 7]))
    if not Q: return R.randint(2 * f + 1, N), f, N
    T = R.randint(f + 1, N); return T, f, N, R.randint(f + 1, max(T, 2 * f + 1))
head = lambda c: bytes([c[0], 192 + c[1], c[2], c[3]]) if Q else bytes(c)
bits = [b'', b' ', b'  ', b'\n', b'\n\n', b'\r', b'\t', b'\0', b'\x7f', b'\x80', b'\xff', b'\x1f', b'~', b'!', b',', b', ', b'0', b'1', b'9', b'-', b'+', b'00', b'256', b'257', b'64', b'128', b'129', b'999', b'1000', b'A', b'f', b'g', b'/', b':', b'`',
        b', 2 1 3 3', b'x' * 90, b'x' * 390, b'key -\n', b'%s%n']
def bend(x):      # a change of bytes
    k, i = R.random(), R.randrange(len(x) + 1)
    if k < .5 and x: i %= len(x); return x[:i] + bytes([x[i] ^ 1 << R.randrange(8)]) + x[i + 1:]
    if k < .6 and x: return x[:-1] + bytes([x[-1] ^ 128])
    return x[:-1] if k < .7 else x + rb(1) if k < .8 else x[:i] if k < .9 else x[:i] + x[i + 1:]
def reword(x):      # a change of a text
    l = x.split(b'\n'); k = R.random(); i = R.randrange(len(x) if k < .3 else min(len(x), 110)); j = R.randrange(len(l))
    if k < .3: i = pick([m.start() for m in re.finditer(rb'(?<=owner )|(?<=a )b|~|(?<= p\d )x|more', x)] or [0]); return x[:i] + pick([b'\x1f', b'\x7f', b'\x1f', b'\x7f', b'~', b'!', b' ', b'\0', b'\n', b'\x80', b' \x1f', b' !']) + x[i + pick([0, 1]):]
    if k < .4: i = pick([m.start() for m in re.finditer(rb'\n|(?<=[a-z]) ', x[:600])] or [0]); return x[:i] + pick([b'', b'\t', b'\0', b'\x0b', b'x']) + x[i + 1:]      # a separator
    if k < .6: return x[:i] + pick(bits) + x[i + pick([0, 0, 1, 2]):]
    if k < .65: return b'\n'.join(l[:j] + l[j + 1:])
    if k < .7: return b'\n'.join(l[:j + 1] + l[j:])
    if k < .75: return x + b''.join(b'%d q%d\n' % (i, i) for i in range(len(l) - 7, len(l) - 7 + pick([1, 9, 127, 200])))
    if k < .8: return b'\n'.join(l[:-2] + [l[-2:][0].split(b' ')[0] + b' ' + l[j].split(b' ', 1)[-1], b''])
    if k < .9: j = pick([0, 1, 2, j, -2]) % len(l); n = (400 if j < 6 else 100) + pick([-1, 0, 1]); return b'\n'.join(l[:j] + [l[j] + b'y' * (n - len(l[j]))] + l[j + 1:])
    if k < .95: return x[:i]
    return (x + b'z' * 33000)[:pick([32766, 32767, 32768])] + b'\n'
def near(x): return pick([x - 1, x + 1, x, 0, 1, 2 * x, x ^ 128, 255])
class Case:
    """The parts of a world: party, two committees, a stored share, files and clocks. ch holds the names of the parts that are changed."""
    def __init__(s, e, ch):
        s.ch = ch; on = s.on = lambda n: n in ch; s.mark = rb(ML) if chance(.5) else b'm' * ML; s.now = R.randrange(10 ** 18, 2 * 10 ** 18); sec = s.now // 10 ** 9
        s.d, s.o = (pick([0, 1, 7, 10, 99, 10 ** 9, sec, R.randrange(sec)]) for _ in 'do'); s.pk, s.name = rb(PK), rb(64); R.shuffle(pool)
        if on('late'): s.d, s.o = pick([(sec + 1, s.o), (s.d, sec + 1), (2 ** 64 - 1, s.o), (s.d, 2 ** 64 - 1), (2 ** 63, 10 ** 19)])
        g = [sizes() for _ in range(pick([1, 2, 3, 16]))]
        if len(g) > 1 and s.d % len(g) == s.o % len(g) and chance(.5): s.o += 1
        if on('sizes'): i = R.randrange(len(g)); j = R.randrange(len(g[0])); g[i] = g[i][:j] + (max(0, near(g[i][j])) % pick([256, 1200]),) + g[i][j + 1:]
        if on('full'): f = pick([1, 42, 63]); g[s.d % len(g)] = ((128, f, 128, pick([f + 1, 128])) if Q else (128, f, 128))
        if on('groups'): g = (g * 17)[:17]
        s.c, s.c2 = g[s.d % len(g)], g[s.o % len(g)]; N, N2 = min(s.c[2], 128), min(s.c2[2], 128); s.me = pick([R.randrange(max(N, 1)), max(N, 1) - 1]); ks, ks2 = pool[:N], pool[128:128 + N2]; s.ek = ks[s.me] if ks else pool[0]
        if on('both') and ks2: ks2[pick([0, -1])] = s.ek      # a party in both committees
        if on('beyond') and N < 128: s.me, s.ek = N, pool[256]      # the key stands behind the description
        kh = sha(s.pk).hex(); new, was = kh, pick(['-', kh])
        if on('key'): new, was = pick([('-', was), (new, rb(64).hex()), (rb(64).hex(), was), (new.upper(), was), (new[:-1], was), (new + '0', was), (pick('+,.0'), was), (new[:7] + pick('/:`g') + new[8:], was), (new, kh[:-1] + pick('/:`g')), (new, pick('+,.0'))])
        k1, k2 = ('-' if not on('key') else pick([kh, '+', ',', '.', kh[:-1] + pick('/:`g')]), '-') if e == 1 else (was, new) if e == 3 else (new, was)
        def text(d, c, key, fam, g=g):
            top = f'owner a b\nuse u~!\nfamily {fam}\n'
            return (top + f'number {d}\n' + pick(['', 'more']) if not Q else top + 'sizes ' + ', '.join(' '.join(map(str, x)) for x in g) + f'\nnumber {d}\nkey {key}\n' + ''.join(f'{i} p{i} x\n' for i in range(c[2]))).encode()
        s.t, s.t2 = text(s.d, s.c, k1, 1), text(s.o, s.c2, k2, pick([2, 11, '']) if on('family') else 1)
        if on('others') and len(g) > 1: j = (s.o + 1) % len(g); s.t2 = text(s.o, s.c2, k2, 1, g[:j] + [sizes()] + g[j + 1:])      # other sizes in a group that is not its own
        if on('owner'): s.t2 = s.t2.replace(*pick([(b'a b', b'a c'), (b'u~', b'v~'), (b'\nnumber', b', 2 1 3 3\nnumber')]), 1)
        if on('headless'): s.t = b'x' + s.t.split(b'\n', 1)[1]
        if on('text'): s.t = reword(s.t)
        if on('full') and chance(.5): s.t += pick([b'128 q\n', b'\n', b'x'])
        if on('text2'): s.t2 = reword(s.t2)
        def desc(d, c, ks, x):
            ks = list(ks)
            if on('keys' + x) and ks:
                i, j, k = R.randrange(len(ks)), R.randrange((EK - 32) // 48), R.randrange(16); y = bytearray(ks[i]); z = R.random()
                if z < .3: y[48 * j:48 * j + 48] = bytes(48); y[48 * j + 3 * k + R.randrange(3)] = chance(.4)
                elif z < .7: y[48 * j + 3 * k:48 * j + 3 * k + 3] = le(3, pick([3328, 3329, 4095]) + 4096 * pick([5, 3328])) if chance(.5) else le(3, 7 + 4096 * pick([3328, 3329, 4095]))
                elif z < .8: y = bytearray(ks[i - 1]); y[pick([0, -1])] ^= chance(.5)
                else: y = pick([ks[i - 1], s.ek, pool[256]])
                ks[i] = bytes(y)
            r = le(8, d) + bytes(v % 256 for v in ((c[0], 192 + c[1], c[2], c[3]) if Q else c)) + b''.join(ks)
            if on('head' + x): i = R.randrange(HEAD); r = r[:i] + bytes([near(r[i]) % 256]) + r[i + 1:]
            return bend(r) if on('desc' + x) else r
        s.r, s.r2 = desc(s.d, s.c, ks, ''), desc(s.o, s.c2, ks2, '2'); s.th = sha(s.t); s.sk, s.fs = rb(SK), rb(FS)
        if on('mykey') and N: s.ek = s.r[HEAD + EK * s.me:][:EK].ljust(EK, b'\1') if chance(.5) else bend(s.ek).ljust(EK, b'\1')[:EK]
        x = s.ek + s.sk + bytes([near(s.me) % 256 if on('index') else s.me]) + (bend(s.th).ljust(64)[:64] if on('idtext') else s.th) + (bend(s.mark) if on('idmark') else s.mark); s.id = x + sha(x)
        if on('renamed'): s.t = s.t.replace(b'use u', b'use v'); s.t2 = s.t2.replace(b'use u', b'use v')      # another naming than that of the secret
        if on('id'): s.id = pick([bend(s.id), b'', x + sha(s.mark + sha(x))])
        h = bytearray(le(8, s.d) + bytes(v % 256 for v in ((s.c[0], 192 + s.c[1], s.c[2], s.c[3]) if Q else s.c)) + bytes([s.me]))
        if on('filehead'): i = R.randrange(len(h)); h[i] = near(h[i]) % 256
        s.fp = (bend(s.name).ljust(64)[:64] if on('filename') else s.name) + s.pk + rb(FP - 64 - PK - len(h)) + h; x = s.fp + s.fs; s.file = x + (sha(s.mark + sha(x)) if Q != on('filemark') else sha(x))
        if on('file'): s.file = pick([bend(s.file), b''])
        s.want = sha(s.fp[:-1]); s.want = pick([bend(s.want), b'', sha(s.fp)]) if on('want') else s.want
        closed = lambda x, n: None if on(n + 'gone') else bend(x + sha(x)) if on(n) else x + sha(x); s.closed = closed
        s.period = closed(le(8, s.now + pick([-1, 0, 1]) if on('clock') else s.now - pick([1, 10 ** 9])), 'period'); s.word = sha(sha(s.t) + sha(s.r))
        s.report = closed((bend(s.name).ljust(64)[:64] if on('reportname') else s.name) + pick([s.pk, rb(PK)]) + (pick([s.word, bend(sha(s.mark + s.word)).ljust(64)[:64]]) if on('reportword') else sha(s.mark + s.word)) + rb(64), 'report')
        s.a = bytearray(SHEET); s.put(0, s.mark); s.put(S_NUMBER, le(8, near(s.d) if on('number') else s.d)); s.a[S_ME] = pick([near(s.me), N, 128]) % 256 if on('me') or on('full') and chance(.3) else s.me; s.put(S_NOW, le(8, s.now))
        s.put(S_TEXT, bend(s.th)[:64] if on('th') else s.th); s.put(S_NAME, s.name); s.put(S_PK, s.pk); s.put(S_EK, s.ek); s.put(S_YES, rb(64)); s.a[S_THERE] = pick([0, 1, 1, 2]); s.a[45] = pick([0, 1, 1, 2])
        s.a[S_LIVE], s.a[S_KIND], s.a[S_STATE] = (near(v) % 256 if on(n) else v for n, v in (('live', 1), ('kind', 2), ('state', 4)))
        for at, x, n in ((S_NAMING, s.t, 't'), (S_NAMING2, s.t2, 't2'), (S_DESC, s.r, 'r'), (S_DESC2, s.r2, 'r2'), (S_PERIOD, s.period, ''), (S_REPORT, s.report, '')): s.lay(at, None if on(n + 'gone') else x)
        if on('beyond') and N < 128: s.put(S_DESC + 8 + HEAD + EK * N, s.ek)
        if on('slot'): at = pick([S_NAMING, S_NAMING, S_NAMING2, S_DESC, S_DESC2, S_PERIOD, S_REPORT]); n = int.from_bytes(s.a[at:at + 8], 'little'); s.put(at, le(8, pick([1, 2 ** 64 - 1, 32769, 32770, DESC + 1, DESC + 2, near(n), n - 1, n + 2 ** 56, n + 2 ** 32])))
    def put(s, at, x): s.a[at:at + len(x)] = x
    def lay(s, at, x): room = {S_PERIOD: 72, S_BOUND: 128, S_BOUND2: 128, S_REPORT: 256 + PK, S_NAMING: 32768, S_NAMING2: 32768}.get(at, DESC); s.put(at, le(8, 0) if x is None else le(8, len(x) + 1) + x[:room])
    def frame(s, e, n, m, tag=b''): s.put(S_HEAD, bytes([e, R.randrange(8)]) + (tag or (le(8, s.o) + bytes(8) if Q else le(8, near(s.d) if s.on('number') else s.d) + le(8, s.o))) + le(4, n + s.on('n')) + le(4, m - s.on('m')))
parts = dict(text='text text text text text key sizes sizes full renamed renamed groups tgone slot th number me late'.split(), desc='keys keys head desc rgone mykey beyond'.split(), other='both both text2 keys2 keys2 head2 desc2 t2gone r2gone key key family owner others others late'.split(),
    id='index idtext idmark id'.split(), file='filehead filehead filename filemark file want me number'.split(), time='period periodgone clock task task edge edge edge'.split(), slot='full live kind state entry entry n m more'.split(),
    test='renamed report reportgone reportname reportword line line'.split())
seen, bad, large = Counter(), 0, [(2 ** 25, 0), (2 ** 25 + 1, 0), (0, 2 ** 24 + 64), (0, 2 ** 24 + 65)]
def fail(*x): global bad; bad += 1; print('FAIL', *x, flush=True)
def call(what, e, a, inp=b'', msg=b'', priv=b'', coins=b'', may=(), want=None):
    x = bytes([e]) + b''.join(le(4, len(y)) + bytes(y) for y in (a.a[:a.len].ljust(a.len, b'\0'), inp, msg, priv, coins)); [p.send(x) for p in [old, *new.values()]]; o = old.get(); no = len(o[0]) == 1 and o[0][0] > 15 and not o[1]
    seen[what, 'no' if no else o[0][0] if e else 1] += 1
    if want is not None and not no and o[:2] != want: fail('the reference differs from Python', what)
    for b, p in new.items():
        y = p.get(); ok = y and y[:2] == o[:2] and any(y[2] == b''.join(may[:i]) for i in range(len(may) + 1))
        if not ok: fail(b, what, 'ends' if not y else (y[0][:8].hex(), len(y[0]), len(y[1]), len(y[2])), o[0][:8].hex(), len(o[0]))
        if not y: sys.exit(1)
    return o[0]
def shows(f, n, h, cuts): return [] if len(f) != n + 64 else [b'\1'] + [f[i:j] for i, j in cuts] if f[n:] == h(f[:n]) else [b'\0']
def one(i, fix=None):      # fix: a change that each kind of call gets once
    kinds = ['hash', 'ending', 'place', 'valid', 'young', 'naming', 'committee', 'keygen', 'batch', 'leave', 'join', 'begin', 'test', 'frame'] + ['naming'] * 4 + ['young', 'committee', 'keygen', 'test', 'frame'] + ['batch', 'leave', 'join'] * 2 + ['share', 'poll', 'answer', 'nonce'] * Q; k = kinds[i % len(kinds)]
    from_ = dict(place='id', valid='desc', naming='text', committee='text desc', keygen='text desc id time other', batch='id file time', leave='text other id file time', join='text desc other id time', begin='slot text',
        test='slot text desc test', frame='slot', share='file slot', poll='slot test text').get(k, 'slot').split(); e = dict(keygen=1, batch=2, leave=3, join=4).get(k, 4)
    ch = {pick(parts[pick(from_)]) for _ in range(0 if fix else pick([0, 1, 1, 1, 2, 3]))} | {fix}; s = Case(e, ch)
    while fix == 'short' and k == 'share' and s.name[63] != s.want[0]: s = Case(e, ch)
    on = s.on; a = s; s.len = SHEET if not chance(.01) else pick([SHEET - 1, SHEET + 1, ML - 1, 0]); size = lambda *n: pick(n) if chance(.1) else n[0]
    if fix in (SHEET - 1, SHEET + 1, ML - 1, ML): s.len = fix
    if fix == 'cut': s.put(S_NAMING, le(8, len(s.t)))      # the last byte of the file stands behind its end
    if fix == 'above': s.put(S_PERIOD, le(8, 2 ** 56))
    if fix in (S_NAMING, S_NAMING2, S_DESC, S_DESC2, S_PERIOD, S_REPORT): s.a[fix + 7] = 1
    sid = shows(s.id, EK + SK + 65 + ML, sha, [(0, EK), (EK + SK, EK + SK + 65 + ML)]); sf = shows(s.file, FP + FS, (lambda x: sha(s.mark + sha(x))) if Q else sha, [(0, FP)])
    if k == 'hash': x = [rb(pick([0, 1, 71, 72, 73, 144, R.randrange(700)])) for _ in range(4)]; call(k, C_HASH, a, *x, want=[sha(x[0] + x[1]), sha(x[2] + x[3])])
    if k == 'ending':
        f, x = pick([b'\0', b'\1', b'\0', b'\1', b'\2', b'', b'\0\0']), rb(R.randrange(300)); f = b'' if fix == 'short' else b'\1' if fix else f; h = sha(s.mark + sha(x)) if f == b'\1' else sha(x); y = pick([h, h, bend(h), b'', sha(x)])
        call(k, C_ENDING, a, f, b'', x, y, [bytes([y == h])], [bytes([y == h]), h])
    if k == 'place': call(k, C_PLACE, a, priv=s.id, may=sid)
    if k == 'valid': call(k, C_VALID, a, msg=pick([s.r[HEAD:]] * 9 + [b'', b''.join(pool[:128]), b''.join(pool[:129])]))
    if k == 'young':
        life, b, w = pick([0, 1, 60, 3600, 2 ** 30, 2 ** 30 + 1, 2 ** 64 - 1]), R.randrange(2 ** 20), s.now; age = pick([0, 1, life - 1, life, life // 2, 1024, 1023, -1, 3000]); t = pick([age, age, age + 1, age + 2, age + 1 + age // 1024, age + 2 + age // 1024, life, 0])
        call(k, C_YOUNG, a, (le(8, w + t * 10 ** 9 + pick([0, 0, -1, 1, 10 ** 9 - 1])) + le(8, b + age) + le(8, life) + le(8, b) + le(8, w) + b'\0')[:size(40, 39, 41)])
    if k in ('naming', 'committee'): call(k, globals()['C_' + k.upper()], a)
    if k in ('keygen', 'batch', 'leave', 'join'):
        c = s.c2 if e == 4 else s.c; f, N = c[1] % 64, c[2] % 129; low = max(c[0], 2 * f + 1) if Q else 2 * f + 1; n = R.randint(min(low, N), N); kap = pick([1, 2, 2, 3] if Q else [2, 2, 3]); w = R.randint(min(low, n), n)
        if fix == 'full': n = w = N
        h = bytearray([32, kap, w, n])
        z = chance(.3)
        if on('task') and not z: j = R.randrange(4); h[j] = pick([near(h[j]), near(h[j]), 0, 1, low - 1, N + 1, 128, 129, 2 * (f + kap) - 2, 2 * (f + kap) - 1, 36, 30, 200]) % 256
        if on('edge'): j, v = pick([(0, 31), (0, 33), (1, 0), (1, 1), (2, low - 1), (2, n + 1), (3, low - 1), (3, low), (3, N + 1), (3, 2 * (f + kap) - 2)]); h[j] = v % 256
        inp = rb(pick([0, 70])) if e == 1 else s.name + h + bytes(R.randrange(pick([128, 256])) for _ in range(h[3])) + s.pk * (e > 2)
        if on('task') and z: inp = pick([inp[:-1], inp + b'\0', inp[:67], inp[:68], inp[:63]])
        s.frame(near(e) % 256 if chance(.02) else e, len(inp), len(s.want)); o = call(k, C_START, a, inp, s.want * Q, s.id, s.file * (e == 2 or chance(.5)), sid + sf)
        if o[0] == 2:
            at = 1 if Q else 66; z = pick([''] * 4 + ['yes', 'b', 'bgone', 'c', 'cgone', 'swap', 'last', 'last']); s.ch.add(z); q = [o[at:at + 64], o[at + 64:at + 128]]
            if z == 'last': j = R.randrange(2); q[j] = q[j][:63] + bytes([q[j][63] ^ 1])
            s.put(S_YES, bend(o[at + 128:at + 192])[:64] if z == 'yes' else o[at + 128:at + 192]); s.lay(S_BOUND, s.closed(q[z == 'swap'], 'b')); s.lay(S_BOUND2, s.closed(q[z != 'swap'], 'c'))
            call(k + ', after yes', C_START, a, inp, s.want * Q, s.id, s.file, sid + sf)
    if k in ('begin', 'test', 'poll', 'share'):
        line = b'test of sharing %d %s %s\n' % (s.d, s.name.hex().encode(), s.th.hex().encode()); msg = line if k == 'test' or chance(.2) else pick([b'm', rb(R.randrange(200)), b'', b'test of sharin', b'test of sharing', b'Test of sharing 1'])
        if on('line'): msg = pick([bend(line), line.upper(), line[:15], line + b'\n', line.replace(b' %d ' % s.d, b' %d ' % s.o), line.replace(b' ', b'  ', 1)])
        A = bytes(pick([0, 0, 255, R.randrange(256)]) for _ in range(16)) if chance(.8) else pick([bytes(16), b'\xff' * 16]); e = 15 if k == 'poll' else pick([15, 16]) if k == 'share' else 7; e = pick([7, 15, 16, 5, 12, 6, 8, 14, 17]) if on('entry') else e; e = {'short': 16, 'above': 17}.get(fix, e)
        x = (bend(sha(b'\0\0' + msg)) if chance(.05) else sha(msg) if chance(.03) else sha(b'\0\0' + msg)) + msg
        inp = (s.name + A + s.want + b'\0')[:size(144, 143, 145)] if e == 15 else s.name + rb(size(0, 9)) if e == 16 or k == 'share' else (rb(16) + A + rb(9))[:size(40, 32, 31, 0)]; x = s.want if e == 16 or k == 'share' and e != 15 else x
        if fix == 'short': inp = inp[:63]
        elif chance(.03): inp, x = inp[:63], x if chance(.5) else inp[63:64] + x[:-1]
        s.frame(e, len(inp), len(x)); x += b'\0' * on('more')
        if k == 'share': call(k, C_SHARE, a, b'', inp + x, s.file, may=sf)
        else: call(k, C_REQUEST, a, b'', inp + x if Q else msg)
    if k == 'frame':
        e = pick([R.randrange(19)] * 4 + [16, 7, 255]); inp, m = rb(pick([0, 0, 5, 300])), rb(pick([0, 0, 64, 99])); tag = rb(16); s.frame(e, len(inp), len(m), tag); no = pick([0, 1, 1, 2 ** 40, 2 ** 56]); key = rb(size(64, 63, 65))
        if Q:
            s.put(S_TAG, bend(tag)[:16] if chance(.2) else tag); s.put(S_COUNT, le(8, no)); s.put(S_WHO, rb(73)); s.a[S_HEAD + 1] = size(s.a[S_HEAD + 1], 7, 8, 255)
            if large and not V and ch == {None} and len(key) == 64 and s.len == SHEET: big = large.pop(); no = 1; s.put(S_COUNT, le(8, no)); s.a[S_HEAD + 1] = 0; inp, m = bytes(big[0]), bytes(big[1]); s.put(S_HEAD + 18, le(4, big[0]) + le(4, big[1]))
            g = dig(s.a[S_HEAD:S_HEAD + 26] + inp + m); t = mac(key, b'\0' + s.mark + s.a[S_WHO:S_WHO + 73] + le(8, no) + g); u = bend(t) if chance(.1) else t
            o = call(k, C_FRAME, a, u, inp + m, key, may=[bytes([u == t])])
            if o[0] < 16 and (o[1:] != g or u != t): fail('the reference differs from Python in a tag')
        else: call(k, C_FRAME, a)
    if k == 'answer':
        key, inp, m = rb(size(64, 63)), rb(size(69, 68, 70)), rb(pick([0, 1, 131, 900])); s.put(S_CHAIN, rb(64)); s.put(S_WHO, rb(73))
        c = sha(s.a[S_CHAIN:S_CHAIN + 64] + inp[:64] + dig(inp[64:] + m)); t = mac(key, b'\1' + s.a[S_WHO:S_WHO + 73] + c); call(k, C_ANSWER, a, inp, m, key, may=[t], want=[b'\1' + c + t, b''])
    if k == 'nonce': key, inp, c = rb(size(64, 65)), rb(size(17, 16)), rb(size(64, 0)); t = mac(key, inp + c)[:32]; call(k, C_NONCE, a, inp, b'', key, c, [t], [b'\1' + t, b''])
fixes = [SHEET - 1, SHEET + 1, ML - 1, ML, 'full', S_NAMING, S_NAMING2, S_DESC, S_DESC2, S_PERIOD, S_REPORT, 'short', 'above', 'cut', 'cut', 'headless']
for i in range(count):
    one(i, fixes[i // 40] if i < 40 * len(fixes) else None)
    if bad > 4 or bad and os.environ.get('FIRST'): break
need = [(k, 1) for k in 'hash ending place valid young naming committee batch'.split()] + [(k + x, v) for k in ('keygen', 'leave', 'join') for x, v in (('', 2), (', after yes', 1), (', after yes', 2))] + [('begin', 2), ('test', 2)] + \
    [('frame', v) for v in ((1, 2, 3, 4, 5, 6, 7) if Q else (1, 2, 5, 6, 7))] + [('begin', 1), ('test', 3), ('poll', 4), ('share', 1), ('answer', 1), ('nonce', 1)] * Q
lack = [x for x in need if not seen[x] and count >= 4000]; n = sum(seen.values()); no = sum(v for k, v in seen.items() if k[1] == 'no')
print('ok  ' if not bad and not lack else 'FAIL', n, 'calls,', n - no, 'taken, on', ' '.join(builds) + ',', bad, 'differ', *lack); sys.exit(bool(bad or lack))
