# Links a signer under the interface of ../../device-kit/signer.h, with its self-tests, compares its bytes with the reference signer and counts cycles.
# The firmware around it is bare.c of the kit or the wallet shell. Products go to ./build.
import os, sys, struct, random, subprocess as sp
import numpy as np
from blake3 import blake3
DEV = os.path.dirname(os.path.abspath(__file__)); SHARED = os.path.dirname(os.path.dirname(DEV)); SIGN = SHARED + '/../signing'
sys.path.insert(0, SHARED + '/device-shell')
import shell
from shell import kit, em
NET = shell.w.CHAINID; IV = struct.pack('<8I', 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
words = lambda b: ','.join(map(str, struct.unpack('<%dI' % (len(b) // 4), b)))

def chain(f):   # the name of a build in the first form: keyed calls over the image
    d = IV
    for i in range(0, len(f), 64): d = blake3(f[i:i + 64], key=d).digest()
    return d
plain = lambda f: blake3(f).digest()   # and in the second form and suite K

def library():
    if not os.path.exists('build/b3-pic/libb3.a'):
        os.makedirs('build/b3-pic', exist_ok=True); B = os.environ['BLAKE3']
        em.sh('cd build/b3-pic && for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S blake3_sse41_x86-64_unix.S blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do gcc -O3 -fPIC -c %s/$f; done; ar rcs libb3.a *.o' % B)
    return '-I%s build/b3-pic/libb3.a' % os.environ['BLAKE3']

class Signer:
    """src, kernels, flags: the device code. ref: include folders of the reference signer; par: its parameter set. name: how the build is named.
    first: the reply has a long nonce search in round 0; tail: bytes after the last nonce; cut: bound on the last search; kat: columns of the known answer."""
    def __init__(s, label, src, kernels, flags, ref, par, name, first, tail, cut, kat, hidden='', stack=2048):
        s.label, s.src, s.kernels, s.flags, s.par, s.name, s.first, s.tail, s.cut, s.kat, s.hidden, s.stack = label, src, kernels, flags, par, name, first, tail, cut, kat, hidden, stack
        s.mark = 64 if 'rerun' in src else 42   # where the known answer starts
        s.include = ref; s.ref = 'build/reference-' + label
        if not os.path.exists(s.ref): em.sh('g++ -std=c++17 -O2 -march=native -w %s %s %s/wallet_reference.cpp -o %s %s' % (hidden, ' '.join('-I' + r for r in ref), DEV, s.ref, library()))
    def reference(s, rows):
        """rows of (seed, message, noise, build name, word) -> rows of (key, signature, valid)"""
        o = sp.run([s.ref, NET.hex(), *map(str, s.par)], input='\n'.join(' '.join(x.hex() for x in r) for r in rows), text=True, capture_output=True, check=True).stdout
        return [(bytes.fromhex(a), bytes.fromhex(b), int(c)) for a, b, c in map(str.split, o.splitlines())]
    def known(s):
        """Flags of the self-test: of 24 fixed messages the one whose searches end soonest on this network, and the answer to store."""
        memo = 'build/%s-%s.kat' % (s.label, NET.hex()[:8])
        if not os.path.exists(memo):
            z = bytes(32); aux = s.aux(s.reference([(z,) * 5])[0][0], z)
            def run(k):
                o = em.run(s.link([kit.KIT + '/bare.c'], False, '-DKATSHOW -DKAT=%d -DKM=%d' % (s.kat, k), '-kat')[0], kit.request(1, z, aux=aux))
                m = o['marks']; i = [x[0] for x in m].index(s.mark)
                return m[i + 1][1] - m[i][1], k, o['out'][0x11000:0x11010]
            _, k, a = min(run(k) for k in range(24 if s.cut else 1)); open(memo, 'w').write('-DKAT=%d -DKM=%d -DKATV=%s' % (s.kat, k, words(a)))
        return open(memo).read()
    def options(s, kat, flags): return '%s -DFRAME -DWALLET -DCK=256 -DAUX=%d -I%s -DNETW=%s %s ' % (s.flags, len(s.aux(NET, NET)), kit.KIT, words(NET), flags) + (s.known() if kat else '-DKATV=0')
    def seal(s, e):
        """Stores the digest of the image after its end, and returns the name of the build."""
        end = shell.symbols(e)['etx'] - 0x08000000; image = em.image(e)[1]; bid = s.name(image[:end])
        d = bytearray(open(e, 'rb').read()); at = d.find(image[:256]) + end; d[at:at + 16] = bid[:16]; open(e, 'wb').write(d); return bid
    def link(s, around, kat=True, flags='', tag=''):
        """The signer with the given sources around it, such as bare.c"""
        ld = 'build/wallet-%d.ld' % s.stack; t = open(DEV + '/wallet.ld').read(); assert 'STACK;' in t; open(ld, 'w').write(t.replace('STACK;', '%d;' % s.stack))
        e = em.build('build/%s%s%s.elf' % (s.label, '-k' * kat, tag), [s.src, s.kernels, DEV + '/wallet.c', *around, *kit.BASE], s.options(kat, flags), ld)
        return e, s.seal(e)
    def wallet(s, kat=True, flags='', tag='', ram=65536):
        """The signer inside the wallet shell, with the shell's transparent signer. Its code and tables are linked first, so that the last hash of the code can stop at their end."""
        bid = []; e = shell.build('build/%s%s-wallet%s.elf' % (s.label, '-k' * kat, tag), [s.src, s.kernels, DEV + '/wallet.c'], '-DSIGNER_TESTS -DSTACK_IN_WORK ' + s.options(kat, flags),
                                  shell.LANE_IN_WORK, ram, lambda e: bid.append(s.seal(e)), shell=flags * ('ifcvt' in flags), first=[s.src, s.kernels])
        return e, bid[0]
    def aux(s, key, word): return key + word * bool(s.hidden)
    def tries(s, sig):
        end = len(sig) - s.tail
        return [int.from_bytes(sig[32:35], 'little') + 1 if s.first else 0, int.from_bytes(sig[end - 3:end], 'little') + 1 if s.cut else 0]
    def measure(s, e, bid, request, reply, runs=16, sample=16000, show=''):
        """request(seed, noise, key, word, i) -> (input, message, signing seed, word); reply(output) -> signature. Emulates some runs, fits a fixed part and the cost of a try, and applies the nonces of many reference signatures."""
        R = random.Random(1).randbytes; zero = bytes(32); rows, ins = [], []
        for i in range(runs):
            seed, noise, word = R(32), R(32), R(32) if s.hidden else zero
            key = s.reference([(seed, zero, zero, zero, word)])[0][0]; inp, msg, sd, word = request(seed, noise, key, word, i); rows.append((sd, msg, noise, bid, word)); ins.append(inp)
        ref = s.reference(rows); A, y, hashing, equal = [], [], [], 0
        for i, (inp, (key, sig, ok)) in enumerate(zip(ins, ref)):
            if i == 0: os.environ['WS'] = '1'
            o = em.run(e, inp); os.environ.pop('WS', None)
            if i == 0: first = o
            equal += ok and reply(o)[:len(sig)] == sig; A.append([1] + s.tries(sig)); y.append(o['marks'][-1][1]); hashing.append(sum(o['fn'].get(f, 0) for f in ('hc', 'b3_short', 'b3_compress')))
        c = np.linalg.lstsq(np.array(A, float), np.array(y, float), rcond=None)[0]; miss = max(abs(np.array(A) @ c - y))
        N = [[1] + s.tries(r[1]) for r in s.reference([(R(32), R(32), R(32), zero, R(32)) for _ in range(sample if s.cut else 1)])]; T = sorted(c @ x for x in N)
        worst = c @ [1, 28 * 2 ** s.first * bool(s.first), s.cut]; n = len(T); m = sum(T) / n; s.mean = m
        s.hashing = np.linalg.lstsq(np.array(A, float), np.array(hashing, float), rcond=None)[0] @ np.mean(N, 0) / m
        print('%s %s | bytes %d equal %d of %d | M cycles: fixed %.1f (fit within %.2f), mean %.1f p99 %.1f, at the bounds %.0f | slow flash x%.2f | s at 64 MHz + 12%%: %.1f, slow flash %.1f | flash %d'
              % (s.label, show, len(ref[0][1]), equal, runs, c[0] / 1e6, miss / 1e6, m / 1e6, T[99 * n // 100] / 1e6, worst / 1e6, first['waits'][1], m * 1.12 / 64e6, m * 1.12 * first['waits'][1] / 64e6, first['flash']), end=' ')
        return first

def bare(s, kat=True, **k):
    """Under bare.c. RAM: static, and the depth of the stack."""
    e, bid = s.link([kit.KIT + '/bare.c'], kat, '', '-bare'); msg = lambda i: bytes([i]) * 32
    o = s.measure(e, bid, lambda seed, noise, key, word, i: (kit.request(1, seed, msg(i), noise, aux=s.aux(key, word)), msg(i), seed, word), lambda o: o['out'], show='alone' + ', known answer' * kat, **k)
    z = bytes(32); e, _ = s.link([kit.KIT + '/bare.c'], kat, '-DNOSW', '-depth'); print('RAM %d + stack %d' % (o['ram'], em.run(e, kit.request(1, z, aux=s.aux(z, z)))['stack']), flush=True)

def traces(s, n=4):
    """Addresses and branches over n keys, with the challenges held fixed"""
    e, _ = s.link([kit.KIT + '/bare.c'], False, '-DFIXC=1', '-trace'); R = random.Random(2).randbytes; z = bytes(32); seen = set(); os.environ['TR'] = '1'
    for _ in range(n): seed = R(32); o = em.run(e, kit.request(1, seed, z, R(32), aux=s.aux(s.reference([(seed, z, z, z, z)])[0][0], z))); assert o['cnt'][0] == 0; seen.add(tuple(o['trace']))
    del os.environ['TR']; print(s.label, '| distinct traces over', n, 'keys:', len(seen), flush=True)

def signing_seed(seed):   # the seed that the shell hands to the signer of single account 0
    w = shell.w; return w.H(31, w.H(208, w.L(87, seed), 0, 0), 5, w.ALG)

def payment(s, e, seed, noise, word, i):
    d = shell.Device(e, seed); q, msg = d.payment(i, s.aux(d.key, word)); return shell.image(q, seed, noise=noise), msg, signing_seed(seed), word if s.hidden else blake3(b'LS-AES request' + q).digest()

def sized(s, kat=True, flags='', tag=''):
    """The wallet, linked into the RAM that it needs: (image, name, RAM in use while signing, RAM allotted)"""
    z = bytes(32); e, _ = s.wallet(kat, flags + ' -DMEASURE -DNOSW', '-depth'); o = em.run(e, payment(s, e, z, z, z, 0)[0]); y = shell.symbols(e)
    lane = shell.run(e, shell.w.ask(1, shell.Device(e, z).acct.card, shell.w.Section(7, 9, [z[1:] + b'\1'], [], ks=[0]).wire()), z); assert lane['code'] == 0   # the transparent signer needs stack too
    static = y['_bss_end'] - y['_ram']; ram = static + (max(o['cnt'][0], o['cnt'][2], lane['cnt'][2]) + 127 + 128) // 128 * 128
    return (*s.wallet(kat, flags, tag, ram), static + o['cnt'][2], ram)

def whole(s, kat=True, **k):
    """From reset to the last wipe, on the default payment of the shell."""
    e, bid, used, ram = sized(s, kat); z = bytes(32); d = shell.Device(e, z)
    o = em.run(e, shell.image(d.payment(0, d.key + z * (not s.hidden))[0], z)); assert not shell.split(o['cnt'], o['out'])[2], 'aux of the wrong length'
    o = s.measure(e, bid, lambda seed, noise, key, word, i: payment(s, e, seed, noise, word, i), lambda o: shell.split(o['cnt'], o['out'])[2], show='wallet' + ', known answer' * kat, **k)
    m = o['marks']; more = ''
    if s.mark == 64:   # schedule S: a reply at a fixed time must allow for a rerun of the longest stage (marks 60 to 67; 62 and 65 are searches)
        at = [x for x in m if 60 <= x[0] <= 67 or x[0] == 45]; more = ' | with a rerun of the longest stage %.0f M' % ((s.mean + max(b[1] - a[1] for a, b in zip(at, at[1:]) if a[0] not in (62, 65))) / 1e6)
    print('RAM in use %d allotted %d | before the signer %.1f M | BLAKE3 compressions %.0f%% of the mean%s' % (used, ram, dict(m)[74] / 1e6, 100 * s.hashing, more), flush=True)

def signers():
    """label -> constructor"""
    P, C, T, FL = DEV + '/../suite-p', DEV + '/../suite-c', SIGN + '/aes-signature-residue-tail', SIGN + '/aes-proof-signature-flat-design'
    base = '-DARM -Wno-incompatible-pointer-types -I%s -I%s ' % (DEV, em.HERE); whole = base + '-Wa,-defsym,WHOLE=1 '; k24 = DEV + '/kernels24.s'
    short, fast = [3328, 7, 8, 15, 5, 10, 6, 107, 5], [1024, 6, 8, 20, 5, 0, 9, 98, 5]; S = {}
    def first(label, src, flags, ref, off, name):
        for f, p in enumerate((short, fast)):
            l = '%s%d' % (label, off + 1 + f)
            S[l] = lambda l=l, f=f, p=p: Signer(l, src, k24, flags + '-DFAST ' * f, [ref], [off + 1 + f] + p, name, p[5], 128 * p[3] + 32 * p[7], (135000, 36000)[f], 512)
    first('', SIGN + '/aes-proof-signature-blake3/device/signer.c', whole, P, 80, chain)
    first('tested-', FL + '/faults/tested.c', base, C, 0, chain)
    first('rerun-', FL + '/faults/rerun.c', base, C, 0, chain)
    first('columns-', T + '/device/column_check.c', whole, P, 80, plain)
    for line in open(T + '/reference/formats.txt'):
        rel, *p = map(int, line.split()); f = p[0]
        if f not in (85, 86, 87, 89): continue
        def second(rel=rel, p=p, f=f):
            v = 'build/vectors-%d' % rel; kind = ('shown', 'hidden')[rel - 1]
            if not os.path.exists(v): em.sh('g++ -std=c++17 -O2 -march=native -w -I%s/reference %s/device/vectors_%s.cpp -o %s %s' % (T, T, kind, v, library()))
            open('build/p%d.h' % f, 'w').write(sp.check_output([os.path.abspath(v), str(f)], cwd=T + '/device', text=True))
            return Signer(str(f), '%s/device/%s.c' % (T, kind), '%s/device/kernels_k%d.s' % (T, 8 if p[3] == 8 else 16), whole + '-Ibuild -DPAR=p%d.h' % f, [T + '/reference', T + '/device'], p, plain, p[10],
                          2 * {8: 55, 16: 28, 24: 43}[p[3]] * p[9] + 8 * p[12], {85: 14600, 86: 31500, 87: 7100, 89: 50000}[f], 512, '-DHIDDEN=\'"hidden_outer.h"\' -DREL=relP5' * (rel == 2))
        S[str(f)] = second
    for f, p, x in (69, [864, 5, 8, 27, 6, 0, 0, 135, 5, 1], '-DFAST'), (71, [4352, 8, 8, 17, 6, 0, 0, 136, 5, 1], ''):
        S[str(f)] = lambda f=f, p=p, x=x: Signer(str(f), T + '/device/nonce_free.c', k24, whole + x, [T + '/nonce-free'], [f] + p, plain, 0, 0, 0, (512, 320)[f == 69], stack=2560)
    for p4 in 0, 1:   # hidden keys in suite C: h with self-tests, b without, s streamed
        for f, p in enumerate(([3072, 7, 16, 17, 6, 10, 2, 113, 7], [1536, 6, 16, 20, 6, 0, 1, 110, 7])):
            for kind in 'h', 'hs', 'b', 'bs':
                l = '%s%d' % (kind, 3 + f + 4 * p4)
                S[l] = lambda l=l, p4=p4, f=f, p=p, kind=kind: Signer(l, FL + '/device/hidden/signer.c', DEV + '/kernels%d.s' % (32 - 8 * p4), base + '-DP4=%d -DTESTS=%d -DSTREAM=%d ' % (p4, kind[0] == 'h', 's' in kind) + '-DFAST' * f, [C, DEV + '/..'],
                    [3 + f + 4 * p4] + p, chain if kind[0] == 'h' else lambda image: bytes(32), p[5], 8 * (19 - 4 * p4) * p[3] + 32 * p[7], (70000, 50300)[f], 512, '-DHIDDEN=\'"outer-compress.cpp"\' -DREL=relP%d' % (5 - p4))
    return S
