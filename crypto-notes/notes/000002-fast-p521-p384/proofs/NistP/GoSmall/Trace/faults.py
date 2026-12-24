#!/usr/bin/env python3
"""faults.py [PATTERN] (in the Lean package, after check.sh report): changes one line of the Go text at a time and says what refuses the change: the compiler (no Go), try.py or the lint."""
import collections, concurrent.futures, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, here + '/../gate'); from mutate import builds
src = os.path.realpath(here + '/../../../../go')
rules = [(r'\.secret\)', '.public)'), (r'\.public\)', '.secret)'), (r'secretOnce', 'publicOnce'), (r'publicOnce', 'secretOnce'), (r'!= nil', '== nil'), (r'== nil', '!= nil'), (r'0xff', '0x7f'),
         (r'digest, 32\)', 'digest, 16)'), (r'P384', 'P521'), (r'p384', 'p521'), (r'^\t+rand\.Read.*$', ''), (r'&nonce, &e', '&e, &nonce'), (r'bytes\.Clone\((\w+)\)', r'\1'), (r'!= k\.c', '== k.c'),
         (r'f\.add\(', 'f.sub('), (r'f\.sub\(', 'f.add('), (r'f\.mul\(', 'f.add('), (r'f\.sqr\(', 'f.mov('), (r'f\.mov\(', 'f.sqr('), (r'\+ ?1\b', '+2'), (r'- ?1\b', '-0'),
         (r'\belem\(0\)', 'elem(1)'), (r'\belem\(1\)', 'elem(0)'), (r'\bx1\b', 'x2'), (r'\by2\b', 'y1'), (r'0x36', '0x37'), (r'pads\[0\]', 'pads[1]'), (r'&g\.k', '&g.v'), (r'\bnil\)', 'v)'),
         (r'^\t+g\.[\w.]+\(.*\) *$', ''), (r'^\t+clear\(.*$', ''), (r'started', 'offset'), (r'offset', 'started'), (r'!= 4', '!= 5'), (r'\bonce\b', 'secret'), (r'\bex\b', 'ey'), (r'\bux\b', 'vx'), (r'\bgx\b', 'lx'), (r'powers', 'scale'), (r'made\[0\]', 'made[1]'), (r'\bzero\b', 'one'), (r'\bone\b', 'zero'), (r'== 1', '== 0'), (r'== 0', '== 1'), (r'\btrue\b', 'false'), (r'\bfalse\b', 'true'),
         (r'&r\b', '&s'), (r'&s\b', '&r'), (r'c\.n\.', 'c.p.'), (r'c\.p\.', 'c.n.'), (r'\|\|', '&&'), (r'2\*', '3*'), (r'i%2', 'i%1'), (r'i/2', 'i/3'), (r'>= ', '> '), (r' < ', ' <= '),
         (r'\blo\b', 'hi'), (r'\bx\.at', 'y.at'), (r'\ba\.at', 'b.at'), (r', 0\)', ', 1)'), (r', 1\)', ', 0)'), (r'secret \{', '!secret {'), (r'^\t+f\.\w+\(.*\)( *//.*)?$', '')]
inside = re.compile(r'^func (\((f|c|k|s|v|g|w) \*?(frame|curve|PublicKey|PrivateKey|vec|field\d+|planes|pairs|trios|words384|shape|generator|work)\) (?!digits|standard|leftmost|woven)|\(w \*words\) draw|(sum|sumOnce|order|raw|toDER|New\w+|Verify\w+|ParsePrivateKey|GenerateKey|curveOf)\()')
OWN = {'planes.go': 'Narrow|Wide', 'avx2_amd64.go': 'Pairs', 'trios_arm64.go': 'Trios', 'words_arm64.go': 'Six', 'p384.go': 'P384', 'p521.go': 'P521', 'comb.go': 'Words|P384Wide|P521Trios'}      # the forms that are tried; else Words
out = []
for f in ['ecdsa.go', 'ecdh.go', 'der.go', 'field.go', 'nonce.go', *OWN]:
    lines, on = open(f'{src}/{f}').read().split('\n'), False
    for i, l in enumerate(lines):
        if l.startswith('func '): on = bool(inside.match(l))
        if not on or l.strip().startswith('//'): continue
        code = l.split('//')[0]
        if l.startswith('func '):
            if not l.endswith('}'): continue
        for a, b in rules:
            head = code.index('{') if l.startswith('func ') else 0
            m = code[:head] + re.sub(a, b, code[head:], count=1)
            if m != code: out.append((f, i, l, m))
# texts that the interpreter could misread: the start of a line, and what takes its place; … stands for the line
work, scratch = 'w := k.c.secret.work.Get().(*work); w.set(5, words{1}); k.c.secret.work.Put(w)', 'sc := k.c.scratch.Get().(field); sc.set(9, *new(words).setLimbs(&k.d)); k.c.scratch.Put(sc)'
bytes_, parsed, made, left, half, r = 'return k.ECDHBytes(peer', 'return c.parsePrivateKey(d) //', 'return k, nil', 'c.leftmost(nonce', 'half := c.n.mul(nonce', 'r := c.n.reduce(&x)'
after = lambda x: f'k, err := c.parsePrivateKey(d); if err == nil {{ {x} }}; return k, err'
top = lambda x: ('const wiped', x + '; …')
for a, b in [('s.add(&s, e)', '… // the control: no change'), ('f.clear()', 'p.work.Put(f); f = p.work.Get().(*work); …'), ('u.add(k, &p.started)', 'p.work.Put(f); f = p.work.Get().(*work); …'),
        (half, 'var false bool; false = true; …'), ('q[0] = byte(', 's := 6; q[0] = 16 << s >> (s + 2); _ = failed'), ('q[0] = byte(', 'k4 := 10; q[0] = 1 << k4; _ = failed'),
        ('d[0] &= 0xff', 'd[0] &= 0xff >> (8*c.size - c.bits) * 2 / 2'), ('d[0] &= 0xff', 's := 1; d[0] &= 0xff << s >> (s + 8*c.size - c.bits)'), ('return signature, nil', 'var bad *remark; return signature, bad }; type remark struct{}; func (*remark) Error() string { return ""'),
        top('var madeSeed = standard'), top('var tweaked = Implementation()'), top('func hashReset() words { return words{} }'), top('func waits() {}'), top('func same(a, b any) {}'), top('func many(int) {}'),
        top('func (w *work) clear() {}'), top('func init() { head = vec{0, 4} }'), top('func max(a, b int) int { return b }'), ('f()', ''),
        ('f.clear()', 'w := c.public.work.Get().(*work); copy(w.digits[:], f.digits[:]); c.public.work.Put(w); …'), ('g.pads = c.first', '…; clear(c.first[0][:])'),
        ('nonce.setLimbs(&key.x)', 'nonce.setLimbs(&key.d).fillBytes(data[1 : 1+size])'), (bytes_, 'defer func() { k.x = limbs{} }(); …'), ('secretly(func() { d = make', 'd = k.scalar(make([]byte, k.c.size))'),
        ('f = s.work.Get()', '…; s.work.Put(f)'), ('s.work.Put(f)', '…; …'), ('unpin(around)', '_ = around'), ('around = pin()', ''), ('first()', 'unpin(pin()); h := pin(); first(); unpin(h)'), ('around = pin()', 'procPin()'),
        ('var nonce words', '…; rand.Read(random)'), ('f.nonce(', '…; k.scalar(f.data[:k.c.size])'), ('rand.Read(random)', 'k.point(); …'),
        ('if peer.Curve() != k.c.ecdh {', 'if c := peer.Curve(); c != ecdh.P384() && c != ecdh.P521() {'), ('s.add(&s, e)', 'e.add(&s, e); s = *e'), (r, '…; f.k[0] = 7'),
        ('g.pads = c.first', 'g.k[0] = 7; g.setKey()'), ('f.clear()', '…; f.k[63] = 1'), ('k := &PublicKey{c: c, q: q', 'k := &PublicKey{c: c, shape: s}'), ('return c.parsePrivateKey(d)', 'return c.parsePrivateKey(d[1:])'),
        ('if failed == 1 {', 'if failed == 1 { return secret, nil }; …'), ('y.halve(', 'x.halve(&k.c.p.m)'), ('g.mov(zs, one)', 'for i := range 2 { if i == 0 { continue }; … }'),
        ('if len(digest) == 0 || len(signature)', 'if len(digest) == -1 || len(signature) != 2*c.size {'), (left, 'defer nonce.add(nonce, e); …'), ('r.fillBytes(signature', 'signature = f.data[:2*c.size]; …'),
        ('defer s.work.Put(to)', 'defer c.public.work.Put(to)'), ('var r, s words', '…; c.bits = 0'), (r, '…; c.half = r'), ('cb.entry = len(cb.tables[0])', '…; cb.shape = c.public'),
        ('*g = generator{h: g.h}', 'clear(g.k[:])'), ('k.x.setWords(', ''), ('f.next += n', 'true := false; if true { return vec{} }; …'), ('failed = u.isZero()', 'if u == x { failed = 1 }'),
        # time in the exported functions, and what the constructors leave in the key
        (bytes_, '_ = k.Bytes()[1] >> k.Bytes()[0]; …'), ('clear(d)', '_ = d[1] >> d[0]; …'), (bytes_, 'if k.Bytes()[0]&1 == 1 { k.c.n.reduce(new(words).setLimbs(&k.d)) }; …'),
        (bytes_, 'k.c.n.inverse(new(words).setLimbs(&k.d), true); …'), ('if k.key == nil {', '_ = k.Bytes()[1] >> k.Bytes()[0]; …'),
        ('secretly(func() { d = make', 'secretly(func() { d = make([]byte, k.c.size) }, func() { k.scalar(d); _ = d[1] >> d[0] })'), ('w.setBytes(b[:])', '_ = b[1] >> b[2]; …'),
        ('f.set(powers.at+1, *factor)', 'c.p.inverse(factor, true); …'), ('f.mul(powers.elem(1), powers.elem(1), powers.elem(0))', '…; w := f.get(powers.at); c.p.inverse(&w, true)'),
        (parsed, after('clear(k.c.first[0][:])')), (parsed, after('clear(k.c.first[1][:])')), (parsed, after('k.key = &key.PublicKey')), (parsed, after('k.q = []byte{4}')), (parsed, after('k.standard = key')),
        (parsed, after('k.made[0].Do(func() {})')), (parsed, after(scratch)), (made, scratch + '; …'), (made, 'clear(k.c.first[0][:]); …'), (made, 'k.q = nil; …'), (made, 'k.made[1].Do(func() {}); …'),
        ('w.setBytes(b[:])', 'clear(b[1:]); …'), ('s.digits(digits', 's.digits(digits[i*c:i*c+c], s.u, i%a.count, secret && !s.once)'),
        ('f.clear()', '…; if n, ok := f.field.(interface{ negate(vec, []uint16) }); ok { n.negate(vec{4, 8}, f.digits[:8]) }'),
        (bytes_, 'x, err := k.ECDHBytes(peer.Bytes()); ' + work.replace('secret', 'secretOnce') + '; return x, err'), ('if k.key == nil {', work + '; …'),
        ('signature, err = k.signWith(', 'unpin(nil); sc := k.c.scratch.Get().(field); sc.set(9, k.c.n.reduce(&nonce)); k.c.scratch.Put(sc); pin(); …'), (bytes_, scratch + '; …'),
        ('if len(digest) == 0 || len(signature)', '_ = signature[0]; …'),
        # secrets behind the length of a result, and in garbage
        ('r.fillBytes(signature', 'signature = make([]byte, 3*c.size); k.scalar(signature[2*c.size:]); signature = signature[:2*c.size]; …'),
        ('r.fillBytes(signature', 'signature = make([]byte, 3*c.size); k.scalar(signature[:c.size]); signature = signature[c.size:]; …'),
        (left, '…; bytes.Clone(g.data[:size])'), (left, '…; copy(make([]byte, size), g.data[:size])'), (left, '…; var u [66]byte; copy(u[:], g.data[:size])'),
        (r, '…; p := &PrivateKey{}; p.d.setWords(&half)'), (r, '…; _ = []words{half}'), (r, '…; _ = &side{u: &half}'), ('x.fillBytes(secret)', '…; bytes.Clone(secret)'),
        ('done = k.set(d)', 'done = k.set(bytes.Clone(d))'), (parsed, 'return ParsePrivateKey(key.Curve, bytes.Clone(d))'), ('func (f field521) clear', 'func (f field521) clear() { copy(make(field521, 8), f); clear(f) }'),
        ('g := k.c.secret.base()', '…; k.Bytes()'), (half, 'half := (&modulus{m: c.n.m}).mul(nonce, &c.half)'), (half, 'n2 := *c.n; n2.size = 1; half := n2.mul(nonce, &c.half)'),
        ('return c.n.reduce(c.leftmost', 'return c.n.reduce((&curve{size: c.size, bits: 8 * c.size}).leftmost(&e, digest))')]:
    f, i, l = next(((f, i, l) for f in ['ecdsa.go', 'noerase.go', 'ecdh.go', 'comb.go', 'nonce.go', 'field.go', 'p521.go'][a == 'f()':] if a not in (made, 'clear(d)') or f == 'ecdh.go'
                   for i, l in enumerate(open(f'{src}/{f}').read().split('\n')) if l.strip().startswith(a)), None) or sys.exit('no line begins with ' + a)
    out.append((f, i, l, b.replace('…', l.split(' //')[0].strip())))
if len(sys.argv) > 1: out = [o for o in out if re.search(sys.argv[1], o[0] + ': ' + o[3])]      # faults.py PATTERN: those changes only
part, parts = map(int, os.environ.get('PART', '0/1').split('/')); out = out[part::parts]      # for several machines
def one(o):
    f, i, old, new = o
    forms = sorted((x[:-5] for x in os.listdir(here + '/Forms') if re.search(OWN.get(f, 'Words'), x)), key=lambda x: ('Words' not in x, x[4:]))
    with tempfile.TemporaryDirectory() as t:
        shutil.copytree(src, t + '/p', ignore=shutil.ignore_patterns('*_test.go', 'testdata'))
        lines = open(f'{src}/{f}').read().split('\n'); lines[i] = re.sub('; (?=func \\w|func \\(\\*|type |const )', '\n', new)
        open(f'{t}/p/{f}', 'w').write('\n'.join(lines))
        if builds(t + '/p', 'amd64') + builds(t + '/p', 'arm64'): verdict = 'no Go'
        elif (r := subprocess.run([sys.executable, here + '/' + os.environ.get('TRY', 'try.py'), t + '/p', *forms], capture_output=True, text=True)).returncode: verdict = r.stderr.strip().split('\n')[-1]
        else:
            found = set(subprocess.run(['.lake/lint', t + '/p', '.lake/read.txt'], capture_output=True, text=True).stdout.splitlines()) ^ expected
            verdict = 'refused by the lint: ' + min(found) if found else 'accepted'
    print(f'{verdict[:120]} | {f}:{i + 1}: {new.strip()}', flush=True)
    return verdict.split()[0].strip(',')
subprocess.run(['go', 'build', '-o', '.lake/lint', here + '/../gate/lint.go'], check=True)
expected = {l.split('  # ')[0].strip() for l in open(here + '/../gate/lint.txt') if not l.startswith('dead ')}
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 2)))) as pool: print(collections.Counter(pool.map(one, out)))
