"""pairs.py BUILD WORK: the calling programs with a corrupt party, at 2 of 4 with overlap 2, on a build of ../binary. The calls of a dispute are declined; false tags make pairs, and the coordinator signs around them."""
import sys, os, re, glob, subprocess as S
HERE = os.path.dirname(os.path.abspath(__file__)); B, W = map(os.path.abspath, sys.argv[1:3]); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
from link import must, Link, C, sha, flip, text; from world import CBack
from cryptography.hazmat.primitives.asymmetric import mldsa
FP, FS, PK = map(int, re.search(r'FP = (\d+), FS = (\d+), PK = (\d+)', open(HERE + '/../caller/system.h').read()).groups())
naming = lambda d: text(d, '2 1 4 2')
def verified(d, m):      # both signatures, under a stock verifier
    s = open('sig', 'rb').read(); os.remove('sig'); k = {1952: mldsa.MLDSA65PublicKey, 2592: mldsa.MLDSA87PublicKey}[PK].from_public_bytes(open(f'key{d}', 'rb').read()[64:64 + PK])
    return [k.verify(x, m) for x in (s[:len(s) // 2], s[len(s) // 2:])] == [None, None]
os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', COORD_WAIT='20000', OMP_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1'); res = []
run = lambda *a, **e: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True, env=dict(os.environ, **e))
def say(n, ok, x=''): res.append(ok); print('ok  ' if ok else 'FAIL', n, x, flush=True)
def links(d, r, rule=None):      # rule: how a corrupt party changes its answers; each frame to each party is noted in the file frames
    return [f"{i}=k{d}-{i}=exec {sys.executable} {HERE}/link.py k{d}-{i} {d} {i} \"open('frames', 'a').write(str(e) + ' ') and ({rule or 'a'})\" {B}/moulin serve m{d}-{i} {d} hub - 'cat > /dev/null'" for i in r]
def committee(d):      # 2 of 4, one corrupt, overlap 2
    for i in range(4): os.makedirs(f'm{d}-{i}'); open(f'm{d}-{i}/{d}.text', 'w').write(naming(d)); run(B + '/moulin', 'make', f'm{d}-{i}', str(d), str(i)); run(B + '/moulin', 'link', f'm{d}-{i}', str(d), 'hub'); must(f'cp m{d}-{i}/{d}.hub.link k{d}-{i}')
    r = S.run([B + '/moulin', 'committee', str(d), '2', '1', '2'] + [f'm{d}-{i}/{d}.ek' for i in range(4)], capture_output=True).stdout
    for f in [f'{d}.committee'] + [f'm{d}-{i}/{d}.committee' for i in range(4)]: open(f, 'wb').write(r)
    return run(B + '/coord', 'keygen', f'{d}.committee', f'key{d}', *links(d, range(4))).returncode
def calls(d):      # each step of a dispute at its party, on inputs that pass the program's tests; party 1 is the accuser, 0 the accused, 2 the witness
    x = [open(glob.glob(f'm{d}-{i}/*.key')[0], 'rb').read() for i in range(4)]; nm, fh = x[0][:64], sha(x[0][:FP - 1]); key = lambda i, j: x[i][FP + FS - 8192 + 64 * j:][:64]
    note = lambda i, j, who, dg: C(74, key(i, j) + C(71, b'\1' + d.to_bytes(8, 'little') + nm + dg) + bytes([i, j, 14, 1, 0, 0, 0, 0, 0, 0, 0, who, 0, 0, 0, 0]), 32)
    v = C(77, C(73, key(0, 1) + nm + b'\0\1') + nm + b'\0\1', 192); claim = lambda tau: b'\5' + nm + bytes([1, 0]) + v[:64] + b'\2' + nm + tau; dg = C(71, claim(v)); slots = bytes(32) + note(1, 0, 1, dg) + bytes(64)
    c = dict(row=(0, 13, nm + bytes([0, 0])), accuse=(1, 13, nm + bytes([1, 1]) + claim(flip(v, 99))), witness=(2, 13, nm + bytes([2, 2, 1, 0]) + dg + note(1, 2, 1, dg)),
             show=(0, 13, nm + bytes([0, 3]) + claim(v) + slots), held=(0, 13, nm + bytes([0, 4, 1]) + dg + slots))
    o = {}; lib = {n: CBack(B, inplace=True).proc().start('hear', inp, x[i][:FP], x[i][FP:FP + FS], b'')[0] for n, (i, e, inp) in c.items()}
    for live in (0, 1):      # also on a link with a running batch, with and without the hash of the share
        for n, (i, e, inp) in c.items():
            p = S.Popen([B + '/moulin', 'serve', f'm{d}-{i}', str(d), 'hub', '-', 'cat > /dev/null'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); k = Link(f'k{d}-{i}', d, i, p.stdout, p.stdin)
            assert not live or k.ask(2, nm + bytes([32, 1, 4, 4, 0, 1, 2, 3]), fh)
            o[n] = o.get(n, []) + [k.ask(e, inp, fh)] + [k.ask(e, inp) for _ in range(live)]; assert k.ask(16, nm, fh); p.stdin.close(); p.wait()
    return o, lib, key(0, 1)
say('key generation', committee(2) == 0)
o, lib, k = calls(2); say('control: the binary answers row, accuse, witness and held, and show gives the pair key on a false claim', [len(lib[n]) for n in ('row', 'accuse', 'witness', 'held')] == [288, 96, 33, 1] and lib['held'] == b'\1' and lib['show'] == k)
for n in o: say(f'{n} is declined', o[n] == [None] * 3)
def poll(m):
    x = open('key2', 'rb').read(); p = S.Popen([B + '/moulin', 'serve', 'm2-0', '2', 'hub', '-', 'cat > /dev/null'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL)
    a = Link('k2-0', 2, 0, p.stdout, p.stdin).ask(15, x[:64] + b'\1' + bytes(15) + sha(x[:-1]), sha(b'\0\0' + m) + m); p.stdin.close(); p.wait(); return a
line = f"test of sharing 2 {open('key2', 'rb').read()[:64].hex()} {sha(naming(2).encode()).hex()}\n".encode(); rp = glob.glob('m2-0/*.report')[0]
a = [poll(line), poll(line[:-1]), poll(flip(line, 30))]; os.rename(rp, 'aside'); a.append(poll(line)); os.rename('aside', rp)
say('the test line is taken, and not in another form or without the own report', a == [b'\1', b'\0', b'\0', b'\0'])
open('msg', 'w').write('m')
once = lambda x, c, f: f"{x} if e == 6 and c == {c} and not __import__('os').path.exists('{f}') and open('{f}', 'w') else "; ECHO = 'flip(a, -1) if e == 8 and inp[1] == 1 and a else a'
for what, rule, end, *slip in (('a false echo tag in a batch', 'flip(a, -1) if e == 6 and c == 1 else a', ['pair 2 3']), ('a false view tag in a batch', 'flip(a, 0) if e == 6 and c == 1 else a', ['pair 0 3']),
        ('a complaint with no cause, in each batch', 'bytes([1]) if e == 6 and c == 2 else a', ['named 3', 'pair 3 1']), ('false view tags to two parties', 'flip(a, 0, 64) if e == 6 and c == 1 else a', ['named 3', 'pair 0 3', 'pair 1 3']),
        ('a false view tag in a phase', 'flip(a, 0) if e == 7 else a', ['pair 0 3']), ('false terms', 'a', None, 'flip(a, 9, 54, 99) if e == 8 and inp[1] == 2 else a'),
        ('false echo tags in a phase', 'flip(a, -1, -33, -65) if e == 8 and inp[1] == 1 else a', []), ('a false share', 'flip(a, 0) if e == 8 and inp[1] == 1 else a', ['named 3']),
        ('a complaint, then a false echo tag among three', once('bytes([1])', 2, 'told') + ECHO, ['pair 3 1']),
        ('party 0 is late once, then a false echo tag among three', ECHO, ['late 0'], once('a[:0]', 1, 'late') + 'a')):
    r = run(B + '/coord', 'sign', 'key2', 'msg', 'sig', '-', '2', *links(2, [0], *slip), *links(2, [1, 2]), *links(2, [3], rule), COORD_TRIES=str(1 + len(slip)))
    f = sorted({x for x in r.stdout.split('\n') if x.split(' ')[0] in ('named', 'late', 'pair')}); good = 'named 0' in f and all('0' in x.split() for x in f)
    say(f"two signatures, party {3 * (rule != 'a')} corrupt: {what}", r.returncode == 0 and verified(2, b'm') and (good if end is None else end == f), f"({', '.join(f) or 'no finding'}; batches {r.stdout.count('holders')})")
say('the coordinator sent handed, and no call of a dispute', '10' in (f := set(open('frames').read().split())) and '13' not in f)
print(sum(res), 'of', len(res), 'cases pass'); sys.exit(not all(res))
