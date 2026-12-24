#!/usr/bin/env python3
"""shake.py [COMMAND]: seeded faults in shake256.h.  The proofs of Edge/Sponge are put to a changed text and have to fail; the unchanged text
passes by the same path.  The rounds are checked by compiled code here.  COMMAND elaborates a file (lake lean); build Edge.Sponge.Many first."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__))
root = os.path.realpath(os.path.join(here, '../../..'))
text = open(root + '/../examples/schnorr/shake256.h').read()
body = lambda f: re.sub(r'^import .*\n', '', open(f'{here}/../Sponge/{f}.lean').read(), flags=re.M)
ROUNDS = [('TAKE(a, 6, 44)', 'TAKE(a, 6, 45)'), ('TAKE(a, 21, 2)', 'TAKE(a, 22, 2)'), ('0x0000000000008082', '0x0000000000008083'), ('~b1 & b2', '~b1 & b3'),
          ('~b4 & b0', 'b4 & b0'), ('r < 24; r += 2', 'r < 22; r += 2'), ('a[x + 20]', 'a[x + 15]'), ('ROL(c1, 1)', 'ROL(c1, 2)'), ('e, a, r + 1', 'e, a, r'),
          ('64 - (n)', '63 - (n)'), ('e[0] ^= shake', 'e[1] ^= shake'), ('T e[25]', 'T e[24]')]
ROUNDS += [('i < 17; i++) a[i]', 'i < 16; i++) a[i]'), ('a[i] ^= (uint64_t)KW', 'a[i] = (uint64_t)KW'), ('b[7] << 56', 'b[6] << 56'),
           ('b += SHAKE256_RATE) {\n        for (int i', 'b += 128) {\n        for (int i')]
PIECES = [('sizeof s->a);\n    s->at = 0;', 'sizeof s->a);\n    s->at = 1;'), ('shake256_zero, sizeof s->a', 'shake256_rc, 192'), ('1), s->at = 0;', '1), s->at = 8;'), ('len >= n) {', 'len > n) {'),
          ('in += n, len -= n', 'len -= n'), ('in += n * SHAKE256_RATE, ', ''), ('s->at += len', 's->at = len'), ('i + 8 <= n', 'i + 7 <= n'), ('s + i, 1)', 's, 1)'), ('= 0x1f, s', '= 0x06, s'),
          ('RATE - 1] |= 0x80', 'RATE - 1] = 0x80'), ('memset(s->block + s->at, 0, SHAKE256_RATE - s->at);', ''), ('memset(s->block, 0, SHAKE256_RATE), ', ''),
          ('at % 8 == 0 && ', ''), ('len >= 8) {', 'len >= 7) {'), ('(w >> 40)', '(w >> 41)'), ('out += 8', 'out += 7'), ('8 * (at % 8)', '(at % 8)'), ('s->at = at;', ''),
          ('RATE 136', 'RATE 168'), ('TURNED 0\n__attribute__', 'TURNED 1\n__attribute__'), ('{0, 1, 2, 3, 4, 5,', '{0, 1, 2, 3, 5, 4,'), ('(void)*p;', '(void)p[1008];')]
MANY = [('= 0x1f, in', '= 0x06, in'), ('end - 1] |= 0x80', 'end - 1] = 0x80'), ('j < 17; j++) a', 'j < 16; j++) a'), ('in[i] + at', 'in[0] + at'), ('w[j] = a[j][i]', 'w[j] = a[j][0]'),
        ('w, m)', 'w, 136)'), ('a[j][i] ^= w', 'a[j][i] = w'), ('RATE + SHAKE256_RATE', 'RATE'), ('TAKE(a, 9, 20)', 'TAKE(a, 9, 21)'), ('~b2 & b3', '~b2 & b4'),
        ('lanes(out, m, in, len);', 'lanes(in, m, out, len);')]
work = tempfile.mkdtemp(dir=root + '/.lake')

sys.path.insert(0, root + '/tools-machine')
from refusal import expected, verdict


def fails(job):
    k, kind, change = job
    assert not change or text.count(change[0]) == 1, change
    d = f'{work}/{k}'
    os.mkdir(d)
    open(d + '/shake256.h', 'w').write(text.replace(*change) if change else text)
    read = lambda name, more: f'c_program NistP.Edge.Text.{name} "gcc13 x86 optimised{more}" "shake256.h"\nc_program NistP.Edge.Text.{name}Slow "gcc13 x86 unoptimised{more}" "shake256.h"\n'
    cert = body('Cert')
    four = cert[:cert.index('theorem shakes ')] + cert[cert.index('def lanesOf4'):cert.index('def lanesOf8')]
    proofs = body('Probe') + (body('Permute4') + four if kind == 'many' else body('Blocks') + (body('State') + body('Squeeze')) * (kind == 'pieces'))
    open(d + '/T.lean', 'w').write('import NistP.Edge.Include\nimport NistP.Edge.Sponge.Many\nimport NistP.Edge.Spec.Shake\n' + read('shake', '') + read('shake4', r' SHAKE256_TARGET=\"avx2\"') +
        'set_option maxHeartbeats 2000000\n' + re.sub(r'(= true := by\n  |Turn4; )decide \+kernel', r'\1native_decide', proofs))
    out = subprocess.run((sys.argv[1:] or ['lake', 'lean']) + [os.path.relpath(d + '/T.lean', root)], cwd=root, capture_output=True, text=True)
    return verdict(out)


jobs = [(k, kind, c) for k, (kind, c) in enumerate([(kind, c) for kind, l in (('rounds', ROUNDS), ('pieces', PIECES), ('many', MANY)) for c in [None] + l])]
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 8))) as pool:
    results = list(pool.map(fails, jobs))
shutil.rmtree(work)
bad = [j for j, r in zip(jobs, results) if not expected(r[0], j[2])]
for j, r in zip(jobs, results): print(j[1], j[2], *r)
print(f'{sum(bool(j[2]) for j in jobs)} faults, {len(bad)} wrong verdicts')
sys.exit(bool(bad))
