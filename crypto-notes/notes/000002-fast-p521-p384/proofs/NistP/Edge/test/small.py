#!/usr/bin/env python3
"""small.py [SET..]: the reader of C on code/small/c, in the units and under the switches of NistP/Small/Text and Seam.  Sets: cross (the comparison of
tools-machine/edge_cross.py), numbers machine over routines methods further calls (compiled code against the interpreter, as in run.py), and, only if named,
few (a part of these, for seeded.py) and init (minutes, 8 GB).  Needs edgex."""
import concurrent.futures, itertools, os, re, resource, sys, tempfile
import run
sys.path.insert(0, run.root + '/tools-machine')
import edge_cross
resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, resource.RLIM_INFINITY))
C, R, rnd = run.code + '/small/c/', run.R, run.rnd
HEADS = [C + f for f in 'machine.h fastp.h words.h comb.h chains.h public.h routines.h'.split()]
sys.path.insert(0, run.root + '/NistP/Small')
from fields import fields as FIELDS
size = lambda x: int(re.search(x + r' : Nat := (\d+)', open(run.root + '/NistP/Small/Check/Sizes.lean').read())[1])
CURVE, WORK, KEY, PEER, MEMORY, CPU, SCRATCH, FIELD = 8 * size('curveWords'), 8 * size('workWords'), 8 * size('keyTables') + 144, 8 * size('peerTables') + 40, 7704, 109, 304, 504
EXTRA, ROOM = (8 * int(re.search(r'opaque\[(\d+)\]; } fastp_' + x, open(C + 'fastp.h').read())[1]) for x in ('extra', 'room'))
ORDER = {384: 2 ** 384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d, 521: 2 ** 521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}


def config(cc, target, elf, skew, more=''):
    """switches, units, and flags by which this machine's compilers take the same fields without their assembly"""
    own = ({'x86': ['ifma.c', 'avx2.c'], 'aarch64': ['neon.c']}[target] if elf else [])
    return ('%s %s optimised %s__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew%d %s' % (cc, target, '!' * (not elf), skew, more),
            [C + f for f in ['machine.c', 'modulus.c', 'p384.c', 'p521.c', *own, 'formulas.c', 'comb.c', 'layouts.c', 'windows.c', 'curve.c']],
            ['-U__ELF__', '-Wl,--defsym=fastp_text384=fastp_fields,--defsym=fastp_text521=fastp_fields'] + [{'x86': '-DFASTP_X86', 'aarch64': '-DFASTP_ARM'}[target]] * elf)


FOUR = list(itertools.product(['gcc13', 'clang'], ['x86', 'aarch64']))


def cross(few=False):
    lean = lambda f, a: re.search(a + r'"((?:[^"\\]|\\.)*)"', open(run.root + '/NistP/Small/Check/' + f).read())[1].replace('\\n', '\n').replace('\\"', '"')
    with tempfile.TemporaryDirectory() as d:
        open(d + '/driver.c', 'w').write(lean('Text.lean', 'def packing : String := ') + lean('Shim.lean', r'def shim .*:=\s*(?:let .*\s*)*') + 'static void paced(const uint64_t *m) { (void)m; }\n')      # their fixed parts
        whole = [config(cc, t, elf, k) for cc, t in FOUR for elf in (0, 1) for k in ([3 + elf] if few else range(8))]
        for t, off in (('x86', 'IFMA AVX2 MULX ASM384 ASM521 ASM'.split()), ('aarch64', 'SVE ASM384 ASM521 ASM'.split())) * (not few):      # every set of fields left out
            whole += [config('gcc13', t, 1, 0, ' '.join('FASTP_NO_' + x for k, x in enumerate(off) if s >> k & 1)) for s in range(1, 2 ** len(off))]
        jobs = [(sw, u + [d + '/driver.c'] + HEADS, len(u) + 1) for sw, u, _ in whole]
        jobs += [('gcc13 %s optimised __ELF__ !__APPLE__ !__has_feature(safe_stack) %s__AARCH64EL__' % (t, '!' * (t == 'x86')), [C + f] + HEADS[:3], 1)
                 for t, f in (('x86', 'p384.c'), ('x86', 'p521.c'), ('x86', 'ifma.c'), ('x86', 'avx2.c'), ('aarch64', 'neon.c'))]
        jobs += [('gcc13 x86 optimised room192 empty:nothing skew%d' % k, [run.here + '/forms/' + f for f in ('a.c', 'b.c', 'forms.h')], 2) for k in range(8)]
        with concurrent.futures.ProcessPoolExecutor(run.jobs) as pool: r = list(pool.map(edge_cross.job, [('', *j) for j in jobs]))
    bad = [(j, x) for j, x in zip(jobs, r) if x is not None]
    print('cross: %d programs, %d units, %d differ' % (len(jobs), sum(j[2] for j in jobs), len(bad)), flush=True)
    for j, x in bad[:3]: print('  ', j[0], os.path.basename(j[1][0]), 'DIFFERS', ' '.join(x.split()))
    return len(bad)


# What stands for the assembly: it takes a checksum of the program and of the first inputs, stores bytes of the sum, and answers by the bits of a word
STAND = '''#include "comb.h"
static int stand(const uint64_t *pc, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  uint64_t h = m[SCRATCH_AT + 20], bits = m[SCRATCH_AT];
  for (int more = 1; more; pc++) {
    more = (*pc & 255) != END;
    if ((*pc & 255) == STORE) for (uint64_t i = 0; i < (*pc >> 8 & 255); i++) out[(*pc >> 16 & 65535) + i] = (uint8_t)(i ? h >> i % 8 * 8 : 0);
    if ((*pc & 255) == SCAN || (*pc & 255) == CHORD || (*pc & 255) == CHORDBY) h = h * 31 + *pc, pc++;
    h = h * 31 + *pc;
  }
  if (tables && !m[CHOICE]) h += tables[0]; /* routines may be given their text, which is not there */
  if (in0) h += in0[0];
  if (in1) h += in1[0];
  for (int i = 0; i < 9; i++) m[SLOT * T0 + i] = i ? 0 : h, m[SLOT * T1 + i] = i < 5 ? h * (uint64_t)(2 * i + 1) : 0, m[SLOT * T2 + i] = bits & 1, m[SLOT * T3 + i] = bits & 2;
  m[SCRATCH_AT + 20] = h, m[SCRATCH_AT] = bits >> 3;
  return bits >> 2 & 1;
}
''' + ''.join('''int fastp_run_%s(const uint64_t *p, uint64_t *m, const uint64_t *t, const uint8_t *a, const uint8_t *b, uint8_t *o) { return stand(p, m, t, a, b, o); }
''' % f for f in [*FIELDS, 'open384']) + '''int f0(int i, const uint64_t *p, uint64_t *m, const uint64_t *t, const uint8_t *a, const uint8_t *b, uint8_t *o) { return fastp_fields[i]->run(p, m, t, a, b, o); }
'''
words = lambda l: 'b:' + b''.join(x.to_bytes(8, 'little') for x in l).hex()
nine = lambda x: [x >> 64 * i & 2 ** 64 - 1 for i in range(9)]
compare = lambda name, c, calls: run.compare('%s, %s' % (name, c[0]), c[0], STAND, calls, files=HEADS, units=c[1], flags=c[2])


def compiled(c, calls):
    """the buffers after each call, by the first build"""
    keep = run.BUILDS[:]; run.BUILDS[1:] = []
    os.environ['UNITS'] = str(len(c[1]) + 1)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/driver.c', 'w').write(STAND)
        r, = run.native(c[0], d + '/driver.c', calls, d, HEADS, units=c[1], flags=c[2]).values()
    run.BUILDS[:] = keep
    return [['b:' + x for x in l.split()[1:]] for l in r]


def numbers(n=40):
    c, calls = config('gcc13', 'x86', 0, 0), []
    for bits, size, limbs, passes in ((384, 6, 7, 15), (521, 9, 9, 20)):
        N = ORDER[bits]
        make = 'fastp_new_modulus %s %d %d' % (words(nine(N) + [0] * 31), 64 * size - 1, limbs)
        m = compiled(c, [make])[0][0]
        x = lambda: words(nine(R.choice([0, 1, N - 1, R.randrange(N), R.randrange(N)])) + [0])
        calls += [make, 'fastp_power_of_two o:72 100 ' + m]
        for _ in range(n):
            calls += ['fastp_add o:72 b:%s b:%s' % (rnd(72), rnd(72)), 'fastp_sub o:72 b:%s b:%s' % (rnd(72), rnd(72)), 'fastp_in_range b:%s %s' % (rnd(72), m),
                      'fastp_reduce o:72 %s %s' % (x(), m), 'fastp_mul %s %s %s %d' % (x(), x(), m, size), 'fastp_check %d %s %s' % (R.getrandbits(64), x(), m),
                      'fastp_set_bytes o:72 b:%s %d' % (rnd(72), R.randrange(73)), 'fastp_store o:72 %s %d %d' % (x(), R.randrange(73), R.getrandbits(64)),
                      'fastp_digits b:%s %d %s %d %d %d' % (rnd(128), R.randrange(16), x(), R.randrange(1, 49), R.randrange(5), R.randrange(5, 11))]
        calls += ['fastp_inverse b:%s %s %s %d %d %d' % (rnd(80), x(), m, limbs, passes, k % 2) for k in range(n // 8)]
    return sum(compare('numbers', config(cc, t, 0, 0), calls) for cc, t in FOUR[::3])


def machine(n=12, configs=FOUR):
    """random programs on elements, for the portable fields"""
    calls = []
    for i, L in ((0, 6), (1, 9)):
        at = lambda: FIELD + 16 * L * R.randrange(4)
        op = lambda code, k, d, a, b: code | k << 8 | d << 16 | a << 32 | b << 48
        for _ in range(n):
            p = [op(2, 48, 170, R.randrange(2), 0), op(9, 1, at(), 170, 0)]
            for code in [18, *R.choices(range(11, 20), k=8)]:
                d, k = at(), R.randrange(1, 4)
                p += ([op(18, k, d, d + 8 * L, R.randrange(60)), 8 | R.choice([4, 8, 16, 32]) << 32] if code == 18 else [op(19, 3, 0, 0, 0), op(17, 2, d, d + 4 * L, L), op(14, 2, d + 8 * L, d, d + 8 * L), 20]
                      if code == 19 else [op(code, k, d, at(), at() * (code != 17))])
            p += [op(10, 1, 180, at(), 0), op(1, 0, 0, 180, 190), op(3, 48, 0, 180, 0), op(0, R.randrange(2), 0, 0, 0)]
            m = [R.getrandbits(58) for _ in range(FIELD + 64 * L)]; m[CPU] = 0
            m[250:SCRATCH] = [x & 0x000f001f001f000f | 0x8000800080008000 for x in m[250:SCRATCH]]      # digits
            calls.append('f0 %d %s %s %s b:%s b:%s o:48' % (i, words(p), words(m), words(R.getrandbits(58) for _ in range(8 + 64 * L)), rnd(48), rnd(48)))
    return sum(compare('machine', config(cc, t, 0, 0), calls) for cc, t in configs)


def api(c, bits, curve, w, n):
    """calls of the functions of curve.c but fastp_init"""
    L = (bits + 7) // 8
    k = lambda: 'b:%0*x' % (2 * L, R.randrange(1, ORDER[bits]))
    d, e, seed = k(), 'b:' + rnd(L), 'b:' + rnd(32)
    head = lambda f: 'fastp_%s %s %s' % (f, curve, w())
    first = ['%s o:%d %s' % (head('public_key'), 2 * L, d), '%s o:%d %s %s %s %d' % (head('sign'), 2 * L, d, k(), e, L)]
    point, sig = (x[2] for x in compiled(c, first))
    prepare = ['fastp_prepare_key %s %s b:%s %s' % (curve, w(0), '00' * KEY, point), 'fastp_prepare_peer %s %s b:%s %s %s' % (curve, w(0), '00' * PEER, point, seed)]
    key, peer = (x[2] for x in compiled(c, prepare))
    return first + prepare * (n > 1) + [x for _ in range(n) for x in (
        '%s o:%d %s %s %s' % (head('ecdh'), L, k(), point, seed), '%s o:%d %s %s' % (head('ecdh_prepared'), L, k(), peer),
        '%s %s %s %d %s' % (head('verify'), point, e, L, sig), '%s %s %s %d %s' % (head('verify_prepared'), key, e, L, sig))] + [
        '%s o:%d %s %s 0' % (head('ecdh'), L, k(), point), '%s o:%d %s %s %s 20' % (head('sign'), 2 * L, d, k(), e), '%s %s %s %d %s' % (head('verify'), point, e, L - 1, sig)]


def more(c, bits, curve, w, short=False):
    """calls of the functions of public.h"""
    L, N = (bits + 7) // 8, ORDER[bits]
    number = lambda x: '%0*x' % (2 * L, x)
    d, k, e = R.randrange(1, N), R.randrange(1, N), rnd(32)
    extend = 'fastp_extend %s b:%s' % (curve, '00' * EXTRA)
    extra = compiled(c, [extend])[0][1]
    head = lambda f: 'fastp_%s %s %s %s' % (f, curve, extra, w())
    key = lambda x: compiled(c, ['fastp_public_key %s %s o:%d b:%s' % (curve, w(0), 2 * L, number(x))])[0][2][2:]
    A, B, h = key(d), key(k), R.randrange(N)
    sig = compiled(c, ['fastp_sign %s %s o:%d b:%s b:%s b:%s 32' % (curve, w(0), 2 * L, number(d), number(k), e)])[0][2]
    make = lambda n: '%s o:%d b:%s %d' % (head('multiples'), 2 * L * n, A, n)
    claim, packed = A + B + number((k + h * d) % N) + number(h), '0%d' % (2 + int(A[-1], 16) % 2) + A[:2 * L]
    return [extend, 'fastp_check_point %s %s b:%s' % (curve, w(), A), '%s o:%d b:%s b:%s b:%s' % (head('multiply'), 2 * L, number(k), A, rnd(32)),
            '%s o:%d b:%s 1' % (head('decompress'), 2 * L, packed), '%s b:%s b:%s 32 %s' % (head('verify_even'), A, e, sig), '%s b:%s' % (head('check_claim'), claim)] + [
            x for n in (2, 3, 6)[:3 - 2 * short] for x in (make(n), '%s %s %d b:%s 32 %s' % (head('verify_multiples'), compiled(c, [make(n).replace(make(n).split()[3], w(0))])[0][3], n, e, sig))] + [
            '%s o:%d b:%s b:%s 0' % (head('multiply'), 2 * L, number(k), A), '%s o:%d b:%s' % (head('public_keys8'), 16 * L, ''.join(number(R.randrange(1, N)) for _ in range(8))),
            *['%s o:%d b:%s b:%s b:%s %d' % (head('sign8'), 16 * L, number(d) * 8, ''.join(number(R.randrange(1, N)) for _ in range(8)), rnd(8 * n), n) for n in (32, 65, 66)],
            '%s o:%d b:%s 17' % (head('decompress'), 34 * L, packed * 17),
            *['%s b:%s b:%s b:%s %d' % (head('check_claims'), '00' * ROOM, claim * n, rnd(16 * n), n) for n in (2, 9)]] * (not short)


def over(rows=((384, 2), (521, 2), (384, 579), (521, 163), (521, 34), (384, 34), (384, 4), (521, 4), (384, 268), (384, 2052), (521, 2052)), n=3, name='over', some=api):
    """curve.c, comb.c, formulas.c and the tables of the fields, over what stands for the assembly; a row is bits, cpu and perhaps a method"""
    bad = 0
    for k, (bits, cpu, *method) in enumerate(rows):
        c = config(['gcc13', 'clang'][k % 2], 'aarch64' if cpu & 4 else 'x86', 1, k % 7 + 1)
        def w(bits=None):
            m = [R.getrandbits(64) for _ in range(WORK // 8)]
            m[k % 7 + 1 + SCRATCH] = int(''.join(R.choices('11110335', k=19)) + '0', 8) if bits is None else bits
            return words(m)
        init = 'fastp_init%s b:%s %s %d %d %s' % ('_with' * len(method), '00' * CURVE, w(0), bits, cpu, ''.join(map(str, method)))
        bad += compare('%s %d %d %s' % (name, bits, cpu, ''.join(map(str, method))), c, [init.strip()] + some(c, bits, compiled(c, [init.strip()])[0][0], w, n))
    return bad


TUNED = 65536
def routines():
    """each set of routines, and the fields on 128 bits"""
    cpus = [2052, 2052 + 262144, 268 + 128, 8707, 35, 163, 268 + 262144, 2, 34, 3, 34 + 256, 1539, 579, 268]
    return over([(bits, TUNED + cpu) for cpu in cpus for bits in (384, 521)] + [(384, 16387), (521, 16387)], 1, 'routines')


def methods():
    """fastp_init_with: each method and each layout"""
    cpus = [3, 4, 2, 34, 2052]
    return over([([384, 521][k % 2], cpus[k % 5], m) for k, m in enumerate([*range(1, 11), *range(256, 1536, 256), *range(256, 1536, 256), *range(10, 0, -1)])], 1, 'methods')


def further(rows=((384, 2), (521, 3), (384, 4), (521, 34), (384, 163), (521, 2052))):
    """public.h over what stands for the assembly"""
    return over(rows, 1, 'further', lambda c, bits, curve, w, n: more(c, bits, curve, w))


def calls():
    """the portable fields, on curves that the compiled code makes"""
    bad = 0
    for k, (cc, t) in enumerate(FOUR):
        c, bits = config(cc, t, 0, 2 * k + 1), [384, 521][k in (1, 2)]
        curve = compiled(c, ['fastp_init o:%d o:%d %d 0' % (CURVE, WORK, bits)])[0][0]
        bad += compare('calls %d' % bits, c, api(c, bits, curve, lambda _=0: 'o:%d' % WORK, 1) + more(c, bits, curve, lambda _=0: 'o:%d' % WORK, True) * (k < 2))
    return bad


def init(): return sum(compare('init', config('gcc13', 'x86', 0, 0), ['fastp_init o:%d o:%d %d 0' % (CURVE, WORK, bits)]) for bits in (384, 521))


def few():
    run.BUILDS[1:] = []
    return cross(True) + numbers(4) + machine(3, FOUR[:1]) + over([(384, 2)], 1)


if __name__ == '__main__':
    sys.exit(bool(sum(globals()[s]() for s in sys.argv[1:] or 'cross numbers machine over routines methods further calls'.split())))
