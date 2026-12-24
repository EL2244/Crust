#!/usr/bin/env python3
"""fuzz.py [SEED [UNITS]]: random functions in the forms that the parser of C accepts.  Where the interpreter gives a result, all builds have to
give it, those with sanitizers too; where a sanitizer stops, the interpreter has to be stuck.  The reading is also compared with clang's."""
import concurrent.futures, os, random, sys, tempfile
import run
sys.path.insert(0, run.root + '/tools-machine')
import edge_cross

T = ['uint8_t', 'int8_t', 'char', 'uint16_t', 'int16_t', 'uint32_t', 'int', 'uint64_t', 'long', 'unsigned long long', 'unsigned __int128', '__int128']
HEAD = '''#include <stdint.h>
#include <string.h>
struct in { uint16_t h[3]; int8_t c; char a2; };
struct s { char a, a3[7]; long b; struct in n; uint32_t w[2]; const uint8_t *p; };
static const struct s table[2] = {{1, {2}, -2, {{3, 4}, -5}, {6}, 0}, {'x', "ab", 0x7fffffffffffffff, {{65535, 0, 1}, 127}, {0xffffffff, 7}}};
static const int16_t grid[3][4] = {{1, -1}, {300, -300, 32767, -32768}, {0}};
static const char text[] = "a\\x7f\\0\\377z";
static int twice(int *p, uint8_t k) { *p = (*p & 0xffff) * 2 + k; return *p >> 3; }
static uint64_t sum(const uint32_t *p, size_t n) { uint64_t r = 0; while (n) r += p[--n]; return r; }
static struct s pick(unsigned i) { struct s r = table[i & 1]; r.b ^= i; return r; }
static void spread(uint8_t *restrict d, const uint8_t s[restrict 4]) { for (int i = 0; i < 4; i++) d[i] = s[3 - i]; }
#define JOIN(a, b) a##b
#define MIX(x, y) ((x) ^ (y) << 1)
#define ROL(x, n) ((x) << (n) | (x) >> (64 - (n)))
#define AGAIN(x) ROL(x, 3)
struct gap { char c; uint64_t l; };
static uint64_t turn(const struct gap *p) { return ROL(ROL(p->l, 1), 2) ^ AGAIN(p->l); }
'''


class Gen:
    def __init__(s, R): s.R, s.n = R, 0
    def lit(s):
        R = s.R
        n = R.choice([0, 1, 2, 7, 8, 31, 63, 255, 256, 0x7fff, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1, R.getrandbits(R.randrange(1, 64))])
        u = R.choice(['', '', '', 'u', 'l', 'ul', 'ull'])
        return R.choice(['0x%x', '0%o'] + ['%d'] * (n < 2 ** 63 or 'u' in u)) % n + u
    def index(s, n, d): return s.R.choice(['(%s) %% %du' % (s.e(d), n), '(%s) & %d' % (s.e(d), (n - 1) & -(n - 1) if n > 1 else 0), str(s.R.randrange(n)), str(s.R.randrange(n + (s.R.random() < .1)))])
    def place(s, d, write=False):
        R = s.R
        k = R.randrange(7 if write else 11)
        if k < 3: return R.choice(s.vars[s.fixed * write:])
        if k == 3: a, n = R.choice(s.arrs); return '%s[%s]' % (a, s.index(n, d))
        if k == 4: return R.choice(['v.a', 'v.b', 'v.n.c', 'q->b', '(*q).n.c', 'v.n.h[%s]' % s.index(3, d), 'q->w[%s]' % s.index(2, d)])
        if k == 5: return R.choice(['*p', 'p[%d]' % R.randrange(-1, 2), '*(p + 1)', '*(p - 1)'])
        if k == 6: return 'out[%s]' % s.index(16, d)
        if k == 7: return 'grid[%s][%s]' % (s.index(3, d), s.index(4, d))
        if k == 8: return 'text[%s]' % s.index(6, d)
        if k == 9: return R.choice(['table[%s].n.h[1]', 'table[%s].b', 'table[%s].a', 'table[%s].w[1]']) % s.index(2, d)
        return '((const uint8_t *)w)[%s]' % s.index(16, d)
    def e(s, d=3):
        R = s.R
        k = R.randrange(20) if d else R.randrange(3)
        e = lambda: s.e(d - 1)
        if k == 0: return s.lit()
        if k < 4: return s.place(max(d - 1, 0)) if d else R.choice(s.vars)
        if k < 8: return R.choice(['%s %s %s', '(%s %s %s)']) % (e(), R.choice('+ - * & | ^ == != < <= > >= && || & | ^'.split()), e())
        if k == 8: return '(%s %s (%s))' % (e(), R.choice(['<<', '>>', '>>']), R.choice([e() + ' & 7', '(%s) & 31' % e(), str(R.randrange(70))]))
        if k == 9: return '(%s %s ((%s) | %d))' % (e(), R.choice('/%'), e(), R.random() < .9)
        if k < 13: return '(%s)%s' % (R.choice(T), R.choice(['(%s)' % e(), s.lit(), R.choice(s.vars)]))
        if k == 13: return '%s(%s)' % (R.choice('-~!+'), e())
        if k == 14: return '(%s ? %s : %s)' % (e(), e(), e())
        if k == 15: return 'sizeof' + R.choice([' v', ' v.n.h', '(struct in)', ' text', '(%s)' % R.choice(T), '(%s)' % e(), ' grid[0]', ' "ab"', ' *q'])
        if k == 16: return 'sum(w + %d, %d)' % (R.randrange(2), R.randrange(4))
        if k == 17: return 'MIX(%s, %s)' % (e(), '(uint32_t)' + R.choice(s.vars))
        if k == 18: return '(%s, %s)' % (R.choice(s.vars), e())
        return R.choice(["'a'", '!q', '(v.p == NULL)', 'JOIN(0x, 1f)', '(uint64_t)(%s)' % e()])
    def block(s, d, loop):
        keep = s.vars[:]
        r = ''
        if s.R.random() < .4:
            x = s.R.choice(['t%d' % d] + s.vars[s.fixed:s.fixed + 1]); r = '%s %s = (%s)%s; ' % (s.R.choice(T), x, s.R.choice(T), s.lit())
            s.vars = s.vars + [x] * (x not in s.vars)
        r += ' '.join(s.st(d - 1, loop) for _ in range(s.R.randrange(1, 4)))
        s.vars = keep
        return '{ %s }' % r
    def st(s, d, loop=False):
        R = s.R
        k = R.randrange(18) if d else R.randrange(8)
        if k < 3: return '%s = %s;' % (s.place(1, True), s.e())
        if k < 5: return '%s %s= %s;' % (s.place(1, True), R.choice('+ - * & | ^'.split()), s.e(2))
        if k == 5: return R.choice(['%s++;', '--%s;', '%s >>= 3;', '%s /= 3;', '%s %%= 7;', '%s <<= 1;']) % s.place(1, True)
        if k == 6: x, y = R.sample(s.vars[s.fixed:], 2); return R.choice(['%s = %s++;', '%s = --%s;', '%s = 1, %s = 2;', '%s = (%s += 3);']) % (x, y)
        if k == 7: return R.choice(['z = twice(&y, %s);' % s.e(1), 'memcpy(out + %d, w, %d);' % (R.randrange(9), R.randrange(9)), 'memset(&v.n, %s, sizeof v.n);' % s.e(1),
                                    '{ struct s u = pick(%s); v = u; }' % s.e(1), 'v.n = table[1].n;', 'spread(out + %d, out + %d);' % (R.randrange(6, 13), R.randrange(4)),
                                    '{ *p++ = 1; p--; }', '{ *--p += 2; ++p; }', '{ v.p = out + 3; z = v.p[1]; }', '(void)*p;', '__asm__("" : "+r"(z));'])
        if k < 10: return 'if (%s) %s' % (s.e(2), s.block(d, loop)) + R.choice(['', ' else ' + s.st(d - 1, loop)])
        s.n += 1; i = 'i%d' % s.n
        if k < 14:
            s.vars, s.fixed = [i] + s.vars, s.fixed + 1
            r = R.choice(['for (%s %s = 0; %s < %d; %s++) ' % (R.choice(T), i, i, R.randrange(6), i) + '%s', '{ int %s = 4; while (%s--) ' % (i, i) + '%s }',
                          '{ uint8_t %s = 0; do ' % i + '%s while (++' + i + ' < 3); }']) % s.block(d, True)
            s.vars, s.fixed = s.vars[1:], s.fixed - 1
            return r
        if k == 14 and loop: return 'if (%s) %s;' % (s.e(1), R.choice(['break', 'continue']))
        if k == 15: return 'if (%s) return %s;' % (s.e(1), s.e(2))
        g = [R.choice(['case 0: case -1:', 'case 0:']), 'case 1: case 255:', 'default:', "case 'a':"]; R.shuffle(g)
        return 'switch ((%s)(%s)) { %s }' % (R.choice(T[:9]), s.e(2), ' '.join('%s %s break;' % (x, s.st(d - 1)) for x in g[:R.randrange(1, 5)]))
    def func(s, name):
        R = s.R
        s.vars, s.fixed, s.arrs = ['a', 'b', 'c'], 0, [('w', 4)]
        r = 'uint64_t %s(uint8_t *out, uint64_t a, uint32_t b, uint8_t c) { uint32_t w[4] = {b, 1, c}, *p = w + 1; struct s v = table[0], *q = &v; int y = c, z = 0; ' % name
        for k in range(4): t = R.choice(T); r += '%s x%d = (%s)(%s); ' % (t, k, t, R.choice(['a', 'a >> 7', 'b', 'c', s.lit()])); s.vars.append('x%d' % k)
        r += '%s m[5] = {%s}; ' % (R.choice(T), ', '.join(R.choice(s.vars) for _ in range(R.randrange(1, 6)))); s.arrs.append(('m', 5)); s.vars += ['y', 'z']
        r += ' '.join(s.st(3) for _ in range(R.randrange(2, 8)))
        return r + ' memcpy(out + 16, w, 16); return %s; }\n' % ' ^ '.join('(uint64_t)%s * %du' % (x, 2 * k + 1) for k, x in enumerate(s.vars + ['m[0]', 'm[4]', 'v.b', 'v.a', 'v.n.c', '(x0 >> 4 >> 3)']))


def unit(seed):
    R = random.Random(seed); g = Gen(R)
    with tempfile.TemporaryDirectory() as d:
        def accepted(f):
            p = '%s/%s.c' % (d, f[9:f.index('(')]); open(p, 'w').write(HEAD + f)
            return run.sh(run.edgex, 'types', run.G, p, *run.glob.glob(run.inc + '/*.h')).returncode == 0
        made = [g.func('f%d' % k) for k in range(150)]
        with concurrent.futures.ThreadPoolExecutor(run.jobs) as pool: fs = [f for f, ok in zip(made, pool.map(accepted, made)) if ok]
        open(d + '/unit.c', 'w').write(HEAD + ''.join(fs))
        calls = ['%s b:%s %d %d %d' % (f[9:f.index('(')], run.rnd(32), R.choice([0, 1, 2 ** 64 - 1, R.getrandbits(64), R.getrandbits(20)]), R.choice([0, 2 ** 31, R.getrandbits(32), 5]), R.randrange(256))
                 for f in fs for _ in range(4)]
        tree = edge_cross.cross(run.G, [d + '/unit.c'])
        mine, theirs = run.interpret(run.G, d + '/unit.c', calls, []), run.native(run.G, d + '/unit.c', calls, d, [])
    bad = [(k, b) for k, m in enumerate(mine) for b, t in theirs.items() if m != 'stuck' and not run.same(m, t[k])]
    shy = [k for k, m in enumerate(mine) if m == 'stuck' and all(t[k] != 'undefined' for t in theirs.values())]
    print('seed %d: %d of 150 functions read, clang %s; %d calls, %d results, %d stuck where a sanitizer stops, %d stuck otherwise, %d differences'
          % (seed, len(fs), 'agrees' if tree is None else 'DIFFERS ' + tree, len(calls), len(calls) - mine.count('stuck'), mine.count('stuck') - len(shy), len(shy), len(bad)), flush=True)
    text = lambda k: next(f for f in fs if f.startswith('uint64_t %s(' % calls[k].split()[0]))
    for k, b in bad[:2]: print(calls[k], mine[k], b, theirs[b][k], text(k), sep='\n  ')
    if 'SHY' in os.environ:
        for k in sorted(shy, key=lambda k: len(text(k)))[:12:4]: print(calls[k], text(k)[text(k).index('z = 0;'):text(k).rindex('memcpy(out + 16')], sep='\n  ')
    return len(bad) + (tree is not None)


if __name__ == '__main__':
    run.BUILDS += [('gcc', '-O0'), ('clang', '-O0 -fsanitize=undefined -fsanitize-trap=all')]
    first, n = (list(map(int, sys.argv[1:])) + [1, 10][len(sys.argv) - 1:])[:2]
    sys.exit(bool(sum(unit(s) for s in range(first, first + n))))
