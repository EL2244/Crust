"""Random functions in the forms that the C parser accepts, for cerberus.py. The generator is that of note 000002, less the forms that this parser rejects."""
T = ['uint8_t', 'int8_t', 'unsigned char', 'uint16_t', 'short', 'uint32_t', 'int', 'uint64_t', 'long', 'unsigned long long', 'long long', 'size_t']
HEAD = """#include <stddef.h>
#include <stdint.h>
#include <string.h>
enum { SIX = 6, SEVEN };
typedef uint64_t rule(uint64_t);
typedef struct { uint16_t h[3]; int8_t c, a2; } inner;
typedef struct { int8_t a, a3[7]; long b; inner n; uint32_t w[2]; const uint8_t *p; rule *g; } outer;
static uint64_t half(uint64_t x) { return x / 2; }
static uint64_t flip(uint64_t x) { return ~x; }
static const outer table[2] = {{1, {2}, -2, {{3, 4}, -5}, {6}, 0, half}, {120, {97, 98}, 0x7fffffffffffffff, {{65535, 0, 1}, 127}, {0xffffffff, 7}, 0, flip}};
static const int16_t grid[3][4] = {{1, -1}, {300, -300, 32767, -32768}, {0}};
static const int8_t few[SIX] = {97, 127, 0, -1, 122};
static int twice(int *p, uint8_t k) { *p = (*p & 0xffff) * 2 + k; return *p >> 3; }
static uint64_t sum(const uint32_t *p, size_t n) { uint64_t r = 0; while (n) n--, r += p[n]; return r; }
static int mix(inner v, int8_t k) { v.h[1] ^= k; return v.h[0] + v.h[1] - v.c; }
static void spread(uint8_t *d, const uint8_t s[4]) { for (int i = 0; i < 4; i++) d[i] = s[3 - i]; }
"""


class Gen:
    def __init__(s, R): s.R, s.n = R, 0
    def lit(s):
        R = s.R
        n = R.choice([0, 1, 2, 7, 8, 31, 63, 255, 256, 0x7fff, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1, R.getrandbits(R.randrange(1, 64))])
        u = R.choice(['', '', 'u'])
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
        if k == 8: return 'few[%s]' % s.index(6, d)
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
        if k == 13: return '%s(%s)' % (R.choice('-~!'), e())
        if k == 14: return '(%s ? %s : %s)' % (e(), e(), e())
        if k == 15: return 'sizeof' + R.choice([' v', ' v.n.h', '(inner)', ' few', '(%s)' % R.choice(T), '(%s)' % e(), ' grid[0]', ' *q'])
        if k == 16: return 'sum(w + %d, %d)' % (R.randrange(2), R.randrange(4))
        if k == 17: return R.choice(['((%s) ^ (uint32_t)%s << 1)' % (e(), R.choice(s.vars)), 'mix(v.n, %s)' % e(), 'mix((inner){{%s, 2}, 3}, 1)' % R.choice(s.vars), 'table[%s].g(%s)' % (s.index(2, d - 1), e())])
        if k == 18: return '(%s, %s)' % (R.choice(s.vars), e())
        return R.choice(['SEVEN', '(q ? 2 : 3)', '(v.p ? 2 : 3)', '__builtin_ctzll(%s)' % e(), '(uint64_t)(%s)' % e(), '!!memcmp(out, w, %d)' % R.randrange(17)])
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
        if k == 5: return R.choice(['(%s)++;', '(%s)--;', '%s >>= 3;', '%s /= 3;', '%s %%= 7;', '%s <<= 1;']) % s.place(1, True)
        if k == 6: x, y = R.sample(s.vars[s.fixed:], 2); return R.choice(['%s = %s++;', '%s = %s--;', '%s = 1, %s = 2;', '%s = (%s += 3);']) % (x, y)
        if k == 7: return R.choice(['z = twice(&y, %s);' % s.e(1), 'memcpy(out + %d, w, %d);' % (R.randrange(9), R.randrange(9)), 'memset(&v.n, %s, sizeof v.n);' % s.e(1),
                                    'memcpy(&v.n, &table[%s].n, sizeof v.n);' % s.index(2, 1), 'memmove(out + %d, out + %d, %d);' % (R.randrange(9), R.randrange(9), R.randrange(9)), 'spread(out + %d, out + %d);' % (R.randrange(6, 13), R.randrange(4)),
                                    '{ *p++ = 1; p--; }', '{ p--; *p += 2; p++; }', '{ uint8_t *u = __builtin_alloca(%d); memset(u, y, 2); z = u[1]; }' % R.randrange(1, 9), '{ v.p = out + 3; z = v.p[1]; }', '__asm__("" : "+r"(z));'])
        if k < 10: return 'if (%s) %s' % (s.e(2), s.block(d, loop)) + R.choice(['', ' else ' + s.st(d - 1, loop)])
        s.n += 1; i = 'i%d' % s.n
        if k < 14:
            s.vars, s.fixed = [i] + s.vars, s.fixed + 1
            r = R.choice(['for (%s %s = 0; %s < %d; %s++) ' % (R.choice(T), i, i, R.randrange(6), i) + '%s', '{ int %s = 4; while (%s--) ' % (i, i) + '%s }']) % s.block(d, True)
            s.vars, s.fixed = s.vars[1:], s.fixed - 1
            return r
        if k == 14 and loop: return 'if (%s) %s;' % (s.e(1), R.choice(['break', 'continue']))
        if k == 15: return 'if (%s) return %s;' % (s.e(1), s.e(2))
        return s.block(d, loop)
    def func(s, name):
        R = s.R
        s.vars, s.fixed, s.arrs = ['a', 'b', 'c'], 0, [('w', 4)]
        r = 'uint64_t %s(uint8_t *out, uint64_t a, uint64_t b0, uint64_t c0) { uint32_t b = b0; uint8_t c = c0; uint32_t w[4] = {b, 1, c}, *p = w + 1; outer v = {1, {2}, -2, {{3, 4}, -5}, {6}}, *q = &v; int y = c, z = 0; ' % name
        for k in range(4): t = R.choice(T); r += '%s x%d = (%s)(%s); ' % (t, k, t, R.choice(['a', 'a >> 7', 'b', 'c', s.lit()])); s.vars.append('x%d' % k)
        r += '%s m[5] = {%s}; ' % (R.choice(T), ', '.join(R.choice(s.vars) for _ in range(R.randrange(1, 6)))); s.arrs.append(('m', 5)); s.vars += ['y', 'z']
        r += ' '.join(s.st(3) for _ in range(R.randrange(2, 8)))
        return r + ' memcpy(out + 16, w, 16); return %s; }\n' % ' ^ '.join('(uint64_t)%s * %du' % (x, 2 * k + 1) for k, x in enumerate(s.vars + ['m[0]', 'm[4]', 'v.b', 'v.a', 'v.n.c', '(x0 >> 4 >> 3)']))
