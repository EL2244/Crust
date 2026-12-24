"""mark.py PRINT OUT: a copy of printed C (prog.c, prog.h, prog_procs.c) that writes calls of its entries to a tape, and some calls of procedures to a list (record.h).
Loops, conditions, comparisons and results of procedures get marks, so that the calls that set a new mark can be told. A comparison tells how near its two sides are, and a loop the order of its length."""
import itertools, os, re, shutil, sys
src, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True); number = itertools.count(1); near = []
def outside(x, pattern):
    """x split at the matches that lie in no bracket"""
    parts, start = [], 0
    for m in re.finditer(pattern, x):
        if all(x.count(a, 0, m.start()) == x.count(b, 0, m.start()) for a, b in ('()', '[]')): parts += [x[start:m.start()], m[0]]; start = m.end()
    return parts + [x[start:]]
def pair(): near.append(next(number)); return f'{near[-1]}, {next(number)}'
def marked(x):
    for pattern in r' \? | : |, ', r' && | \|\| ', r' [&|^] ':
        if len(parts := outside(x, pattern)) > 1: return ''.join(p if i % 2 else f'MARK({next(number)}, {marked(p)})' if '&&' in pattern else marked(p) for i, p in enumerate(parts))
    if len(parts := outside(x, r' (<|<=|==|!=) ')) == 3: return f'NEAR({pair()}, {parts[0]},{parts[1]}, {parts[2]})'
    return f'({marked(x[1:-1])})' if x[0] == '(' and len(outside(x, '.(?=.)')) == 1 else x
whole = lambda x: f'MARK({next(number)}, {marked(x)})'
RULES = [(r'^( +)(if \(!commit)', lambda m: f'{m[1]}tape_commit = {next(number)}; {m[2]}'), (r'\bif \((.*)\) \{$', lambda m: f'if ({whole(m[1])}) {{'),
  (r'\breturn (.+);$', lambda m: f'return {whole(m[1])};'), (r'^( +(?:uint64_t )?\w+(?:\[\w+\])? [&|]?= )(.*(?:p_\w+\(| [=!<]= | < ).*);$', lambda m: f'{m[1]}{whole(m[2])};'),
  (r'\b(ct_(?:lt|le|eq|ne)\d\d)\(', lambda m: f'TEST({pair()}, {m[1]}, '), (r'\b(ct_sel\d\d)\(', lambda m: f'PICK({next(number)}, {m[1]}, '),
  (r'^ +for .*\{$', lambda m: f'{m[0]} SET(3 * {next(number)});'), (r'_end = (.*?); ', lambda m: f'_end = SIZE({[next(number) for _ in range(5)][0]}, {m[1]}); ')]
def listed(kind, name, arguments):
    """the procedure again, which first lists its arguments"""
    numbers, arrays, names = [], [], [re.search(r'(\w+)(\[.*)?$', a)[1] for a in arguments.split(', ')]
    for a, n in zip(arguments.split(', '), names):
        if size := re.search(r'(\d+)\]', a): arrays.append((n, f'{size[1]} * sizeof *{n}'))
        elif '*' in a: arrays.append((n, f'{n}_len * sizeof *{n}'))
        elif not (arrays and n == arrays[-1][0] + '_len'): numbers.append(n)
    row = lambda kind, items: f'({kind}[]){{{"".join(x + ", " for x in items)}0}}'
    return (f'static {kind} p_{name}({arguments}) {{ static uint64_t n_; if (!(++n_ & n_ - 1)) tape_list("{name}", n_, {len(numbers)}, {row("uint64_t", numbers)}, {len(arrays)}, '
            f'{row("const void *", [a for a, _ in arrays])}, {row("uint64_t", [b for _, b in arrays])}); return real_{name}({", ".join(names)}); }}')
first, *lines = open(src + '/prog.c').read().split('\n'); start = next(i for i, l in enumerate(lines) if re.match(r'static \w+ p_', l)); after = ''
for i in range(start, len(lines)):
    for pattern, new in RULES if lines[i][:2] == '  ' else [('^void prog_', 'static void tape_')]: lines[i] = re.sub(pattern, new, lines[i])
    if (m := re.fullmatch(r'static (?:inline |PROG_APART )?(\w+) p_(\w+)\((.*)\) \{', lines[i])) and 'prog_io' not in m[3] and m[3] != 'void': after = listed(*m.groups()); lines[i] = lines[i].replace(' p_', ' real_', 1)
    elif lines[i] == '}': lines[i] += '\n' + after; after = ''
count = next(number); head = f'''static unsigned char tape_mark[{3 * count}]; static int tape_commit; static uint64_t tape_side[{count}][2];
static const unsigned tape_near[] = {{{', '.join(map(str, near))}, 0}};
static void tape_list(const char *, uint64_t, int, const uint64_t *, int, const void *const *, const uint64_t *);
#ifndef SET
#define SET(k) (tape_mark[k] = 1)
#endif
#define MARK(k, x) __extension__ ({{ __typeof__(+(x)) x_##k = (x); SET(3 * k + (x_##k > 1 ? 2 : x_##k)); x_##k; }})
#define BOTH(k, a, b) __typeof__(+(a)) a_##k = (a); __typeof__(+(b)) b_##k = (b); tape_side[k][0] = a_##k; tape_side[k][1] = b_##k; \\
  SET(3 * k + (a_##k == b_##k ? 0 : a_##k + 1 == b_##k ? 1 : a_##k == b_##k + 1 ? 2 : a_##k < b_##k ? 3 : 4));
#define NEAR(k, l, a, op, b) __extension__ ({{ BOTH(k, a, b) a_##k op b_##k; }})
#define TEST(k, l, f, a, b) __extension__ ({{ BOTH(k, a, b) f(a_##k, b_##k); }})
#define SIZE(k, x) __extension__ ({{ uint64_t x_##k = (x); SET(3 * k + (x_##k >> 13 ? 14 : x_##k ? 64 - __builtin_clzll(x_##k) : 0)); x_##k; }})
#define PICK(k, f, c, a, b) f(MARK(k, c), a, b)'''
names = ' '.join(f'X({e})' for e in re.findall(r'(?m)^void prog_(\w+)\(const prog_io', open(src + '/prog.h').read()))
open(out + '/prog.c', 'w').write('\n'.join([first, head, *lines, f'#define TAPE_ENTRIES {names}', open(os.path.dirname(os.path.abspath(__file__)) + '/record.h').read()]))
for f in {'prog.h', 'prog_procs.c'} & set(os.listdir(src)): shutil.copy(f'{src}/{f}', out)
