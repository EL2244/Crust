"""The changes that fuzz.py makes: each takes a random source, a text and the pool of lines, and gives a text of one or more lines."""
import re

OLD = 'ax cx dx bx sp bp si di'.split()
REGS = (['r' + x for x in OLD] + ['e' + x for x in OLD] + OLD + 'al cl dl bl spl bpl sil dil ah ch dh bh'.split() +
        ['r%d%s' % (i, s) for i in list(range(8, 16)) + [16, 31] for s in ('', 'd', 'w', 'b', 'l')] +
        ['%smm%d' % (c, i) for c in 'xyz' for i in (0, 1, 7, 8, 15, 16, 31, 32)] + ['xmm01', 'zmm00', 'mm0', 'mm7', 'st', 'st(1)', 'tmm0', 'bnd0'] +
        ['k%d' % i for i in range(9)] + 'rip eip riz eiz cs ds es fs gs ss cr0 dr0 axl'.split())
PREFIXES = ('{evex} {vex} {vex2} {vex3} {disp8} {disp16} {disp32} {load} {store} {rex} {rex2} {nf} {nooptimize} {EVEX} {Vex3} rex rex.w rex64 lock rep repz '
            'repne data16 data32 addr32 cs ds notrack bnd xacquire').split() + ['{ evex }', '{evex} {load}', '{evex} {store}', '{load} {evex}', '{vex3} {load}', '{evex}{load}', '{vex3}\t', '{disp32} {disp8}'] + \
    '{evex} {vex3} {disp8} {disp32} {load} {store}'.split() * 4
DECOS = ('{%k1} {%k7} {%k0} {k1} {%K1} {z} {Z} {%z} {%k1}{z} {z}{%k1} {%k1}{%k2} {z}{z} {1to2} {1to4} {1to8} {1to16} {1to32} {1to3} {1to} {1to08} {1TO8} {%1to8} '
         '{rn-sae} {sae} {} {{%k1}} {%k1 {%%k1} {1to8}{1to8} {1to8}{%k1} {k} {%k1}} {%k01}').split() + ['{ %k1 }', ' {%k1}', ' {%k1} {z}', '{% k1}', '{%k 1}', '{ z }', '{1 to 8}', '{1to 8}']
EDGES = [0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
         2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**64 + 1, 0xffffffffffffff80, 0xffffffff80000000, 0xffffffff7fffffff, 0xffffff80, 0xff80]
WORDS = 'linux unix sun i386 WIN32 defined include define if endif APP NO_APP line pragma error running public T B D N name nop ret rax L1 x_y fastp_hide'.split()


def number(r, v):
    a = abs(v)
    s = r.choice(['%d', '0x%x', '0X%X', '0x%X', '0x0%x', '0b{0:b}', '0B{0:b}', '0%o', '0%d', '%dl', '%dL', '%du', '0x%xh', '%xh', '%d.', '%d.0', '0d%d', '%db', '%df', '%dULL', '0x%x_'])
    return '-' * (v < 0) + (s.format(a) if '{' in s else s % a)


def expression(r, v):
    a, b = r.randrange(-9, 70), r.choice([1, 2, 3, 4, 8, 16, 2**32, 2**63])
    n = lambda x: r.choice(['%d', '0x%x']) % x if x >= 0 else '-%d' % -x
    return r.choice([
        '%s+%s' % (n(v - a), n(a)), '%s-%s' % (n(v + a), n(a)), '%s - %s' % (n(v + a), n(a)), '--' + n(v), '-+' + n(v), '+' + n(v), '- ' + n(v), '-(%s)' % n(v), '(%s)' % n(v),
        '%s*%s' % (n(v), n(b)), '%s * %s' % (n(b), n(v)), '%s*-1' % n(v), '-%s*%s' % (n(b), n(v)), '%s+%s*%s' % (n(a), n(v), n(b)), '%s*%s*%s' % (n(b), n(b), n(v)),
        '%s%%%s' % (n(v), n(b)), '%s %% %s' % (n(v), n(b)), '%s++%s' % (n(v), n(a)), '%s-+-%s' % (n(v), n(a)), '%s %s' % (n(v), n(a)), '%s-' % n(v), '%s*' % n(v),
        '0xffffffffffffffff+%s' % n(v), '%s-0xffffffffffffffff' % n(v), '0x8000000000000000*2+%s' % n(v), '-0x8000000000000000-%s' % n(v), '-0x8000000000000000+%s' % n(v),
        '0xffffffffffffffff-0xffffffffffffffff+' + n(v), '0x100000000*0x80000000+' + n(v), '.+' + n(v), '.', 'D+' + n(v), n(v) + '+D', 'D-' + n(v), '-D', '--D', '+D', 'D-D', 'T-B', 'D+D', '$' + n(v)])


def at(r, pat, s, f):
    m = list(re.finditer(pat, s))
    if not m: return None
    m = r.choice(m)
    return s[:m.start()] + f(m) + s[m.end():]


NUM = r'(?<![\w%.])-?(0x[0-9a-fA-F]+|\d+)(?![\w])'


def split(s):
    m = re.match(r'(\s*(?:\{\w+\}\s*)*)(\S+)[ \t]*(.*)', s, re.S)
    return (m[1], m[2], re.split(r',(?![^(]*\))', m[3]) if m[3] else []) if m else None


def join(p): return p[0] + p[1] + ' ' + ','.join(p[2])
def ops(f): return lambda r, s, pool: split(s) and f(r, split(s), pool)


def val(m):
    try: return int(m[0], 0)
    except ValueError: return 0


def address(r):
    reg = lambda: '%' + r.choice(['rax', 'rsp', 'rbp', 'r12', 'r13', 'rsi', 'rax', 'rsp', 'rbp', 'r12', 'r13', 'eax', 'esp', 'r13d', 'rip', 'riz', 'xmm1', 'ax', 'RSI', ' rsi'])
    d = r.choice(['', '0', '8', '-8', '127', '128', '-128', '-129', '64', '0x7fffffff', '-0x80000000', '0x80000000', '0xffffffff', 'D', 'D+8', '8+D', 'D+0x7fffffff', 'D-0x80000000',
                  'T', 'T+1', 'B', '1+2', ' 8', '8 ', '+8', '%fs:', '%ds:8', '*'])
    sc = r.choice(['1', '2', '4', '8', '0', '3', '16', '1+1', '2*2', '0x8', '', ' 4', '-1', '+2', '8-4'])
    return d + r.choice(['(%s)' % reg(), '(%s,%s)' % (reg(), reg()), '(%s,%s,%s)' % (reg(), reg(), sc), '(,%s,%s)' % (reg(), sc), '(,%s)' % reg(), '( %s , %s , %s )' % (reg(), reg(), sc),
                         '(%s,)' % reg(), '(%s,,%s)' % (reg(), sc), '()', '', '(%rip)', '(%rip)', '(%RIP)', '( %rip )', '((%s))' % reg(), '(8)(%s)' % reg(), '(%s)(%s)' % (reg(), reg())])


def operand(r):
    return r.choice([lambda: '%' + r.choice(REGS), lambda: '$' + number(r, r.choice(EDGES) * r.choice([1, -1])), lambda: address(r),
                     lambda: r.choice(['T', 'B', 'D', '$T', '*%rax', '*T', '{rn-sae}', '{sae}', '.', '1f', ''])])()


def put(r, p, k, new, drop): return join((p[0], p[1], p[2][:k] + new + p[2][k + drop:]))


CHARS = ' \t_.,:$%(){}+-*#@;/\\"\'?!=<>[]~^&|\f\v\r0aL'
LABELS = ['N:', 'N: ', 'N :', 'N::', '.N:', 'N:N:', 'N: Lm_x1:', '1:', 'N$:', 'N@x:', '"N":', 'nop:', 'La_1: La_2: La_3: La_4:', 'La_1: La_2: La_3: La_4: La_5:', 'x_y:', 'L_:', 'Lx_:',
          'FASTP_X:', 'N = 1;', ':', 'N.x:', '.L.N:', '.Lx_y:', 'nop_x:', 'rex_x:', 'N:\t', 'sun:', 'WIN64:', 'linux:', 'TARGET_OS_MAC:', 'Lsun_x:', 'jmp sun\nsun:',
          'leaq N(%rip), %rax\nN:\n  .p2align 4\n', 'leaq N(%rip), %rax\nN:\n  .skip 1, 0x90\n', 'leaq N(%rip), %rax\n  .p2align 4\nN:', 'jmp N\nN:\n  .p2align 4\n']
MARKS = ['#', '#', '#', '##', '# ', '#@', '# #', '//', '/*', '/* */', ';', ';#', '@', '!', '# %:', '# <:', '#:', '# 7 ', '#APP', '#NO_APP']
TAILS = ['??/', '??=', '??', '\\', '__FILE__', '_Pragma(', '_cdecl', '\u00e9', '\u2028', '(', ')', '((', ',', '7', '*', '?', '?=', '<x>', '%:%:', '{', '}', '\t', '$', '_x', 'x__', '_', '@', ';', '; nop', '!', '=', '<', '[', '~', '&', '|', '^', '`']
BLOCKS = ['/* %s */\n', '/* %s\n*/\n', '/*%s*/ \n', '/* %s * /\n*/\n', '/*/ %s */\n', '/* %s **/\n', '/***/\n', '/**/\n', '/* /* %s */\n', '/*\n#%s\n*/\n', '/*\n %s */\n', ' \t/* %s */\t\n',
          '#@ %s\n', '#@%s\n', ' #@ %s\n', '# @%s\n', '#\n', '#%s\n', 'N: #%s\n', 'N: # 7 %s\n', 'N:#%s\n', '/* "%s */\n', "/* '%s */\n", '/* // %s */\n', '#@ public-code\n',
          '/*\n# 7 "x"\n*/\n', '/*\n#APP\n*/\n', '/*\n#NO_APP\n*/\n', '/* %s\n%s */\n', '/* *??/\n/ nop /* */\n', '/* *\\\n/ nop /* */\n', '/* %s *\n/ */\n', '%:define nop ret\n', '/**/#define nop ret\n']
LINE = [
    ('space', lambda r, s, _: at(r, r'', s, lambda m: r.choice([' ', '\t', '  ']))),
    ('space', lambda r, s, _: at(r, r'[ \t]+', s, lambda m: r.choice(['', '\t', ' \t ']))),
    ('case', lambda r, s, _: at(r, r'[a-z]\w*', s, lambda m: r.choice([m[0].upper(), m[0].capitalize(), m[0][:-1] + m[0][-1].upper()]))),
    ('suffix', ops(lambda r, p, _: join((p[0], p[1] + r.choice(['b', 'w', 'l', 'q', 'x', 'y', 'z', 'd', 's', '.s', '.d8', '.d32', ',pt', 'll']), p[2])))),
    ('suffix', ops(lambda r, p, _: join((p[0], p[1][:-1] + r.choice(['', 'b', 'w', 'l', 'q', 'd']), p[2])))),
    ('mnemonic', ops(lambda r, p, pool: join((p[0], (split(r.choice(pool)) or p)[1], p[2])))),
    ('mnemonic', ops(lambda r, p, _: join((p[0], p[1][1:] if p[1][0] == 'v' else 'v' + p[1], p[2][:r.choice([2, 3, 4])])))),
    ('prefix', lambda r, s, _: '  ' + r.choice(PREFIXES) + r.choice([' ', ' ', '', '\t', '; ', '\n  ']) + s.strip()),
    ('decoration', ops(lambda r, p, _: p[2] and (lambda k: put(r, p, k, [p[2][k] + r.choice(DECOS)], 1))(r.choice([len(p[2]) - 1, r.randrange(len(p[2]))])))),
    ('decoration', lambda r, s, _: at(r, r'(?<=\S)\{[^}]*\}', s, lambda m: r.choice(DECOS + ['']))),
    ('number', lambda r, s, _: at(r, NUM, s, lambda m: number(r, val(m)))),
    ('number', lambda r, s, _: at(r, NUM, s, lambda m: '%#x' % (r.choice(EDGES) * r.choice([1, 1, -1]) + r.choice([0, 0, 1, -1])))),
    ('expression', lambda r, s, _: at(r, NUM, s, lambda m: expression(r, val(m)))),
    ('expression', lambda r, s, _: at(r, r'(?<![\w)])(?=\()', s, lambda m: expression(r, r.choice(EDGES[:14])))),
    ('register', lambda r, s, _: at(r, r'%\w+', s, lambda m: '%' + r.choice(REGS))),
    ('register', lambda r, s, _: at(r, r'%[xyz]mm', s, lambda m: '%' + r.choice('xyz') + 'mm')),
    ('register', lambda r, s, _: re.sub(r'%[xyz]mm', '%' + r.choice('xyz') + 'mm', s)),
    ('register', lambda r, s, _: at(r, r'%', s, lambda m: r.choice(['', '%%', '% ', '$', '*%']))),
    ('address', lambda r, s, _: at(r, r'[^\s,]*\([^)]*\)', s, lambda m: address(r))),
    ('operands', ops(lambda r, p, _: join((p[0], p[1], r.sample(p[2], len(p[2])))))),
    ('operands', ops(lambda r, p, _: p[2] and put(r, p, r.randrange(len(p[2])), [], 1))),
    ('operands', ops(lambda r, p, _: put(r, p, r.randrange(len(p[2]) + 1), [r.choice(p[2] + [operand(r)])], 0))),
    ('operands', ops(lambda r, p, _: p[2] and put(r, p, r.randrange(len(p[2])), [operand(r)], 1))),
    ('label', lambda r, s, _: r.choice(LABELS) + r.choice(['', ' ', '\n']) + s),
    ('comment', lambda r, s, _: s + r.choice([' ', '', '\t']) + r.choice(MARKS) + ' '.join(r.sample(WORDS + TAILS, r.randrange(4)))),
    ('comment', lambda r, s, _: r.choice(BLOCKS).replace('%s', ' '.join(r.sample(WORDS + ['*', '/', '#', '"', "'", '(', ';', '//', '/*'], r.randrange(3)))) + s),
    ('character', lambda r, s, _: at(r, r'', s, lambda m: r.choice(CHARS))),
    ('character', lambda r, s, _: at(r, r'.', s, lambda m: r.choice(['', m[0] * 2, r.choice(CHARS)]))),
    ('lines', lambda r, s, pool: s + '\n  ' + r.choice(pool).strip()),
    ('lines', lambda r, s, pool: r.choice(['  jmp T', '  callq B', '  retq', '  ud2', '  jne B', '  leaq N(%rip), %rax', '  leaq T(%rip), %rax', 'N:', '  jmp N\nN:', '  callq B\nN:']) + '\n' + s),
]
DIRECTIVES = ['.p2align %s' % a for a in ('4', '4, 0x90', '6,0x90', '4, 0xcc', '4,', '4,,', '4,,7', '4, 0', '0', '12', '1, 144', '4, -112', '4, 0x190', '04', '2*2')] + \
    ['.skip %s' % a for a in ('1, 0x90', '3,0x90', '0', '0, 1', '2', '2, 0xcc', '-1, 0x90', '1+1, 0x90', '1, 0x190', '1, -112', '', ', 0x90', '300, 0x90')] + \
    ['.zero %s' % a for a in ('1', '0', '2, 0x90', '8', '3, 1', '-1')] + \
    ['.cfi_def_cfa %rsp, 8', '.cfi_def_cfa_offset 16', '.cfi_def_cfa_register %rbp', '.cfi_adjust_cfa_offset -8', '.cfi_offset %rbx, -16', '.cfi_restore %rbx', '.cfi_escape 0xf, 3, 0x77, 8, 6',
     '.cfi_remember_state\n  .cfi_restore_state', 'FASTP_END a_x\nFASTP_STATIC s_x', 'FASTP_END a_x\nFASTP_TEXT u_x\nFASTP_STATIC s_x', 'FASTP_TEXT u_x', 'FASTP_TEXT', 'FASTP_RODATA u_x\n  .quad 1\nFASTP_TEXT v_x',
     'FASTP_END a_x\nFASTP_LOCAL N', 'FASTP_END a_x\nFASTP_FUNC N', 'FASTP_END a_x\n  .p2align 4\nFASTP_STATIC N', 'FASTP_END', 'FASTP_DATA N']
DATA = ['.quad 1', '.quad -1, 0xffffffffffffffff', '.long 1, -1', '.long 0xffffffff, -0x80000000', '.short 0xffff, -0x8000', '.byte 255, -128', '.byte 1', '.byte', '.quad', '.zero 3', '.skip 5, 7',
        '.byte 1\n  .p2align 3, 0', '.byte 1\n  .p2align 6, 0x0', '.byte 1\n  .p2align 7, 0\nN:', '.p2align 0, 0', 'N:', 'FASTP_DATA N', 'FASTP_RODATA u_x\nN:', 'FASTP_RODATA\nN:', '.skip 2, 255', '.skip 2, -1',
        '.skip 2, 256', '.zero 2, 9', '.skip -2, 1', '.short 1, 2, 3', '.quad 0x123456789abcdef0']


def make(r, used, listed, other, n, quad):
    out, seen = [], set()
    while len(out) < n:
        kind = r.random()
        pool = used if kind < .4 else listed if kind < .7 else DIRECTIVES if kind < .8 else other if kind < .87 else DATA
        s, how = '  ' + r.choice(pool).strip(), []
        if s.startswith(('  FASTP', '  N:', '  #', '  /*')): s = s[2:]
        for _ in range(r.choice([1, 1, 2, 2, 3]) if kind < .7 else r.choice([0, 1, 1, 2, 3])):
            name, f = r.choice(LINE)
            t = f(r, s, pool)
            if t and t != s: s = t; how.append(name)
        if s in seen: continue
        if r.random() < .95 and (re.search(r'\.(skip|zero|p2align.*,)(?![^\n#]*0x90)', s) if kind < .87 else re.search(r'RODATA.*$', s)): continue      # slow to compare
        seen.add(s)
        out.append((s, quad, how) if kind < .87 else ('  leaq D(%rip), %rax', s, how))
    return out
