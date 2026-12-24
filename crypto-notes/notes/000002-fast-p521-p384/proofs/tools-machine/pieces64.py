"""pieces64.py: routines of asm/machine_aarch64.S as files that NistP/Machine reads, and lines of stage files for them (not trusted, but for cut)."""
import re


def cut(asm, name):
    """the routine between NAME_from and NAME_to with its data; paciasp and autiasp are no-ops in the model"""
    t = re.sub(r'/\*.*?\*/', '', open(asm).read(), flags=re.S)
    a, b = t.index('L%s_from:' % name), t.index('L%s_to:' % name)
    data = t[b:t.index('\t.text', b)].split('rodata\n', 1)[1]
    lines = lambda s: [l.strip() for l in s.split('\n') if l.strip() and not l.strip().startswith(('.cfi', 'text '))]
    body = [re.sub(r'^address ', 'FASTP_ADR ', l).replace('hint #25', 'nop').replace('hint #29', 'nop') for l in lines(t[a:b])[2:]]
    put = lambda ls: ''.join((l if l.endswith(':') or l.startswith('FASTP') else '  ' + l) + '\n' for l in ls)
    return '#include "fastp_asm_a64.h"\n/* Cut by pieces64.py; do not edit. */\nFASTP_TEXT %s\n  .p2align 6\n%s:\n%sFASTP_RODATA %s\n%s' % (name, name, put(body), name, put(lines(data)).replace('.p2align 6', '.p2align 6, 0x0'))


class Text:
    def __init__(s, text): s.lines = [l.strip() for l in text.split('\n') if l.strip() and not re.match(r'\s*(\.|#|/\*|FASTP_TEXT)', l)]

    def place(s, label, pattern, nth=0, after=0):
        """the place of an instruction behind the label, as the last label before it and a count"""
        k = 0
        for l in s.lines[s.lines.index(label + ':') + 1:]:
            if l.endswith(':'): label, k = l[:-1], 0; continue
            if re.fullmatch(pattern, l):
                if nth == 0: return '%s+%d' % (label, k + after)
                nth -= 1
            k += 1
        raise KeyError(pattern)


number = lambda a: str(a) if abs(a) < 1000 else hex(a)
span = lambda lo, hi: ' '.join('%s..%s' % (number(a), number(b)) for a, b in zip(lo, hi))
at = lambda base, offsets: ' '.join('[%s%+d]' % (base, o) for o in offsets)
stage = lambda name, label, *lines, doc='', kind='stage': '%s%s %s %s\n%send\n' % ('## %s\n' % doc if doc else '', kind, name, label, ''.join('  %s\n' % l for l in lines))

# P-521 with products in general registers (gen/hybrid521.go)
P, M58, TOP = 2**521 - 1, 2**58 - 1, 2**64
LANE = [1, 2, 4, 5, 7, 8, 0, 3, 6]
above = lambda more: [2**(58 - (i == 8)) - 1 + more for i in range(9)]
column = lambda a, b, c: sum(a[i] * b[(c - i) % 9] << (i > c) for i in range(9))
WORDS = 'a1 a2 a4 a5 a7 a8 a0 a3 a6 d6 d4 d5 d7 d8 d1 d2 d0 d3 w4 w5 w1 w2 w-2 w-1 w-5 w-4 w0 w-3 w3'.split()
STEADY = ['const v%d.%d %d' % (27 + k, h, x) for k, c in enumerate(((M58, M58), (M58, M58 >> 1), (-57, -58), (-6, 0), (1, 0))) for h, x in enumerate(c)]
BLOCK = [(k, x, h) for k in range(6) for x, h in ((1, 0), (2, 0), (0, 1), (1, 1), (0, 0), (2, 1))]
JOIN = ((0, 1), (2, 0), (1, 2))
near = lambda x: hex(x % P) if x % P < P // 2 else '-' + hex(P - x % P)
FORMATS = 'fmt product %s\n' % ' '.join(near(sum(s * pow(2, 58 * (3 * g + x) + 64 * h - 6, P) for g, (i, j) in enumerate(JOIN) for b, s in ((i, 1), (j, -1), (3 + g, 1)) if b == k)) for k, x, h in BLOCK)


def multiples(w):
    tape = lambda l: {l % 9: 8 << (l < 0)}
    parts = [tape(int(w[1:]))] if w[0] == 'a' else [tape(int(w[1:]) - 9)] if w[0] == 'd' else [tape(int(w[1:]) + k) for k in (-3, 0, 3)]
    return {i: sum(p.get(i, 0) for p in parts) for p in parts for i in p}


def vectors(d, name, base, o, hi): return ['%s %s r58 %s : %s' % (d, name, at(base, [o + 8 * LANE.index(i) for i in range(9)]), span([0] * 9, hi))]


def carried(d, name, base, o, hi):
    """five vectors, and behind them the factor for all uses"""
    return vectors(d, name, base, o, hi) + ['%s %ss word [%s%+d]x29 : %s' % (d, name, base, o + 80, span([0] * 29, [sum(c * hi[i] for i, c in multiples(w).items()) for w in WORDS]))] + \
        ['%s tie 0..0 : %ss.%d - %s' % (d, name, k, ' - '.join('%d*%s.%d' % (c, name, i) for i, c in multiples(w).items())) for k, w in enumerate(WORDS)]


def product(d, name, base, o, a, b):
    """a product that is not added up"""
    rs = span([-2**63 * (h and k < 3) for k, x, h in BLOCK], [TOP - 1 if not h else 2**63 - 1 if k < 3 else TOP - 1 for k, x, h in BLOCK])
    both = lambda k, x: '(%s.%d + 2^64*%s.%d)' % (name, BLOCK.index((k, x, 0)), name, BLOCK.index((k, x, 1)))
    return ['%s %s product [%s%+d]x36 : %s' % (d, name, base, o, rs), '%s dvd 64 : %s' % (d, ' '.join('%s.%d' % (name, i) for i, x in enumerate(BLOCK) if not x[2]))] + \
        ['%s tie 0..%s : %s - %s + %s' % (d, hex(64 * column(a, b, 3 * g + x)), both(i, x), both(j, x), both(3 + g, x)) for g, (i, j) in enumerate(JOIN) for x in range(3)]
