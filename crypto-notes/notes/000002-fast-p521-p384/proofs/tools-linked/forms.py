#!/usr/bin/env python3
"""form(text): mnemonic, kinds of operands, which of them are one register, immediates.  forms.py mutate FILE.S|MAP: each instruction changed in each place, one at a time."""
import re, sys
G64 = 'rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split()
G32 = 'eax ecx edx ebx esp ebp esi edi'.split() + [r + 'd' for r in G64[8:]]
def form(t):
    t = re.sub(r'\bL\w+(\+\d+)?', 'L', t); n = {}
    if '%' in t or not re.search(r'\b[xwvqdsz]\d|\bsp\b', t):
        def r(m):
            s = m[1]
            if s in ('rsp', 'rip', 'cl'): return m[0]
            v = re.fullmatch(r'([xyz]mm|k)(\d+)', s)
            if v: return '%%%s%s%s' % (v[1], chr(65 + n.setdefault(v[1][-1] + v[2], len(n))), "'" * (int(v[2]) > 15))
            for c, L in ('r', G64), ('e', G32):
                if s in L: return '%%%s%s' % (c, chr(65 + n.setdefault(L.index(s), len(n))))
            return m[0]
        return re.sub(r'%(\w+)', r, re.sub(r'(?<![\w%])-?(0x[0-9a-f]+|\d+)\(', 'd(', t))
    t = re.sub(r'\{v(\d+)(\.\w+)-v(\d+)\.\w+\}', lambda m: '{' + ', '.join('v%d%s' % (k % 32, m[2]) for k in range(int(m[1]), int(m[1]) + (int(m[3]) - int(m[1])) % 32 + 1)) + '}', t)
    return re.sub(r'\b([xw]|[vqdshbz]|p)(\d+)\b', lambda m: m[1] + chr(65 + n.setdefault(('g' if m[1] in 'xw' else 'p' if m[1] == 'p' else 'v') + m[2], len(n))), t)
def mutants(t, siblings):
    mn, c = t.split()[0], set()
    c |= {s + t[len(mn):] for s in siblings - {mn}}
    put = lambda m, g, s: c.add(t[:m.start(g)] + s + t[m.end(g):])
    for m in re.finditer(r'%[xyz]mm(\d+)|\b[vq](\d+)\b', t):
        g = m.lastindex
        for d in 1, 2, 16: put(m, g, str(int(m[g]) ^ d))
    for m in re.finditer(r'\{v(\d+)(\.\w+)-v(\d+)\.\w+\}', t):
        for a, b in (1, 1), (-1, -1), (0, 1), (0, -1): put(m, 0, '{v%d%s-v%d%s}' % (int(m[1]) + a, m[2], int(m[3]) + b, m[2]))
    for m in re.finditer(r'%k(\d)', t):
        for d in 1, 2, 4: put(m, 1, str(int(m[1]) ^ d))
    for m in re.finditer(r'\b([xw])(\d+)\b', t): put(m, 2, str((int(m[2]) + 1) % 31)); put(m, 2, str(int(m[2]) ^ 8)); put(m, 1, 'w' if m[1] == 'x' else 'x')
    for m in re.finditer(r'%(\w+)', t):
        for L in G64, G32:
            if m[1] in L: put(m, 1, L[L.index(m[1]) ^ 1]); put(m, 1, L[L.index(m[1]) ^ 8])
    for m in re.finditer(r'[$#](-?(?:0x[0-9a-f]+|\d+))', t):
        v = int(m[1], 0)
        for x in v ^ 1, v + 1, v * 2, v ^ 8, v ^ 1 << max(v.bit_length() - 2, 0): put(m, 1, hex(x) if 'x' in m[1] else str(x))
    for m in re.finditer(r'(-?0x[0-9a-f]+|[-+]?\d+)?\(', t):
        v = int(m[1] or '0', 0)
        for x in v + 1, v + 8, v + 32, v - 8:
            put(m, 0, ('%+d(' % x) if (m[1] or '').startswith('+') else hex(x) + '(')
    for m in re.finditer(r',([1248])\)', t): put(m, 1, str(int(m[1]) // 2 or 2))
    for m in re.finditer(r'\[(\d)\]', t): put(m, 1, str(int(m[1]) ^ 1))
    for a, b in ('{z}', ''), ('{1to4}', ''), ('%ymm', '%zmm'), ('%ymm', '%xmm'), ('%xmm', '%ymm'), ('.16b', '.8b'), ('.16b', '.8h'), ('.2d', '.4s'), ('.4h', '.8h'), ('.4h', '.8b'), ('.4h', '.2s'), ('.d}', '.s}'), ('xzr', 'sp'), ('xzr', 'x30'), ('[sp', '[x29'):
        if a in t: c.add(t.replace(a, b).replace('1to4', {'%zmm': '1to8', '%xmm': '1to2'}.get(b, '1to4')))
    c.add(re.sub(r'\{%k\d\}(\{z\})?', '', t)); c.add(re.sub(r'(\{%k\d\})$', r'\1{z}', t)); c.add(re.sub(r'\], #\d+$', ']', t))
    if re.search(r'%ymm\d+$', t): c.add(t + '{%k1}')
    if '%r' in t and '(' not in t: c.add(re.sub(r'%(\w+)', lambda m: '%' + (G32[G64.index(m[1])] if m[1] in G64 else m[1]), t))
    if '%e' in t and '(' not in t: c.add(re.sub(r'%(\w+)', lambda m: '%' + (G64[G32.index(m[1])] if m[1] in G32 else m[1]), t))
    o = re.fullmatch(r'(\S+ (?:\$\w+,)?)(%\w+),(%\w+)(.*)', t) or re.fullmatch(r'(\S+ \S+, )(\S+), (\S+)()', t)
    if o: c.add(o[1] + o[3] + (',' if '%' in t else ', ') + o[2] + o[4])
    for m in re.finditer(r'\bL\w+_(\d+)$', t): put(m, 1, str(int(m[1]) ^ 1))
    return sorted(c - {t})
FAMILIES = ['vpaddq vpsubq vpandq vpxorq vporq vpandnq vpaddd vpsubd vpandd vpxord vpmullq vpmuludq vpmadd52luq vpmadd52huq vpermi2q vpermt2q vpermi2d vpsllvq', 'vpsrlq vpsllq vpsraq vpsrld vpslld vpshufd vpermq vprolq',
  'vmovdqu64 vmovdqa64 vmovdqu32 vmovdqa32 vmovdqu16 vmovdqu8 vpbroadcastq vpbroadcastd vpbroadcastw vpmovzxwq vpmovsxwq vpmovzxbq vpmovzxdq vpmovzxwd', 'vmovq vmovd movq', 'kmovw kmovb kmovd kmovq', 'kxnorw kxorw kxnorb kxnord kxnorq kxorb kxord kxorq korw kandw kandnw',
  'vptestmq vptestnmq vptestmd vpcmpltuq vpcmpleuq vpcmpltq vpcmpequq vpcmpnltuq vpcmpltud vpcmpeqq vpcmpgtq', 'je jne jae jb ja jbe jg jge jl jle js jns jo jno jmp call', 'add sub adc sbb and or xor cmp test mov lea imul',
  'addl subl andl orl xorl cmpl movl orq orw orb cmpq addq testq cmpw cmpb', 'shl shr sar rol ror', 'dec inc neg not push pop', 'ldmxcsr stmxcsr', 'vzeroupper vzeroall ret lfence nop', 'pxor por pand vpxor vpor xorps movdqa',
  'add sub orr eor and bic orn cmtst cmeq cmhi cmhs cmgt adds subs', 'shl ushr sshr sli sri usra', 'lsl lsr asr ror', 'tbl tbx', 'cbnz cbz', 'ld1 st1 ld2 ld1r ld4', 'ldp stp ldnp ldpsw', 'ldr str ldur', 'movi mvni', 'cmp cmn tst mov mvn neg']
if __name__ == '__main__':
    shape, by = lambda t: re.sub(r"'|[$#]-?\w+", '', form(t).partition(' ')[2]), {}
    for l in open(sys.argv[2]):
        if l.startswith('l\t'): t = l.rstrip('\n').split('\t')[-1]; by.setdefault(shape(t), set()).add(t.split()[0])
    for n, l in enumerate(open(sys.argv[2]), 1):
        if l.startswith('l\t'): f = l.rstrip('\n').split('\t'); n, t = f[1], f[-1]
        elif l.startswith('  ') and not l.startswith('  .'): t = l.strip()
        else: continue
        for m in mutants(t, {s for f in FAMILIES if t.split()[0] in f.split() for s in f.split()} | by.get(shape(t), set())): print(n, m, sep='\t')
