"""Taint on the instructions of the compiler. Each byte of memory has a shadow byte at the same address plus the base of gs, each
register a shadow in ct_T. lines() gives code that moves the shadows as the instruction moves the values; it uses ymm16, ymm17 and k7
only and leaves the flags alone. A result is secret if any byte of a source is; plain moves keep the bytes apart."""
import re
from x86 import *
CF, ZF = ('ct_T+1024(%rip)', 8), ('ct_T+1056(%rip)', 8)              # carry; the other flags
SUF = {'b': 1, 'w': 2, 'l': 4, 'q': 8}
def vsize(r): return {'x': 16, 'y': 32}[r[0]]
def isvec(o): return o[:1] == '%' and o[2:4] == 'mm'
def gpr(r): n, s = REG[r]; return (f'ct_T+{32*n + (s == 9)}(%rip)', 1 if s == 9 else s)
def memsize(m, ops):
    b = m[1:] if m[0] == 'v' else m; v = [vsize(o[1:]) for o in ops if isvec(o)]
    if not v:
        g = re.match(r'^mov[zs]([bwl])[wlq]$', m)
        if g: return SUF[g.group(1)]
        if m.startswith('set'): return 1
        if m.startswith('crc32'): return SUF[m[-1]]
        regs = [gpr(o[1:])[1] for o in ops if o[1:] in REG]
        if m[-1] in SUF and (not regs or re.match(r'^(sh|sa|ro|rc)[lr][bwlq]$', m)): return SUF[m[-1]]
        return regs[-1]
    g = re.match(r'^pmov[zs]x([bwd])([wdq])$', b); W = {'b': 1, 'w': 2, 'd': 4, 'q': 8}
    if g: return v[-1] * W[g.group(1)] // W[g.group(2)]
    g = re.match(r'^(?:pbroadcast|pinsr|pextr)([bwdq])$', b)
    if g: return W[g.group(1)]
    if b in ('movd', 'movss', 'broadcastss', 'insertps', 'extractps'): return 4
    if b in ('movq', 'movsd', 'movlps', 'movhps', 'movlpd', 'movhpd', 'broadcastsd') or (b == 'movddup' and v[-1] == 16): return 8
    if re.match(r'^(broadcast[if]128|insert[if]128|extract[if]128)$', b): return 16
    if re.match(r'^ps(ll|rl|ra)[wdq]$', b): return 16
    return max(v)
def place(o, m, ops):
    if o[0] == '$': return None
    if isvec(o): return (f'ct_T+{512 + 32*int(o[4:])}(%rip)', vsize(o[1:]))
    if o[1:] in REG: return gpr(o[1:])
    a = mem(o)
    if a[0] or '@' in a[1]: return None
    return ('%gs:' + o, memsize(m, ops))
LD = {1: 'vpbroadcastb', 2: 'vpbroadcastw', 4: 'vpbroadcastd', 8: 'vpbroadcastq', 16: 'vbroadcasti32x4', 32: 'vmovdqu64'}
def gather(src):
    """ymm16 = all ones if a byte of a source is secret, else zero."""
    src = list(dict.fromkeys(s for s in src if s))
    if not src: return ['vpxorq %xmm16, %xmm16, %xmm16']
    out = [f'{LD[src[0][1]]} {src[0][0]}, %ymm16']
    for s in src[1:]: out += [f'{LD[s[1]]} {s[0]}, %ymm17', 'vporq %ymm17, %ymm16, %ymm16']
    big = max(s[1] for s in src)
    if big == 32: out += ['vpermq $0x4e, %ymm16, %ymm17', 'vporq %ymm17, %ymm16, %ymm16']
    if big >= 16: out += ['vpshufd $0x4e, %ymm16, %ymm17', 'vporq %ymm17, %ymm16, %ymm16']
    if big > 1: out += ['vptestmq %ymm16, %ymm16, %k7', 'vpmovm2q %k7, %ymm16']
    return out
def put(d, reg, vex):
    """Writes ymm16 to the shadow d. reg: a register, whose upper part a short write clears."""
    if d is None: return []
    a, n = d
    if reg == 'g' and n == 4: return ['vpmovzxdq %xmm16, %xmm17', f'vmovq %xmm17, {a}']
    if reg == 'v' and n == 16 and vex: return ['vmovdqa64 %xmm16, %xmm17', f'vmovdqu64 %ymm17, {a}']
    return [{1: 'vpextrb $0, %xmm16, ', 2: 'vpextrw $0, %xmm16, ', 4: 'vmovd %xmm16, ', 8: 'vmovq %xmm16, ', 16: 'vmovdqu64 %xmm16, ', 32: 'vmovdqu64 %ymm16, '}[n] + a]
def kind(o): return 'v' if isvec(o) else 'g' if o[1:] in REG else 'm'
def cond(c):
    return [CF] if c in ('b', 'ae', 'c', 'nc', 'nb', 'nae') else [CF, ZF] if c in ('a', 'be', 'na', 'nbe') else [ZF]
def check(src, n): return gather(src) + [f'vporq ct_flag+{16*n}(%rip), %xmm16, %xmm16', f'vmovdqu64 %xmm16, ct_flag+{16*n}(%rip)']
MOVE = re.compile(r'^(mov[bwlq]?|movabsq|movz[bw][wlq]|v?movdq[au]|v?mov[au]p[sd]|v?lddqu|v?movntdqa?|v?movd|v?movq)$')
FRESH = re.compile(r'^(movs[bwl][wlq]|popcnt[wlq]?|[lt]zcnt[wlq]?|bs[fr][wlq]?|andn[lq]?|bextr[lq]?|bzhi[lq]?|pdep[lq]?|pext[lq]?|s(ar|hl|hr)x[lq]?|rorx[lq]?|'
                   r'bls(r|i|msk)[lq]?|pmovmskb|movmskp[sd]|pextr[bwdq]|extractps|pshufd|pshuf[lh]w|pmov[zs]x\w\w|pabs[bwd]|movddup|movs[lh]dup|phminposuw|movbe[wlq]?)$')
INPLACE = re.compile(r'^(add|sub|and|or|xor|adc|sbb|imul|sh[lr]d?|sa[lr]|ro[lr]|rc[lr]|neg|not|inc|dec|bswap|bt[src]|crc32)[bwlq]?$')
SSE = re.compile(r'^(p(add|sub|mul|madd|and|or|xor|cmp|min|max|sll|srl|sra|unpck|ack|shufb|align|blend|avg|sad|sign|hadd|hsub|insr)\w*|(and|andn|or|xor|shuf|unpck[lh]|blendv?)p[sd]|mov[lh]p[sd]|movlhps|movhlps|movs[sd]|insertps)$')
VEX = re.compile(r'^v(p(add|sub|mul|madd|and|or|xor|cmp|min|max|sll|srl|sra|unpck|ack|shuf|align|blend|avg|sad|sign|hadd|hsub|insr|extr|abs|erm|broadcast|movzx|movsx|movmskb|hminposuw)\w*|'
                 r'(and|andn|or|xor|shuf|unpck[lh]|blendv?|movmsk)p[sd]|mov[lh]p[sd]|movlhps|movhlps|movs[sd]|movddup|movs[lh]dup|insertps|extractps|(insert|extract|broadcast)[if]128|broadcasts[sd]|perm2[if]128)$')
CLEARS = re.compile(r'^v?(xor|sub|pxor|xorp[sd]|psub[bwdq]|pcmpeq[bwdq]|pcmpgt[bwdq]|pandn|andnp[sd])[bwlq]?$')
def lines(pre, m, ops, site):
    """site(text) gives the number of a new place where a secret must not stand."""
    P = lambda o: place(o, m, ops); out = []; g = gpr
    for o in ops:
        a = None if m.startswith(('lea', 'nop')) or ((is_jump(m) or m.startswith('call')) and o[0] != '*') else mem(o)
        if a and [r for r in a[2:4] if r and r not in ('rip', 'rsp')]:
            if a[3] and 'mm' in a[3]: raise ValueError('gather')
            out += check([g(r) for r in a[2:4] if r and r != 'rip'], site('secret address'))
    if re.fullmatch(r'bt[src]?[wlq]?', m) and ops[0][0] == '%' and mem(ops[1]): out += check([P(ops[0])], site('secret bit offset'))
    if variable(m): out += check([P(o) for o in ops] + ([g('rax'), g('rdx')] if DIV.match(m) and m[-1] not in 'lwb' and ops[0][1] != 'e' else
                                 [g('eax'), g('edx')] if DIV.match(m) else []), site('secret operand'))
    if moves_stack(m, ops): out += check([P(o) for o in ops[:-1] if not m.startswith('lea')] + [g(r) for r in (mem(ops[0]) or [0]*4)[2:4] if r and m.startswith('lea')], site('secret stack pointer'))
    if m in ('endbr64', 'ud2', 'pause', 'int3', 'cld') or m.startswith(('nop', 'prefetch', 'ret')): return out
    if is_cond(m): return out + check(cond(m[1:]), site('secret branch'))
    if is_jump(m) or m.startswith('call'):
        if ops[0][0] == '*': out += check([('%gs:' + ops[0][1:], 8) if mem(ops[0]) else g(ops[0][2:])] if '@' not in ops[0] else [], site('secret target'))
        return out + (gather([]) + put(('%gs:-8(%rsp)', 8), 'm', 0) if m[0] == 'c' else [])
    if STRING.match(m) and not any(isvec(o) for o in ops):
        if m[:4] not in ('movs', 'stos'): raise ValueError(m)
        rep = any(p.startswith('rep') for p in pre); n = SUF[m[-1]]
        out += check([g('rdi')] + [g('rsi')] * (m[0] == 'm') + [g('rcx')] * rep, site('secret address or count'))
        return out + ['leaq -128(%rsp), %rsp', f'pushq ${n + 16 * rep + 32 * (m[0] == "m")}', 'call ct_string', 'leaq 136(%rsp), %rsp']
    if m.startswith('push'): return out + ([f'vmovq {P(ops[0])[0]}, %xmm16'] if ops[0][0] == '%' else gather([P(ops[0])])) + put(('%gs:-8(%rsp)', 8), 'm', 0)      # a saved register keeps its taint byte by byte
    if m.startswith('pop') and not m.startswith('popcnt'): return out + ['vmovq %gs:(%rsp), %xmm16'] + put(P(ops[0]), 'g', 0)
    if m.startswith('leave'): return out + check([g('rbp')], site('secret stack pointer')) + gather([('%gs:(%rbp)', 8)]) + put(g('rbp'), 'g', 0)
    if m == 'vzeroupper': return out + gather([]) + [f'vmovdqu64 %xmm16, ct_T+{528 + 32*i}(%rip)' for i in range(16)]
    W = {'cqto': ('rax', 'rdx'), 'cltd': ('eax', 'edx'), 'cltq': ('eax', 'rax'), 'cwtl': ('ax', 'eax'), 'cbtw': ('al', 'ax'), 'cwtd': ('ax', 'dx')}
    if m in W: return out + gather([g(W[m][0])]) + put(g(W[m][1]), 'g', 0)
    if m in ('clc', 'stc'): return out + gather([]) + put(CF, 'm', 0)
    flags = lambda: put(CF, 'm', 0) + put(ZF, 'm', 0)
    if m.startswith('mulx'): return out + gather([P(ops[0]), g('rdx' if P(ops[1])[1] == 8 else 'edx')]) + put(P(ops[1]), 'g', 0) + put(P(ops[2]), 'g', 0)
    if re.match(r'^i?(mul|div)[bwlq]?$', m) and len(ops) == 1:
        n = P(ops[0])[1]; a, d = {1: ('ax', 'ax'), 2: ('ax', 'dx'), 4: ('eax', 'edx'), 8: ('rax', 'rdx')}[n]
        return out + gather([P(ops[0]), g('al' if n == 1 and 'mul' in m else a)] + [g(d)] * ('div' in m)) + put(g(a), 'g', 0) + put(g(d), 'g', 0) + flags()
    if m.startswith('xchg'): return out + gather([P(o) for o in ops]) + put(P(ops[0]), kind(ops[0]), 0) + put(P(ops[1]), kind(ops[1]), 0)
    if re.match(r'^(cmp|test)[bwlq]?$', m) or VSETS.match(m):
        return out + gather([P(o) for o in ops]) + put(ZF, 'm', 0) + (gather([]) if m.startswith('test') else []) + put(CF, 'm', 0)
    if re.match(r'^bt[wlq]?$', m): return out + gather([P(o) for o in ops]) + put(CF, 'm', 0)
    d, k, vex = P(ops[-1]), kind(ops[-1]), m[0] == 'v'
    # movhlps writes the low half alone, from the high half of its source
    if m == 'movhlps': return out + [f'vmovq ct_T+{520 + 32*int(ops[0][4:])}(%rip), %xmm16', f'vmovq %xmm16, ct_T+{512 + 32*int(ops[1][4:])}(%rip)']
    if 'maskmov' in m: return out + check([P(ops[1])], site('secret mask')) + gather([P(o) for o in (ops if k == 'm' else ops[:-1])]) + put(d, k, 1)
    if m.startswith('set'): return out + gather(cond(m[3:])) + put(d, k, 0)
    if m.startswith('cmov'):
        c = m[4:]; c = c[:-1] if c[-1] in 'wlq' and c not in ('l', 'nl') and (len(c) > 1) and c[:-1] in 'a ae b be c e g ge l le na nae nb nbe nc ne ng nge nl nle no np ns nz o p s z'.split() else c
        return out + gather([P(o) for o in ops] + cond(c)) + put(d, k, 0)
    if m.startswith('lea'): return out + gather([g(r) for r in mem(ops[0])[2:4] if r and r != 'rip']) + put(d, k, 0)
    if CLEARS.match(m) and len(ops) >= 2 and ops[0] == ops[1] and ops[0][0] == '%': return out + gather([]) + put(d, k, vex) + (flags() if k == 'g' else [])
    if MOVE.match(m) or (m in ('movss', 'movsd', 'vmovss', 'vmovsd') and len(ops) == 2 and 'm' in (kind(ops[0]), k)):
        s = P(ops[0])
        if s is None: return out + gather([]) + put(d, k, vex)
        n = min(s[1], d[1], 4 if m in ('movd', 'vmovd') and 8 not in (s[1], d[1]) else 8 if m in ('movq', 'vmovq') else 32)
        ld = {1: [f'vpbroadcastb {s[0]}, %xmm16', 'vpsrlq $56, %xmm16, %xmm16', 'vmovq %xmm16, %xmm16'], 2: [f'vpbroadcastw {s[0]}, %xmm16', 'vpsrlq $48, %xmm16, %xmm16', 'vmovq %xmm16, %xmm16'],
              4: [f'vmovd {s[0]}, %xmm16'], 8: [f'vmovq {s[0]}, %xmm16'], 16: [f'vmovdqu64 {s[0]}, %xmm16'], 32: [f'vmovdqu64 {s[0]}, %ymm16']}[n]
        return out + ld + put(d if k != 'm' else (d[0], n), k, vex)
    if FRESH.match(m) or VEX.match(m) or (m.startswith('imul') and len(ops) == 3):
        sets = re.match(r'^(popcnt|[lt]zcnt|bs[fr]|andn[lq]?$|bextr|bzhi|bls|imul)', m)
        return out + gather([P(o) for o in ops[:-1]]) + put(d, k, vex) + (flags() if sets else [])
    if SSE.match(m):
        if k == 'm': return out + gather([P(o) for o in ops[:-1]]) + put(d, k, 0)
        return out + gather([P(o) for o in ops]) + put(d, k, 0)
    if INPLACE.match(m):
        b = m[:3]; src = [P(o) for o in ops]
        if b == 'sbb' and ops[0] == ops[1]: src = []
        if (b[:2] == 'or' and ops[0] == '$-1') or (b == 'and' and ops[0] == '$0'): src = []
        if b in ('adc', 'sbb', 'rcl', 'rcr'): src.append(CF)
        out += gather(src) + put(d, k, 0)
        if b in ('not', 'bsw', 'crc'): return out
        if ops[0] == '%cl': return out + gather(src + [CF]) + put(CF, 'm', 0) + gather(src + [ZF]) + put(ZF, 'm', 0)
        if b in ('inc', 'dec'): return out + put(ZF, 'm', 0)
        if b in ('rol', 'ror', 'rcl', 'rcr'): return out + put(CF, 'm', 0) + gather(src + [ZF]) + put(ZF, 'm', 0)
        if b[:2] == 'bt': return out + put(CF, 'm', 0)
        if b in ('and', 'xor') or b[:2] == 'or': return out + put(ZF, 'm', 0) + gather([]) + put(CF, 'm', 0)
        return out + flags()
    raise ValueError('no rule for ' + m)
