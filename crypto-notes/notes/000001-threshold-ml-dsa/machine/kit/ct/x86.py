"""Reads x86-64 instructions in AT&T syntax and says what each one shows to a timing or cache observer.
events(mnemonic, operands) gives a list of
  ('addr', operand)   the effective address        ('reg', name)  the value of a register (8 to 64 bits)
  ('load', op, size)  a value read from memory      ('vec', name)  all lanes of a vector register
  ('sign', name)      the sign bits of a mask       ('k', name)    a mask register"""
import re
PREFIX = {'rep', 'repz', 'repe', 'repnz', 'repne', 'lock', 'notrack', 'bnd', 'data16', 'cs', 'ds', 'addr32', 'rex64', '{vex}', '{evex}', '{vex3}', 'xacquire', 'xrelease'}
R64 = 'rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split()
REG = {}
for n, r in enumerate(R64):
    REG[r] = (n, 8)
    if n < 8:
        b = r[1:]; REG['e' + b] = (n, 4); REG[b] = (n, 2); REG[b[0] + 'l' if n < 4 else b + 'l'] = (n, 1)
        if n < 4: REG[b[0] + 'h'] = (n, 9)            # size code 9: bits 8 to 15
    else: REG[r + 'd'] = (n, 4); REG[r + 'w'] = (n, 2); REG[r + 'b'] = (n, 1); REG[r + 'l'] = (n, 1)
def split(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '({': d += 1
        if ch in ')}': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    return out + [cur.strip()] if cur.strip() else out
def parse(line):
    """(prefixes, mnemonic, operands) of one instruction without comment."""
    w = line.replace(';', ' ').split(None, 1); pre = []
    while w and w[0] in PREFIX and len(w) > 1: pre.append(w[0]); w = w[1].split(None, 1)
    return pre, w[0], split(w[1]) if len(w) > 1 else []
MEM = re.compile(r'^(?:%(\w\w):)?([^(%]*)(?:\((?:%(\w+))?(?:,\s*%(\w+))?(?:,\s*(\d))?\))?$')
def mem(op):
    """(segment, displacement, base, index, scale) or None for a register or an immediate."""
    op = re.sub(r'\{[^}]*\}', '', op).strip().lstrip('*')
    if not op or op[0] == '$' or (op[0] == '%' and ':' not in op): return None
    m = MEM.match(op)
    if not m: raise ValueError('operand ' + op)
    return m.group(1), m.group(2).strip(), m.group(3), m.group(4), int(m.group(5) or 1)
DIV = re.compile(r'^i?div[bwlq]?$'); BITS = re.compile(r'^(pdep|pext)[lq]?$')
FLOAT = re.compile(r'^v?(div|sqrt|rsqrt|rcp|mul|add|sub|fn?m(add|sub)\w*|cvt\w*|u?comi|min|max|round|hadd|dp)(ss|sd|ps|pd)?[lqxy]?$|^f[a-z]')
STRING = re.compile(r'^(movs|stos|cmps|scas|lods)[bwlq]?$')
NOMEM = re.compile(r'^(lea[wlq]?|nop[wlq]?|endbr64)$')
def is_jump(m): return m[0] == 'j' or m.startswith('loop')
def is_cond(m): return is_jump(m) and not m.startswith('jmp')
def is_float(m): return bool(FLOAT.match(m)) and not re.match(r'^(add|sub|mul|div|min|max)[bwlq]?$', m) and not m.startswith(('cvtsi', 'vcvtsi')) or m.startswith(('cvt', 'vcvt'))
def variable(m): return bool(DIV.match(m) or BITS.match(m)) or is_float(m)
CALLS = {'memcpy': 'rdi rsi rdx', 'memmove': 'rdi rsi rdx', 'memset': 'rdi rdx', 'memcmp': 'rdi rsi rdx', 'bcmp': 'rdi rsi rdx',
         '__udivti3': 'rdi rsi rdx rcx', '__umodti3': 'rdi rsi rdx rcx', '__divti3': 'rdi rsi rdx rcx', '__modti3': 'rdi rsi rdx rcx'}
def target(m, ops):
    """Name of the symbol that a call or jump goes to, else None."""
    if not (m.startswith('call') or is_jump(m)) or not ops: return None
    t = ops[0]; g = re.match(r'^\*?([\w.$]+)@GOTPCREL\(%rip\)$', t)
    if g: return g.group(1)
    return None if t[0] == '*' else t.split('@')[0]
def events(pre, m, ops):
    ev = []
    if NOMEM.match(m): return ev
    if STRING.match(m) and (not ops or any(mem(o) and mem(o)[0] in ('es', 'ds') or '(%r' in o for o in ops)) and not any('xmm' in o for o in ops) \
            and all(mem(o) or o in ('%al', '%ax', '%eax', '%rax') for o in ops):
        ev += [('reg', 'rdi')] if m[:4] != 'lods' else []
        ev += [('reg', 'rsi')] if m[:4] in ('movs', 'cmps', 'lods') else []
        return ev + ([('reg', 'rcx')] if any(p.startswith('rep') for p in pre) else [])
    if m.startswith('call') or is_jump(m):
        o = ops[0]
        if o[0] == '*':
            a = mem(o)
            if a is None: return [('reg', o[2:])]
            return ([('addr', o[1:])] if a[2] != 'rip' else []) + [('load', o[1:], 8)]
        return ev
    for o in ops:
        a = mem(o)
        if a is None: continue
        seg, disp, base, index, scale = a; clean = re.sub(r'\{[^}]*\}', '', o).strip()
        if index and index[1:3] == 'mm':
            ev += [('reg', base)] if base else []; ev.append(('vec', index))
            if 'gather' in m and ops[0][0] == '%' and 'mm' in ops[0]: ev.append(('sign', ops[0][1:]))
        elif seg in ('fs', 'gs'): ev += [('reg', r) for r in (base, index) if r]
        elif base == 'rip' or (base in (None, 'rsp') and not index): pass      # fixed by the control flow and the hashed stack pointer
        else: ev.append(('addr', clean))
        if 'maskmov' in m: ev.append(('sign', ops[1][1:]))
        ev += [('k', k) for p in ops for k in re.findall(r'\{%(k[1-7])\}', p)]
        if re.match(r'^bt[src]?[wlq]?$', m) and ops[0][0] == '%': ev.append(('reg', ops[0][1:]))     # the bit offset moves the address
    if DIV.match(m):
        o = ops[-1]; size = {'b': 1, 'w': 2, 'l': 4, 'q': 8}.get(m[-1] if m[-1] != 'v' else '', 0)
        if mem(o): ev.append(('load', o, size or 8))
        else: ev.append(('reg', o[1:])); size = REG[o[1:]][1] % 8 or 8
        ev += [('reg', {1: 'ax', 2: 'ax', 4: 'eax', 8: 'rax'}[size])] + ([('reg', {2: 'dx', 4: 'edx', 8: 'rdx'}[size])] if size > 1 else [])
    elif BITS.match(m): ev += [('reg', o[1:]) if not mem(o) else ('load', o, 8 if m[-1] == 'q' else 4) for o in ops[:2]]
    elif is_float(m): ev += [('vec', o[1:]) if 'mm' in o else ('reg', o[1:]) for o in ops if o[0] == '%' and (o[1:] in REG or 'mm' in o)]
    return ev
def moves_stack(m, ops):
    """Writes rsp by an amount that is not a constant."""
    return bool(ops) and ops[-1] == '%rsp' and not m.startswith(('cmp', 'test', 'push')) and not (m[:3] in ('add', 'sub') and ops[0][0] == '$') \
        and not (m.startswith('lea') and re.match(r'^-?\w*\(%rsp\)$', ops[0]))
SETS = re.compile(r'^(cmp|test|add|sub|and|or|xor|inc|dec|neg|shr|shl|sal|sar|adc|sbb|imul|mul|bt[src]?|bsf|bsr|tzcnt|lzcnt|popcnt|andn|blsr|blsi|blsmsk|bextr|bzhi|shld|shrd|rol|ror|xadd|cmpxchg)[bwlq]?$')
VSETS = re.compile(r'^(v?ptest|vtestp[sd]|v?u?comis[sd]|kortest[bwdq]|ktest[bwdq])$')
def value(o, m, ops):
    if o[0] == '$': return []
    if mem(o) is None: return [('reg', o[1:])] if o[1:] in REG else [('vec', o[1:])] if 'mm' in o else [('k', o[1:])]
    regs = [REG[p[1:]][1] for p in ops if p[1:] in REG]
    return [('load', o, {'b': 1, 'w': 2, 'l': 4, 'q': 8}.get(m[-1] if not regs else '', (regs or [8])[-1] % 8 or 8))]
def deciding(code):
    """code: list of (prefixes, mnemonic, operands). For each instruction that sets the flags of a conditional jump, the values that
    decide it: {index: (events before, events after)}. A branch on a secret is then seen also where it goes the same way in all runs."""
    out = {}
    for j, (_, m, _) in enumerate(code):
        if not is_cond(m): continue
        for i in range(j - 1, max(j - 40, -1), -1):
            _, s, ops = code[i]
            if s.startswith(('call', 'ret', 'jmp')): break
            if VSETS.match(s): out[i] = ([e for o in ops for e in value(o, s, ops) if e[0] != 'load'], []); break
            if not SETS.match(s): continue
            if s.startswith('test') and ops[0][0] == '$': out[i] = ([('mask', value(ops[1], s, ops)[0], int(ops[0][1:], 0))], [])
            elif s.startswith(('cmp', 'test', 'bt')): out[i] = ([e for o in dict.fromkeys(ops) for e in value(o, s, ops)], [])
            elif s.startswith('and'): out[i] = ([], value(ops[-1], s, ops))
            else: out[i] = (value(ops[-1], s, ops) if m not in ('je', 'jne', 'js', 'jns') and len(ops) < 3 else [], value(ops[-1], s, ops))
            break
    return out
