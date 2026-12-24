#!/usr/bin/env python3
"""rewrite.py fast|call|taint IN.s OUT.s SITES.txt [FIRST]
Puts an event before each instruction that reveals something (x86.py) and at the head of each basic block. Flags, red zone and
registers stay as they are, so the instructions of the compiler run unchanged. fast: a hash in line; call: ct_event(site, value);
taint: shadows of shadow.py in place of events.
SITES.txt gets one line for each site; the notes on variable-time instructions and outside calls go to stdout."""
import os, sys, re
from x86 import *
import shadow
mode, src, dst, sites_file = sys.argv[1:5]; first = int(sys.argv[5]) if len(sys.argv) > 5 else 1
# the calls of the C library, also those through a register, go to versions that report their arguments or move the shadows
NEW = {'memcpy': 'memmove', 'memmove': 'memmove', 'memset': 'memset', 'memcmp': 'memcmp', 'bcmp': 'memcmp'}
lines = [l if l.lstrip().startswith('.') else re.sub(r'(?<![\w.$])(memcpy|memmove|memset|memcmp|bcmp)(?![\w.$])', lambda m: ('ct_t_' if mode == 'taint' else 'ct_') + NEW[m.group(1)], l)
         for l in open(src).read().split('\n')]
def strip(l):
    if '"' in l and l.lstrip().startswith('.'): return l.strip()
    return l.split('#')[0].strip()
LABEL = re.compile(r'^([\w.$@]+|"[^"]*"):\s*(.*)$')
def walk():
    sec, stack = '.text', []
    for l in lines:
        s = strip(l)
        if s.startswith(('.section', '.pushsection')):
            if s.startswith('.push'): stack.append(sec)
            prev = sec; sec = s.split(None, 1)[1].split(',')[0].strip().strip('"')
        elif s in ('.text', '.data', '.bss'): sec = s
        elif s == '.popsection': sec = stack.pop()
        yield l, s, sec
heads, funcs, defined, code = set(), set(), set(), []
for l, s, sec in walk():
    m = LABEL.match(s)
    if m: defined.add(m.group(1)); s = m.group(2)
    if s.startswith('.type') and 'function' in s: funcs.add(s.split()[1].split(',')[0])
    elif re.match(r'\.(quad|long|8byte|4byte)\s', s) and not sec.startswith(('.debug', '.eh_', '.gcc_except', '.note')): heads |= set(re.findall(r'\.L\w+', s))
    elif s and s[0] != '.' and sec.startswith('.text'):
        pre, mn, ops = parse(s); t = target(mn, ops); code.append((pre, mn, ops))
        if t and is_jump(mn): heads.add(t)
        if mn.startswith('lea'): heads |= set(re.findall(r'\.L\w+', s))
out, sites, notes, files = [], [], {}, {}
fn, loc, pending = '?', '', []
def site(what): sites.append(f'{first + len(sites)}\t{fn}\t{loc}\t{what}'); return first + len(sites) - 1
def emit(load, what):
    n = site(what); out.append('\tmovq %rax, ct_s0(%rip)'); out.extend('\t' + x for x in load)
    if mode == 'fast':
        out.extend('\t' + x for x in ('movq %rcx, ct_s1(%rip)', 'movq ct_g(%rip), %rcx', 'leaq (%rcx,%rax), %rcx', 'rorx $23, %rcx, %rcx',
                   'crc32q %rcx, %rax', f'leaq {n}(%rcx,%rax,8), %rcx', 'movq %rcx, ct_g(%rip)', 'movq ct_s1(%rip), %rcx', 'movq ct_s0(%rip), %rax'))
    else:
        out.extend('\t' + x for x in ('movq %rax, ct_val(%rip)', f'movq ${n}, ct_site(%rip)', 'movq ct_s0(%rip), %rax',
                   'leaq -128(%rsp), %rsp', 'call ct_tramp', 'leaq 128(%rsp), %rsp'))
def reg(r):
    size = REG[r][1]
    return {8: f'movq %{r}, %rax', 4: f'movl %{r}, %eax', 2: f'movzwl %{r}, %eax', 1: f'movzbl %{r}, %eax', 9: f'movzbl %{r}, %eax'}[size]
LOAD = {8: 'movq %s, %%rax', 4: 'movl %s, %%eax', 2: 'movzwl %s, %%eax', 1: 'movzbl %s, %%eax'}
def event(e, text):
    if e[0] == 'mask':                         # before test $m, x: the flags are dead
        x = e[1]; big = (x[2] if x[0] == 'load' else REG[x[1]][1]) == 8; m = e[2] if big else e[2] & 0xffffffff
        return emit([reg(x[1]) if x[0] == 'reg' else LOAD[x[2]] % x[1], f'and{"q" if big else "l"} ${m}, %{"r" if big else "e"}ax'], text)
    if e[0] == 'addr': emit([f'leaq {e[1]}, %rax'], 'address: ' + text)
    elif e[0] == 'reg': emit([reg(e[1])], f'value of {e[1]}: ' + text)
    elif e[0] == 'load': emit([LOAD[e[2]] % e[1]], 'operand: ' + text)
    elif e[0] == 'sign': emit([f'vmovmskps %{e[1]}, %eax'], 'mask: ' + text)
    elif e[0] == 'k': emit([f'kmovq %{e[1]}, %rax'], 'mask: ' + text)
    elif e[0] == 'vec':
        n = {'x': 2, 'y': 4, 'z': 8}[e[1][0]]; big = n == 8 or int(e[1][3:]) > 15
        out.append(f'\t{"vmovdqu64" if big else "vmovdqu" if n == 4 or text[0] == "v" else "movdqu"} %{e[1]}, ct_vec(%rip)')
        for i in range(n): emit([f'movq ct_vec+{8*i}(%rip), %rax'], f'lane {i}: ' + text)
def on_data(ins):
    """The flags at the end of the block depend, within the block, on a load from outside the frame or on a vector register."""
    regs = None; data = lambda m, o: 'mm' in o or (not m.startswith('lea') and mem(o) and mem(o)[2] not in ('rip', None) and (mem(o)[3] or not (mem(o)[2] == 'rsp' or (mem(o)[2] == 'rbp' and o[0] == '-'))))
    for m, ops in reversed(ins):
        used = {REG[r][0] for o in ops for r in re.findall(r'%(\w+)', o) if r in REG}
        if regs is None:
            if not (SETS.match(m) or VSETS.match(m)): continue
            regs = set()
        elif not ops or ops[-1][1:] not in REG or REG[ops[-1][1:]][0] not in regs or is_jump(m) or m.startswith(('cmp', 'test', 'push', 'call')): continue
        if any(data(m, o) for o in ops): return True
        if m.startswith(('mov', 'lea')) and ops[-1][1:] in REG and REG[ops[-1][1:]][1] in (4, 8):
            regs.discard(REG[ops[-1][1:]][0]); used = {REG[r][0] for r in re.findall(r'%(\w+)', ops[0]) if r in REG}
        regs |= used
    return False
decide, at, block = deciding(code), -1, [0]
for l, s, sec in walk():
    if not sec.startswith('.text'): out.append(l); continue
    if l.strip() in ('#APP', '#NO_APP'): out.append(l); continue
    m = LABEL.match(s)
    if m:
        out.append(m.group(1) + ':'); s = m.group(2); l = '\t' + s
        if m.group(1) in funcs: fn = m.group(1); pending = ['entry', 'rsp']
        elif m.group(1) in heads and 'block' not in pending: pending.append('block')
        if not s: continue
    if not s or s[0] == '.':
        f = re.match(r'\.file\s+(\d+)\s+(?:"[^"]*"\s+)?"([^"]*)"', s)
        if f: files[f.group(1)] = f.group(2).split('/')[-1]
        f = re.match(r'\.loc\s+(\d+)\s+(\d+)', s)
        if f: loc = files.get(f.group(1), '?') + ':' + f.group(2)
        out.append(l); continue
    if s in PREFIX: sys.exit('prefix on a line of its own: ' + s)
    pre, mn, ops = parse(s); text = ' '.join(s.split())
    at += 1; before, later = decide.get(at, ([], []))
    if mn == 'endbr64': out.append(l); continue
    if mode == 'taint':
        if pending: block = [site('block')]; out.append(f'\tmovb $1, ct_cover+{block[0]}(%rip)'); pending = []
        if is_cond(mn) and on_data(block[1:]): site(f'branch on loaded data in block {block[0]}: {text}')
        block.append((mn, ops))
        try: out.extend('\t' + x for x in shadow.lines(pre, mn, ops, lambda what: site(what + ': ' + text)))
        except (ValueError, KeyError, TypeError, IndexError) as e: sys.exit(f'taint: {text}: {e!r}')
        out.append(l)
        if is_cond(mn): pending = ['block']
        continue
    for p in pending:
        if p == 'rsp': emit(['movq %rsp, %rax'], 'stack pointer')
        else: emit(['movl $0, %eax'], p)
    pending = []
    if mn in ('jrcxz', 'jecxz') or mn.startswith('loop'): sys.exit('short jump: ' + s)
    for e in events(pre, mn, ops): event(e, text)
    if os.environ.get('CT_HALVES') and re.fullmatch(r'(i?mul|mulx)q?', mn):      # the upper halves of the factors of a 64-bit product
        fs = [ops[0], '%rdx'] if mn[:4] == 'mulx' else [ops[0], '%rax'] if len(ops) == 1 else ops[:2]
        if mn[-1] == 'q' or REG.get(ops[-1][1:], (0, 0))[1] == 8:
            for o in fs:
                if not o.startswith('$'): emit([f'movq {o}, %rax', 'rorx $32, %rax, %rax', 'movl %eax, %eax'], 'upper half: ' + text)
    if os.environ.get('CT_HALVES'):                          # the amounts of shifts by a register
        if ops[:1] == ['%cl'] and re.match(r'(sh|sa|ro|rc)[lr]', mn): emit(['movzbl %cl, %eax'], 'shift amount: ' + text)
        if re.fullmatch(r's(hl|hr|ar)x[lq]?', mn): emit([reg(ops[0][1:]), 'movzbl %al, %eax'], 'shift amount: ' + text)
    for e in before: event(e, 'decides a branch: ' + text)
    t = target(mn, ops) or ''.join(re.findall(r'([\w.$]+)@GOTPCREL', s))
    if t and t not in defined:
        notes.setdefault('outside call ' + t, set()).add(fn)
        for r in CALLS.get(t, '').split(): event(('reg', r), text)
    if variable(mn): notes.setdefault('variable time ' + mn, set()).add(f'{fn} {loc}')
    if any(p.startswith('rep') for p in pre) and mn[:4] in ('cmps', 'scas'): notes.setdefault('compare string ' + mn, set()).add(f'{fn} {loc}')
    out.append(l)
    for e in later: event(e, 'decides a branch: ' + text)
    if is_cond(mn): emit(['movl $0, %eax'], 'not taken: ' + text)
    elif moves_stack(mn, ops): emit(['movq %rsp, %rax'], 'stack pointer')
open(dst, 'w').write('\n'.join(out) + '\n'); open(sites_file, 'w').write('\n'.join(sites) + '\n')
for k in sorted(notes): print(k + ': ' + ', '.join(sorted(notes[k])))
