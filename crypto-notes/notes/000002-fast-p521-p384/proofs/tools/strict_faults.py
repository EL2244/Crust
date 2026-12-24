"""strict_faults.py: seeded faults for the rules of Strict.  Changes one instruction of the function in add.S at a time and runs
strictx (tools/Strictx.lean) on it; prints what was changed and whether the check refused it; fails unless it accepts just the cases so marked.  Needs lake build strictx.  STRICTX: the tool."""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../tools-machine')
from exe import exe
X = exe('strictx')
src = open(os.path.dirname(os.path.abspath(__file__)) + '/add.S').read()
a = src.index('FASTP_FUNC fastp384_scalar_add_x86\n'); b = src.index('FASTP_END fastp384_scalar_add_x86\n', a)
body = src[a:b]
JOB = 'fastp384_scalar_add_x86 %d 1 1 - 64 out:48 in:48 in:48\n'
STACK = int(re.search(r'#@ stack (\d+)', body)[1]) + 8      # with the return address
cases = [
 ('nothing is changed (right to accept)', 'retq\n', 'retq\n', STACK),
 ('a register passes below the red zone', 'retq\n', 'movq %rbx, -136(%rsp)\n  movq -136(%rsp), %rbx\n  retq\n', STACK),
 ('a return by an indirect jump', 'retq\n', 'popq %rcx\n  jmpq *%rcx\n', STACK),
 ('a call made by a push and a jump', 'callq fastp384_scalar_add_x86_body\n', 'leaq Lstrict_back(%rip), %rax\n  pushq %rax\n  jmp fastp384_scalar_add_x86_body\nLstrict_back:\n', STACK),
 ('the return address is overwritten', 'retq\n', 'movq %rax, (%rsp)\n  retq\n', STACK),
 ('a page of the stack is skipped', 'movq %rbp, (%rsp)\n', 'movq %rax, -4200(%rsp)\n  movq %rbp, (%rsp)\n', STACK + 8192),
 ('the stack pointer leaves the frame', 'leaq -16(%rsp), %rsp\n', 'leaq -20016(%rsp), %rsp\n', STACK),
 ('an upper half is left dirty', 'retq\n', 'vmovdqu %ymm0, %ymm3\n  retq\n', STACK),
 ('vzeroupper is undone', 'vpxor %xmm15, %xmm15, %xmm15\n', 'vpxor %xmm15, %xmm15, %xmm15\n  vzeroupper\n  vinserti128 $1, %xmm0, %ymm2, %ymm2\n', STACK),
 ('PF and AF are left to data', 'retq\n', 'testq %rbx, %rbx\n  retq\n', STACK),
 ('flags from an addition of data, then cleared by a zeroing xor (right to accept)', 'xorl %r9d, %r9d\n', 'addq %r9, %r9\n  xorl %r9d, %r9d\n', STACK),
 ('flags from an addition of data at the end', 'retq\n', 'addq %rbx, %rcx\n  retq\n', STACK),
 ('an input is read twice', 'callq fastp384_scalar_add_x86_body\n', 'movq (%rsi), %r8\n  callq fastp384_scalar_add_x86_body\n', STACK),
 ('an output is read before it is written', 'callq fastp384_scalar_add_x86_body\n', 'movq (%rdi), %r8\n  callq fastp384_scalar_add_x86_body\n', STACK),
 ('free stack below the red zone is read', 'callq fastp384_scalar_add_x86_body\n', 'movq -200(%rsp), %r8\n  callq fastp384_scalar_add_x86_body\n', STACK),
 ('a saved register keeps a pointer to the stack (a matter for SysV; right to accept)', 'xorl %r8d, %r8d\n', 'xorl %r8d, %r8d\n  leaq 64(%rsp), %rbx\n', STACK),
]
os.makedirs(os.environ.get('TMPDIR', '/tmp') + '/strict_faults', exist_ok=True)
rows = []
for i, (what, old, new, stack) in enumerate(cases):
    if old not in body: rows.append((what, 'not applied')); continue
    mb = body.replace(old, new, 1) if what != 'a register passes below the red zone' else body[::-1].replace(old[::-1], new[::-1], 1)[::-1]
    if what in ('flags from an addition of data at the end', 'a return by an indirect jump', 'the return address is overwritten', 'an upper half is left dirty', 'PF and AF are left to data'):
        k = body.rindex(old); mb = body[:k] + new + body[k + len(old):]
    d = os.environ.get('TMPDIR', '/tmp') + '/strict_faults/%d' % i; os.makedirs(d, exist_ok=True)
    open(d + '/add.S', 'w').write(src[:a] + mb + src[b:])
    open(d + '/job', 'w').write(JOB % stack)
    r = subprocess.run([X, d + '/job', d + '/add.S'], capture_output=True, text=True, timeout=600)
    out = r.stdout + r.stderr
    oks = len(re.findall(r': ok', out)); refs = re.findall(r'r\d+: (?!ok)(.{0,150})', out)
    rows.append((what, 'accepted' if oks == 4 else 'refused' if oks == 0 else 'mixed %d' % oks, refs[0] if refs else ''))
for r in rows: print(' | '.join(map(str, r)))
sys.exit(any(r[1] != ('accepted' if 'right to accept' in r[0] else 'refused') for r in rows))
