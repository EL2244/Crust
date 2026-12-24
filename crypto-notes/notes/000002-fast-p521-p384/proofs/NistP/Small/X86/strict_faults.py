#!/usr/bin/env python3
"""strict_faults.py [FIELD]: changes the machine, one fault at a time; strictx or stubx has to refuse ECDH (in the Lake directory, after lake build strictx stubx)."""
import os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); src = open(here + '/machine.S').read(); os.environ['PATH'] = os.getcwd() + '/.lake/build/bin:' + os.environ['PATH']
if not sys.argv[1:]: sys.exit(any([p.wait() for p in [subprocess.Popen([sys.executable, __file__, f]) for f in re.findall(r'fastprun_(\w+)\n  sub', src) if os.path.exists(here + f'/../Dump/{f}.txt')]]))
f = sys.argv[1]; dump = here + f'/../Dump/{f}.txt'; bad = False
a = src.index('FASTP_LOCAL fastprun_' + f); b = src.index('FASTP_END fastprun_' + f)
leave = re.search(r'je (Lu_leave\w*)', src[a:b])[1]      # where END clears
t = tempfile.mkdtemp() + '/'
subprocess.run(['stubx', 'write', f, dump, t + 's.S'], check=True)
open(t + 'job', 'w').write(open(t + 's.S.jobs').read().splitlines()[1] + '\n')
own = [('none (accepted)', r'^', ''),
  ('no fence after the write of MXCSR', r'(ldmxcsr 68\(%rsp\)\n)  lfence\n', r'\1'),
  ('no fence before the restoring of MXCSR', r'  lfence\n(  v?ldmxcsr 56)', r'\1'),
  ('the instruction by an indexed load', r'  vmovq \(%r15\), %xmm0\n  vmovq %xmm0, %r11\n', '  movq 0(,%r15,1), %r11\n'),
  ('pages of the stack skipped', r'(  movq %rsp, %r14\n)', r'  subq $8192, %rsp\n  addq $8192, %rsp\n\1'),
  ('general registers not cleared', r'(  xorl %ebx, %ebx\n)(  xorl [^\n]*\n)+', r'\1'),
  ('vector registers not cleared', r'(  vpxor %xmm0, %xmm0, %xmm0\n)(  vpxor [^\n]*\n)+', r'\1'),
  ('ok left on the stack', r'  movq %rbx, 32\(%rsp\)\n', ''),
  ('slots cleared in part', r'(_slots:\n)  vmovdqu [^\n]*\n', r'\1')]
out = [('upper halves left dirty', r'  vzeroupper\n', ''),
  ('flags from the status', r'  ret\n', '  testq %rax, %rax\n  ret\n'),
  ('a word kept below the red zone', r'  ret\n', '  movq %rbx, -136(%rsp)\n  movq -136(%rsp), %rbx\n  ret\n'),
  ('a saved register restored after the last fence', r'(  movq 112\(,%rcx,1\), %rbx\n)((?:  movq [^\n]*\n)+  lfence\n  vldmxcsr [^\n]*\n)', r'\2\1')]
rest = [('a mask loaded from memory', r'(Lu_%smul4?_block:\n(?:  [^k][^\n]*\n)*)  kmovw %%eax, %%k7\n' % f, r'\1  kmovw Lu_constants+0(%rip), %k7\n'),
  ('input bytes read twice', r'(_sixteen:\n)(  vmovdqu [^\n]*\n)', r'\1\2\2'),
  ('a branch on a check', r'(  cmove %rbx, %rax\n)', r'\1  je Lu_check_x\n  nop\nLu_check_x:\n'),
  ('a plain load of a secret', r'(Lu_check:\n[^\n]*\n)  vmovq 0\(,%rsi,1\), %xmm15\n  vmovq %xmm15, %rax\n', r'\1  movq 0(%rsi), %rax\n')]
for cases, lo, hi in ((own[3:4], a, b), (own[:3], 0, len(src)), (own[4:], src.index(leave + ':'), len(src)), (out, src.index('Lu_leave512_out:'), len(src)), (rest, a, len(src))):
    for what, old, new in cases:
        text, n = re.subn(old, new, src[lo:hi], count=1)
        open(t + 'm.S', 'w').write(src[:lo] + text + src[hi:])
        run = lambda *c, **e: subprocess.run(c, capture_output=True, text=True, env=dict(os.environ, **e)).stdout
        s = run('strictx', t + 'job', t + 'm.S', t + 's.S', STRICT_ONE='1', STRICT_LOADS='1', STRICT_FENCE='1')
        bad |= 'no such file' not in subprocess.run(['inv52x', t + 'm.S', t + 'none'], capture_output=True, text=True).stderr      # the text is read
        ok = ': ok' in s and 'loads 0 sites 0' in s and re.search(r'FENCE \S+ sites 0', s)
        x = run('stubx', 'check', f, dump, t + 'm.S', t + 's.S', '1', ORDERS='1') if ok else ''
        ok = ok and 'orders true' in x
        ok2 = ok and '1: true,' in x
        bad |= bool(ok2) != what.startswith('none') if n else 'ifma' in f or 'mask' not in what      # masks are of IFMA
        print(f, what, '|', 'not applied' if not n else 'accepted' if ok2 else 'refused by ' + ('SysV' if ok else 'Strict or Ordered'), flush=True)
sys.exit(bad)
