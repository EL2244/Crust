"""Builds in which the test can answer each call of SHAKE: the generated C, and the binary as listing.s, with a call of oracle.c at the start of each
hash function. In the binary the frame (r15, x28) holds a word, pointer and length of each part, and those of the output."""
import os, platform, re, subprocess as sp, sys
def each_set():      # without SET in the environment: runs the script once for each set, side by side
    if 'SET' not in os.environ:
        ps = [sp.Popen([sys.executable, *sys.argv], env=dict(os.environ, SET=s), stdout=sp.PIPE, text=True) for s in ('44', '65', '87')]
        print(*[p.communicate()[0] for p in ps], sep='', end=''); sys.exit(max(p.returncode != 0 for p in ps))
each_set()
from impl import *
ARM = platform.machine() == 'aarch64'; CODE = f'{HERE}/../{SET}'; BIN = CODE + ('/a64' if ARM else '/x64')
run = lambda *a: sp.run(a, check=True)
def rig(out, source, head, ask):
    """writes the source with ask(shake128, parts) after each head"""
    text, n = re.subn(head, lambda m: m[0] + ask(int(m[1] == '128'), int(m[2])), open(source).read()); assert n == 4
    os.makedirs(out, exist_ok=True); out += '/' + os.path.basename(source); open(out, 'w').write(text); return out
def link(out, code, inc, *flags):
    run('gcc', '-w', '-fPIC', '-shared', '-Wl,-Bsymbolic,-z,noexecstack', *flags, '-I' + inc, HERE + '/lib.c', HERE + '/oracle.c', code, '-o', out + '/lib.so')
    return out + '/lib.so'
def rigged_c(out, *flags):
    ask = lambda d, k: f' int oracle(int, int, const uint64_t *); const uint64_t f[] = {{0, {"".join(f"(uint64_t)m{i}, m{i}_len, " for i in range(k))}(uint64_t)out, out_len}}; if (oracle({d}, {k}, f)) return;'
    source = rig(out, CODE + '/c/mldsa.c', r'(?m)^static void p_shake(\d+)_(\d)\(.*\{$', ask)
    if flags:      # the arrays of the workspace lie apart, so that a sanitizer sees their ends
        text = re.sub(r'(\w+) \*const (\w+) = (work->.*);', r'__typeof__(\3) \2_; __builtin_memcpy(\2_, \3, sizeof \2_); \1 *const \2 = \2_;', open(source).read()); open(source, 'w').write(text)
    return link(out, source, CODE + '/c', '-O2', *flags)
def rigged_binary(out):
    ask = lambda d, k: (f' stp x29, x30, [sp, #-16]!; mov w0, #{d}; mov w1, #{k}; mov x2, x28; bl oracle; ldp x29, x30, [sp], #16; cbz w0, 1f; ret; 1:' if ARM else
        f' push rbp; mov rbp, rsp; and rsp, -16; mov edi, {d}; mov esi, {k}; mov rdx, r15; call oracle@PLT; leave; test eax, eax; jz 1f; ret; 1:')
    return link(out, rig(out, BIN + '/listing.s', r'(?m)^m_shake(\d+)_(\d):$', ask), BIN, '-O2')
