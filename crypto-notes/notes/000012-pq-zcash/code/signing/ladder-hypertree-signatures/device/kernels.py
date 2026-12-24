"""Writes kernels.s and kernels.h: compressions of one keyed block, for labels, for digests and for the stream of
secrets.

Run as `python3 kernels.py`. It reuses the Kernel class and the assembly preamble HEAD from blake3_fpu in
shared/device-kit and writes both files beside this script.

Each kernel is one BLAKE3 compression of a 64-byte block under a key.
- b3_label and b3_digest load the key as the chaining value (state words 0-7). They load the two tweak words
  as state words 12-13, the block length 64 as word 14 and the flags 27 as word 15. They return the first
  4 or 8 output words.
- b3_stream starts from a state precomputed in C by stream_pre, which kernels.h defines. Only word 8 of the
  block, the argument n, varies between calls. It returns all 16 output words. The words 8-15 are the
  chaining value stored after the precomputed state, XORed with state words 8-15.
"""

import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/../../../shared/device-kit')
from blake3_fpu import Kernel, HEAD

# r0 (the out pointer) is the lowest register in the list, so after PUSH it sits at [sp]. POP returns through the saved
# lr.
PUSH, POP = 'push {r0,r4-r11,lr}', 'pop {r0,r4-r11,pc}'


def row(name, n):
    """Emit b3_<name>(out=r0, key=r1, block=r2, tweak=r3), which writes n output words to out.

    The 16 block words from r2 go to the kernel's message slots, which begin at k.s['m', 0]. The state
    words go in registers: r0-r7 hold the key (words 0-7), r8-r9 the two tweak words (words 12-13),
    r10 the block length 64 (word 14) and r11 the flags 27 (word 15). After the rounds, kernel.low(n)
    leaves the n output words in r0 to r(n-1), and the out pointer is reloaded from [sp].
    Returns the kernel and its C prototype for kernels.h.
    """
    kernel = Kernel(name, fpu=False, pre=False, outs=range(n))
    kernel.e(PUSH)
    kernel.bulk('r2', kernel.s['m', 0], 16)
    kernel.e(
        'ldm r3,{r8,r9};'  # tweak: state words 12, 13
        'mov r10,#64;'  # block length: state word 14
        'mov r11,#27;'  # flags: state word 15
        'ldm r1,{r0-r7}'  # key as chaining value: state words 0-7
    )
    kernel.out += kernel.body
    kernel.low(n)
    kernel.e('ldr r12,[sp];stm r12,{r0-r%d};' % (n - 1) + POP)
    return kernel, (
        'void b3_%s(u32 *out, const u32 *key, const u32 *block, const u32 *tweak);' '   // %d words out\n'
    ) % (name, n)


def stream():
    """Emit b3_stream(out=r0, pre=r1, n=r2), which writes 16 output words to out.

    The kernel varies message word 8 only: n is moved into its place, kernel.m(8). The pre pointer is kept
    in the free FPU register s<pre_slot>, and kernel.start('r1') loads the precomputed state from it.
    After the rounds, kernel.low(8, keep=True) leaves output words 0-7 in r0-r7, which are stored.
    The chaining value, stored 4*kernel.words bytes after pre, is then loaded into r0-r7. r0-r3 are
    XORed with state words 8-11, fetched from their FPU slots into r8-r11, and r4-r7 with state words
    12-15, as kernel.sh gives them. This gives output words 8-15.
    Returns the kernel and, for kernels.h, its C prototype and the C function stream_pre, which also
    stores the chaining value after the precomputed words.
    """
    kernel = Kernel('stream', fpu=False, vary=[8], outs=range(16))
    pre_slot = kernel.free
    kernel.e(PUSH + ';vmov %s,r2;vmov s%d,r1' % (kernel.m(8), pre_slot))
    kernel.e(kernel.start('r1'))
    kernel.out += kernel.body
    kernel.low(8, keep=True)
    kernel.e(
        (
            'ldr r12,[sp];'  # out pointer
            'vmov lr,s%d;'  # pre pointer
            'stm r12!,{r0-r7};'  # output words 0-7
            'add lr,#%d;'  # skip the precomputed state
            'ldm lr,{r0-r7}'  # chaining value
        )
        % (pre_slot, 4 * kernel.words)
    )
    for i in range(4):
        kernel.e(
            (
                'eor r%d,r%d,%s;'  # cv[4+i] ^= state word 12+i
                'vmov r%d,s%d;'  # state word 8+i from its FPU slot
                'eor r%d,r%d'  # cv[i] ^= state word 8+i
            )
            % (4 + i, 4 + i, kernel.sh(12 + i), 8 + i, kernel.s[8 + i], i, 8 + i)
        )
    kernel.e('stm r12,{r0-r7};' + POP)
    return kernel, (
        'void b3_stream(u32 *out, const u32 *pre, u32 n);' '   // 16 words out; n is word 8 of the block\n'
    ) + kernel.header(''.join(' o[%d] = cv[%d];' % (kernel.words + i, i) for i in range(8)), ('0', '10u << 22'))


# Each entry is (kernel, text for kernels.h).
K = [row('label', 4), row('digest', 8), stream()]
open(HERE + '/kernels.s', 'w').write(
    '@ Written by kernels.py.\n' + HEAD + ''.join(kernel.text() for kernel, header in K)
)
open(HERE + '/kernels.h', 'w').write('// Written by kernels.py.\n' + ''.join(header for kernel, header in K))
