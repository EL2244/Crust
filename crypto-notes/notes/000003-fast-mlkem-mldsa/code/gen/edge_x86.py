"""Entry and exit code for calls on secrets, plus memory clearing and copying (c/edge.h; README, Processor
modes). The entry, exit and copy code is emitted in the order written (reach 0)."""
from core import File, Mem
from x86 import X86

# Rounding to nearest, exceptions masked and all their flags set. This value, between fences, is Intel's
# remedy for "MXCSR Configuration Dependent Timing": otherwise some operands delay the retirement of a vector
# product by a cycle.
STEADY = 0x1fbf
# The flags stay set at the return, as the calling convention allows: a change of MXCSR costs Intel's cores
# about 100 cycles, a write of the same value next to nothing. So only the first call of a thread pays.
FLAGS = 0x3f


def red_zone(f):
    """Four bytes at rsp - 8, below the stack pointer, where a function that calls no other may write."""
    return Mem(f.named('g', 4), -8, 4)


def enter(file):
    f = file.function('fastpq_edge_enter_x86',
                      'uint64_t enter(void): sets MXCSR and returns the value that it had.')
    f.reach = 0
    old = red_zone(f)
    f.stmxcsr(old)
    f.movl(old + 4, STEADY)
    f.ldmxcsr(old + 4)
    f.movl(f.returns().l, old)
    f.lfence()


def clear(f, registers):
    """Clears the caller-saved registers but rax. registers is 16 or 32, or 0 on a core without AVX."""
    for n in range(16):
        r = f.named('v', n).x
        if registers:
            f.vpxor(r, r, r)
        else:
            f.pxor(r, r)
    if registers == 32:
        for n in range(16, 32):
            r = f.named('v', n).x
            f.vpxord(r, r, r)
        for n in range(8):
            k = f.named('k', n)
            f.kxorq(k, k, k)
    if registers:
        f.vzeroupper()
    for n in (1, 2, 6, 7, 8, 9, 10, 11):  # the last xor also sets the flags to a fixed state
        r = f.named('g', n).l
        f.xorl(r, r)


def leave(file, name, registers):
    f = file.function(f'fastpq_edge_leave_{name}',
                      'int leave(uint64_t saved, int result): restores MXCSR except for its flags, clears the'
                      '\ncaller-saved registers, and returns result.')
    f.reach = 0
    saved, result = f.args(2)
    below = red_zone(f)
    f.orl(saved.l, FLAGS)
    f.movl(below, saved.l)
    f.lfence()
    f.ldmxcsr(below)
    f.movl(f.returns().l, result.l)
    clear(f, registers)


def wipe(file, name, move):
    f = file.function(f'fastpq_edge_wipe_{name}',
                      'void wipe(void *p, size_t bytes): p and bytes are multiples of 64, bytes > 0.')
    p, n = f.args(2)
    zero = f.named('v', 0)
    f.vpxor(zero.x, zero.x, zero.x)
    f.label('more', 4)
    for at in range(0, 64, file.machine.bytes):
        f.emit(move, Mem(p, at), zero)
    f.addq(p, 64)
    f.subq(n, 64)
    f.branch('jne', 'more')


def copy(file):
    """The last 32 bytes are read first and written last. The buffers may overlap, which core.py does not
    assume."""
    f = file.function('fastpq_edge_copy_avx2', 'void copy(void *to, const void *from, size_t bytes): '
                      'bytes >= 32; to may lie 32 or more below from.')
    f.reach = 0
    to, source, n = f.args(3)
    piece, last, at = f.named('v', 0), f.named('v', 1), f.named('g', 0)
    f.vmovdqu(last, Mem(source, -32, index=n))
    f.subq(n, 32)
    f.xorl(at.l, at.l)
    f.label('more')
    f.vmovdqu(piece, Mem(source, index=at))
    f.vmovdqu(Mem(to, index=at), piece)
    f.addq(at, 32)
    f.cmpq(at, n)
    f.branch('jb', 'more')
    f.vmovdqu(Mem(to, index=n), last)


def files():
    narrow = File(X86('y', 16), 'edge_x86', 'Entering and leaving calls on secrets.')
    enter(narrow)
    leave(narrow, 'sse2', 0)
    leave(narrow, 'avx2', 16)
    wipe(narrow, 'avx2', 'vmovdqa')
    leave(narrow, 'avx512', 32)
    copy(narrow)
    wide = File(X86('z', 32), 'edge_avx512', 'Clearing memory in full 64-byte cache lines.')
    wipe(wide, 'avx512', 'vmovdqa64')
    return [narrow, wide]
