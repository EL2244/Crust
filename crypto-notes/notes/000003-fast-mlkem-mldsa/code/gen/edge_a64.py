"""Entry and exit code for calls on secrets, and clearing and copying of memory (c/edge.h; README, Processor
modes). The entry, exit and copy code is emitted in the order written (reach 0)."""
from core import File, Mem, new, newg
from a64 import A64

# PSTATE.DIT by its number, and two instructions by their encodings, so that assemblers for Armv8.0 accept the
# file.
DIT = 's3_3_c4_c2_5'
SET_DIT, SB = '0xd503415f // msr dit, #1', '0xd50330ff // sb'


def enter(file, name, sb):
    """A barrier follows the write of DIT: sb where the core has it, else dsb and isb."""
    f = file.function(f'fastpq_edge_enter_{name}',
                      'uint64_t enter(void): sets PSTATE.DIT and returns the value that it had.')
    f.reach = 0
    f.mrs(f.returns(), DIT)
    f.emit('.inst', SET_DIT)
    if sb:
        f.emit('.inst', SB)
    else:
        f.dsb('nsh')
        f.isb()


def leave(file, name, dit):
    restores = 'restores PSTATE.DIT, ' if dit else ''
    f = file.function(f'fastpq_edge_leave_{name}', f'int leave(uint64_t saved, int result): {restores}'
                      'clears the caller-saved registers,\nand returns result.')
    f.reach = 0
    saved, result = f.args(2)
    if dit:
        f.msr(DIT, saved)
    f.msr('fpsr', 'xzr')  # saturating instructions set its QC (cumulative saturation) bit
    f.mov(f.returns().w, result.w)
    # Code that wrote v8 to v15 cleared their upper 64 bits when it restored d8 to d15.
    for n in [*range(8), *range(16, 32)]:
        f.movi(f.named('v', n).d2, 0)
    for n in range(1, 18):
        f.movz(f.named('g', n), 0)
    f.cmp(f.named('g', 1), 0)  # sets the flags to a fixed state


def wipe(file):
    f = file.function('fastpq_edge_wipe_neon',
                      'void wipe(void *p, size_t bytes): p and bytes are multiples of 64, bytes > 0.')
    p, n = f.args(2)
    zero = f.movi(new.d2, 0)
    f.label('more', 4)
    f.stp(zero.q, zero.q, Mem(p, 32))
    f.stp(zero.q, zero.q, Mem(p, step=64))
    f.subs(n, n, 64)
    f.branch('b.ne', 'more')


def copy(file):
    """The last 32 bytes are read first and written last. The buffers may overlap, which core.py does not
    assume."""
    f = file.function('fastpq_edge_copy_neon', 'void copy(void *to, const void *from, size_t bytes): '
                      'bytes >= 32; to may lie 32 or more below from.')
    f.reach = 0
    to, source, n = f.args(3)
    piece, last = f.v(2), f.v(2)
    end = f.add(newg, source, n)
    f.ldp(last[0].q, last[1].q, Mem(end, -32))
    f.add(end, to, n)
    f.label('more')
    f.ldp(piece[0].q, piece[1].q, Mem(source, step=32))
    f.sub(n, n, 32)
    f.stp(piece[0].q, piece[1].q, Mem(to, step=32))
    f.cmp(n, 32)
    f.branch('b.hi', 'more')
    f.stp(last[0].q, last[1].q, Mem(end, -32))


def files():
    file = File(A64(), 'edge_a64', 'Entry and exit code for calls on secret data.')
    enter(file, 'dit', sb=False)
    enter(file, 'dit_sb', sb=True)
    leave(file, 'dit', True)
    leave(file, 'neon', False)
    wipe(file)
    copy(file)
    return [file]
