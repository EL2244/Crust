# python3 kernels.py writes kernels128.s, kernels192.s and their headers: one BLAKE3 compression for each shape of
# input that the signers hash.
# write(folder, True) makes the forms that use FPU registers.
#
# Each kernel is a Kernel from blake3_fpu in ../device-kit, which emits the compression itself (start, body, low).
# The functions here wrap it in code that loads the message words, runs any loop over blocks, and stores the
# output. Message words that never change between calls are folded into a precomputed block "pre". For most
# kernels, kernel.header() writes a C function *_pre that fills that block from cv and the fixed message words.
# Chain values have n = 4 words in the 128-bit set and n = 6 in the 192-bit set. Each header also defines TEST_ID,
# the identifier of a test ledger.
import os, sys, struct

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../device-kit')
from blake3_fpu import Kernel, IV, HEAD
from blake3 import blake3

# r0, the output pointer, is the lowest register pushed and so sits at [sp], so 'ldr r12,[sp]' gets it back after the
# compression has used r0.
PUSH, POP = 'push {r0,r4-r11,lr}', 'pop {r0,r4-r11,pc}'


def chain(n, j, like=None):
    """Chains 32j to 32j+31, whose tag has its bit in word j.

    Emits b3_chain<j>(x, pre, steps, tag) for chain values of n words. It runs steps compressions, each with the
    next block of pre. Message words 4 to 4+n-1 hold the chain value x, word 4+n+j holds tag, and word 3 and the
    other words from 4+n are zero. The first n output words become the next chain value and, after the last
    step, are stored back to x. With like, an earlier chain kernel, the kernel is built like it and the header
    gets only the prototype, no *_pre function of its own. Returns the kernel and its header text.

    Registers: r1 points to the current block of pre and r4 holds the bytes in one block. S register spare holds
    the address of the next block and spare+1 the end of pre. x_reg is the S register of message word 4.
    """
    kern = Kernel(
        'chain%d' % j,
        fpu=FPU,
        zero=[3] + [word for word in range(4 + n, 16) if word != 4 + n + j],
        vary=range(4, 16),
        outs=range(n),
        like=like,
    )
    spare, x_reg = kern.free, kern.s['m', 4]
    kern.e(PUSH + ';vmov %s,r3' % kern.m(4 + n + j))  # tag into message word 4+n+j
    kern.bulk('r0', x_reg, n)  # x into message words 4 on
    kern.e(
        'movs r4,#%d;mla r2,r2,r4,r1;vmov s%d,r2;'  # end of pre = pre + steps * block bytes
        '1:add r2,r1,r4;vmov s%d,r2' % (4 * kern.words, spare + 1, spare)  # loop: address of the next block
    )
    kern.e(kern.start('r1'))
    kern.out += kern.body
    kern.low(n)
    # Leave the loop at the end of pre; otherwise output words 0 to n-1 become message words 4 on.
    kern.e('vmov r12,lr,s%d,s%d;cmp r12,lr;beq 2f' % (spare, spare + 1))
    for i in range(0, n, 2):
        kern.e('vmov s%d,s%d,r%d,r%d' % (x_reg + i, x_reg + i + 1, i, i + 1))
    kern.e(
        'mov r1,r12;movs r4,#%d;b 1b;'  # on to the next block
        '2:ldr r12,[sp];stm r12,{r0-r%d};' % (4 * kern.words, n - 1) + POP  # store the chain value to x
    )
    return kern, (
        'void b3_chain%d(u32 *x, const u32 *pre, u32 steps, u32 tag);'
        '   // steps >= 1 chain steps on x, one block of pre each\n' % j
    ) + ('' if like else kern.header())


def single(name, n, words, doc):
    """Emits b3_<name>(out, pre, ad, in): one compression, which writes output words 0 to n-1 to out.

    Message words 0 and 1 are fixed and folded into pre, word 2 is ad, words 4 to 4+words-1 are read from in,
    and word 3 and the rest are zero. doc is the comment on the prototype. Returns the kernel and its header text.
    """
    kern = Kernel(name, fpu=FPU, zero=[3] + list(range(4 + words, 16)), vary=range(2, 16), outs=range(n))
    kern.e(PUSH + ';vmov %s,r2' % kern.m(2))  # ad into message word 2
    kern.bulk('r3', kern.s['m', 4], words)  # in into message words 4 on
    kern.e(kern.start('r1'))
    kern.out += kern.body
    kern.low(n)
    kern.e('ldr r12,[sp];stm r12,{r0-r%d};' % (n - 1) + POP)
    return kern, 'void b3_%s(u32 *out, const u32 *pre, u32 ad, const u32 *in);   // %s\n' % (name, doc) + kern.header()


def search(n):
    """Emits b3_search(out, pre, counter): one try of a search, a compression with counter as one message word.

    For n == 4 the counter is message word 8, word 3 and words 9 to 15 are zero, and out gets output words 0 to 3.
    For n == 6 the counter is message word 3 and out gets output words 0 to 4 and then word 8 before its XOR with
    cv[0]. The other message words are folded into pre. Returns the kernel and its header text.
    """
    kern = (
        Kernel('search', fpu=FPU, zero=[3] + list(range(9, 16)), vary=[8], outs=range(4))
        if n == 4
        else Kernel('search', fpu=FPU, vary=[3], outs=[0, 1, 2, 3, 4, 8])
    )
    kern.e(PUSH + ';vmov %s,r2' % kern.m(8 if n == 4 else 3))  # counter into its message word
    kern.e(kern.start('r1'))
    kern.out += kern.body
    if n == 4:
        kern.low(4)
        kern.e('ldr r12,[sp];stm r12,{r0-r3};' + POP)
    else:
        kern.low(5, keep=True)
        # r5 takes state word 8 from its S register, without the XOR with cv[0].
        kern.e('vmov r5,s%d;ldr r12,[sp];stm r12,{r0-r5};' % kern.s[8] + POP)
    return (
        kern,
        (
            'void b3_search(u32 *out, const u32 *pre, u32 counter);   // output words 0 to 3%s\n'
            % ('' if n == 4 else ', 4, and 8 before its XOR with cv[0]')
        )
        + kern.header(),
    )


def stream():
    """Emits b3_stream(out, pre, first, blocks): blocks output blocks of a hash whose last block is the word 1.

    Message word 0 is 1 and the rest are zero; the block counter, state word 12, runs from first to
    first+blocks-1. Each block writes 16 words to out: output words 0 to 7, then cv[i] XOR state word 8+i for
    i = 0 to 7. The header's *_pre function stores the 8 words of cv after the pre block, where the loop reads
    them. Returns the kernel and its header text.

    S registers: spare holds the counter, spare+1 the end counter, spare+2 the out pointer and spare+3 the pre
    pointer. r8 takes the counter before each compression.
    """
    kern = Kernel('stream', fpu=FPU, zero=range(1, 16), vary=[], vary_state=[12], imm={0: 1}, outs=range(16))
    spare = kern.free
    sreg = kern.s
    kern.e(
        PUSH + ';add r3,r2;vmov s%d,s%d,r2,r3;'  # counter and end counter
        'vmov s%d,s%d,r0,r1;1:' % (spare, spare + 1, spare + 2, spare + 3)  # out and pre; loop
    )
    kern.e(kern.start('r1') + ';vmov r8,s%d' % spare)
    kern.out += kern.body
    kern.low(8, keep=True)
    # Store output words 0 to 7, then load cv from after the pre block into r0 to r7.
    kern.e('vmov r12,lr,s%d,s%d;stm r12!,{r0-r7};add lr,#%d;ldm lr,{r0-r7}' % (spare + 2, spare + 3, 4 * kern.words))
    for i in range(4):
        # cv[4+i] ^= state word 12+i; cv[i] ^= state word 8+i, read from its S register.
        kern.e(
            'eor r%d,r%d,%s;vmov r%d,s%d;eor r%d,r%d' % (4 + i, 4 + i, kern.sh(12 + i), 8 + i, sreg[8 + i], i, 8 + i)
        )
    kern.e(
        'stm r12!,{r0-r7};'  # output words 8 to 15
        'vmov r2,r3,s%d,s%d;adds r2,#1;cmp r2,r3;beq 2f;'  # next counter; stop at the end counter
        'vmov s%d,r2;vmov s%d,r12;sub r1,lr,#%d;b 1b;2:'  # save counter and out, r1 back to pre
        % (spare, spare + 1, spare, spare + 2, 4 * kern.words)
        + POP
    )
    return kern, (
        'void b3_stream(u32 *out, const u32 *pre, u32 first, u32 blocks);'
        '   // output blocks of a hash whose last block is the word 1\n'
    ) + kern.header(''.join(' o[%d] = cv[%d];' % (kern.words + i, i) for i in range(8)))


def absorb():
    """Emits b3_absorb(out, cv, in, shape): hashes whole 16-word blocks from in, starting from the 8 words of cv.

    shape = blocks << 16 | flags << 8 | length; flags and length are for the last block, and the others have
    length 64 and flags 0. The block counter is 0 throughout. There is no pre block. Writes 8 words to out.
    With FPU, the IV is kept as a table at label 3 and loaded into s0 to s3 for each block.
    Returns the kernel and its header text.

    Registers: r0 to r7 hold the chaining value, r8 to r11 state words 12 to 15 (counter low and high, length,
    flags). S register spare holds the in pointer and spare+1 the shape, one block less per block hashed.
    """
    kern = Kernel('absorb', fpu=FPU, pre=False)
    spare = kern.free
    kern.e(
        PUSH + ';ldm r1,{r4-r11};vmov s%d,s%d,r2,r3;'  # cv; in and shape
        'mov r0,r4;mov r1,r5;mov r2,r6;mov r3,r7;'  # cv into r0 to r7
        'mov r4,r8;mov r5,r9;mov r6,r10;mov r7,r11' % (spare, spare + 1)
    )
    kern.e('1:vmov r12,s%d' % spare)  # loop over blocks
    kern.bulk('r12!', kern.s['m', 0], 16, 8)
    kern.e(
        'vmov lr,s%d;sub lr,#0x10000;vmov s%d,s%d,r12,lr' % (spare + 1, spare, spare + 1)
        + ';adr r12,3f;vldm r12,{s0-s3}' * FPU
    )
    # Counter 0, length 64 and flags 0, or, when this is the last block, length and flags from shape.
    kern.e('mov r8,#0;mov r9,#0;mov r10,#64;mov r11,#0;' 'cmp lr,#0x10000;bhs 2f;uxtb r10,lr;lsr r11,lr,#8;2:')
    kern.out += kern.body
    kern.low(8)
    kern.e(
        'vmov lr,s%d;cmp lr,#0x10000;bhs 1b;'  # more blocks left: loop
        'ldr r12,[sp];stm r12,{r0-r7};' % (spare + 1) + POP + (';.align 2;3:.word ' + ','.join(map(hex, IV))) * FPU
    )
    return kern, (
        'void b3_absorb(u32 *out, const u32 *cv, const u32 *in, u32 shape);'
        '   // 8 words out; shape = blocks << 16 | flags << 8 | length, the last two for the last block\n'
    )


def identifier(n, chain):
    """Returns the 32-byte BLAKE3 identifier of a ledger for the set of n-word values, given 32 bytes chain.

    The hashed input is the name 'pq-sig128' or 'pq-sig192' padded with zeros to 16 bytes, chain, the
    parameter bytes padded with zeros to 22 bytes (for n == 6, six more bytes padded to 10), and the bytes of base.
    """
    # base(v, d): d bytes; byte i is v * (2i+1) // (2d) - 7, clamped to [0, v - 15].
    base = lambda v, d: bytes(min(max(v * (2 * i + 1) // (2 * d) - 7, 0), v - 15) for i in range(d))
    if n == 4:
        return blake3(
            b'pq-sig128'.ljust(16, b'\0')
            + chain
            + bytes([64, 15, 71, 8, 23, 12, 4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5]).ljust(22, b'\0')
            + base(64, 71)
        ).digest()
    return blake3(
        b'pq-sig192'.ljust(16, b'\0')
        + chain
        + bytes([77, 15, 84, 8, 26, 12] + [5, 5, 6] * 4).ljust(22, b'\0')
        + bytes([11, 24, 39, 13, 4, 1]).ljust(10, b'\0')
        + base(77, 84)
    ).digest()


def write(folder, fpu):
    """Writes kernels128.s and kernels128.h (n = 4), and kernels192.s and kernels192.h (n = 6), into folder.

    fpu chooses the forms that keep state in FPU registers; it is stored in the global FPU, which the kernel
    builders read. Chain kernels 1 on are built like chain kernel 0. Each header begins with TEST_ID, the
    identifier for chain bytes b'test chain' padded with spaces to 32, as eight little-endian words.
    """
    global FPU
    FPU = fpu
    for n in (4, 6):
        first = chain(n, 0)
        kernels = (
            [first]
            + [chain(n, j, first[0]) for j in range(1, n // 2)]
            + [
                single('secret', n, n, 'a FORS leaf'),
                single('node', n, 2 * n, 'a tree node'),
                search(n),
                stream(),
                absorb(),
            ]
        )
        open(folder + '/kernels%d.s' % (32 * n), 'w').write(
            '@ Written by kernels.py.\n' + HEAD + ''.join(kern.text() for kern, head in kernels)
        )
        open(folder + '/kernels%d.h' % (32 * n), 'w').write(
            '// Written by kernels.py.\n#define TEST_ID {%s}\n'
            % ', '.join(map(hex, struct.unpack('<8I', identifier(n, b'test chain'.ljust(32)))))
            + ''.join(head for kern, head in kernels)
        )


if __name__ == '__main__':
    write(os.path.dirname(os.path.abspath(__file__)), False)
