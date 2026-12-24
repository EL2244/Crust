# Writes the BLAKE3 compression for Cortex-M4, in Thumb-2 assembly, to blake3.s. Run as
# `python3 blake3_asm.py`; it writes blake3.s in the current directory.
#
# Rotations are folded into the operands of later instructions; row c of the state lives on the stack. Rows a, b and d
# of the 4x4 state stay in r0-r3, r4-r7 and r8-r11. Each word of row c is loaded into r12 for one G step and stored
# back. Within the rounds, no rotation by 16, 12, 8 or 7 gets an instruction to itself. Each becomes the shifted operand
# of the next instruction that reads the register. As a result, between steps a register of row b holds b rotated left
# by 7, and a register of row d holds d rotated left by 8. The message block is copied into the stack frame. Each
# round's message order is worked out here, so the generated code reads message words at fixed offsets.
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
P = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]


def rounds(keep=lambda r, g: True, out=True):
    """Return the seven rounds of BLAKE3 as assembly statements separated by ';'.

    Frame: message words 0..63, row c 64..79.
    In: r0-r7 the chaining value, r8-r11 the counter (low, high), the block length and the flags.
    Out: r0-r7 the first eight words of the output.

    keep(r, g) says whether to emit step g of round r. Steps 0-3 are the columns and 4-7 the diagonals.
    With out false, only the steps are returned, without the final xor of the rows.
    During a step r12 holds the word of row c and lr holds a message word.
    The first round's column steps take b and d unrotated, and they build row c from the IV.
    Afterwards row b is held rotated left by 7 and row d rotated left by 8.
    """
    code = ''
    order = list(range(16))  # the message word at each place of the current round
    for rnd in range(7):
        for step in range(8):
            if not keep(rnd, step):
                continue
            col = step % 4
            diag = step // 4
            # Registers of a and b, the stack offset of c and the register of d for this G.
            ra, rb, c_slot, rd = (
                'r%d' % col,
                'r%d' % (4 + (col + diag) % 4),
                64 + 4 * ((col + 2 * diag) % 4),
                'r%d' % (8 + (col + 3 * diag) % 4),
            )
            first = rnd == 0 and diag == 0
            # Pending rotations of b and d; none before the first column steps.
            rot7, rot8 = ('', '') if first else (',ror #7', ',ror #8')
            code += 'ldr lr,[sp,#%d];' % (4 * order[2 * step]) + (
                'movw r12,#%d;movt r12,#%d;' % (IV[col] & 65535, IV[col] >> 16)
                if first
                else 'ldr r12,[sp,#%d];' % c_slot
            )
            code += (
                f'add {ra},{ra},{rb}{rot7};add {ra},{ra},lr;'  # a += b + m[2g]
                f'ldr lr,[sp,#{4*order[2*step+1]}];'
                f'eor {rd},{ra},{rd}{rot8};'  # d ^= a, its rotation by 16 left to the readers
                f'add r12,r12,{rd},ror #16;'  # c += d
                f'eor {rb},r12,{rb}{rot7};'  # b ^= c, its rotation by 12 left to the readers
                f'add {ra},{ra},{rb},ror #12;add {ra},{ra},lr;'  # a += b + m[2g+1]
                f'eor {rd},{ra},{rd},ror #16;'  # d ^= a, held rotated left by 8
                f'add r12,r12,{rd},ror #8;'  # c += d
                f'eor {rb},r12,{rb},ror #12;'  # b ^= c, held rotated left by 7
                f'str r12,[sp,#{c_slot}];'
            )
        order = [order[p] for p in P]
    if not out:
        return code
    # Words 4-7: b ^ d = (b' ^ (d' ror 1)) ror 7 for the held b' = b rol 7 and d' = d rol 8.
    code += ''.join(f'eor r{4+col},r{4+col},r{8+col},ror #1;ror r{4+col},r{4+col},#7;' for col in range(4))
    # Words 0-3: a ^ c, with c from the stack.
    return code + (
        'ldr r12,[sp,#64];ldr lr,[sp,#68];eor r0,r12;eor r1,lr;'
        'ldr r12,[sp,#72];ldr lr,[sp,#76];eor r2,r12;eor r3,lr;'
    )


def body(hi, lf):
    """Return the body of a compression function as statements separated by ';'.

    On entry: r0 the output, r1 the chaining value (8 words), r2 the 64-byte block, r3 the counter's low word.
    hi is code that puts the counter's high word in r9.
    lf is the stack offset, after the prologue, of the argument word whose low byte is the block length
    and whose next byte is the flags. If that word is negative, all 16 words of the output are written.
    Otherwise only the first 8 are written.
    Frame: message 0..63, row c 64..79, the output pointer at 80, the chaining value pointer at 84,
    saved r4-r11 and lr at 88..123, stack arguments from 124.
    """
    code = (
        (
            'push {r0,r1,r4-r11,lr};sub sp,#80;'
            # Copy the block into the frame, 32 bytes at a time.
            'ldm r2!,{r4-r11};mov r12,sp;stm r12!,{r4-r11};'
            'ldm r2,{r4-r11};stm r12!,{r4-r11};'
            'mov r8,r3;'
        )
        + hi
        + (
            f'ldr r11,[sp,#{lf}];uxtb r10,r11;ubfx r11,r11,#8,#8;'  # r10 length, r11 flags
            f'ldm r1,{{r0-r7}};'
        )
        + rounds()
    )
    # Eight words: store r0-r7 and return.
    code += f'ldr lr,[sp,#{lf}];cmp lr,#0;bmi 1f;' f'ldr r12,[sp,#80];stm r12,{{r0-r7}};add sp,#88;pop {{r4-r11,pc}};'
    # Sixteen words: park words 0-7 on the message, load the chaining value,
    # words 12-15 = d ^ cv[4..7] (d still held rotated left by 8), words 8-11 = c ^ cv[0..3].
    # Words 8-15 go to output + 32, then words 0-7 below them.
    code += (
        ('1:stm sp,{r0-r7};ldr r0,[sp,#84];ldm r0,{r0-r7};')
        + ''.join(f'eor r{4+col},r{4+col},r{8+col},ror #8;' for col in range(4))
        + (
            'add lr,sp,#64;ldm lr,{r8-r11};'
            'eor r0,r8;eor r1,r9;eor r2,r10;eor r3,r11;'
            'ldr r12,[sp,#80];add r12,#32;stm r12,{r0-r7};'
            'ldm sp,{r0-r7};stmdb r12,{r0-r7};'
            'add sp,#88;pop {r4-r11,pc}'
        )
    )
    return code


# Wrap the statements b as the global Thumb function n, in its own section, one statement a line.
fn = lambda n, b: (
    '.section .text.%s,"ax"\n' '.global %s\n' '.type %s,%%function\n' '.thumb_func\n' '%s:\n' '%s\n' '.size %s,.-%s\n'
) % (n, n, n, n, b.replace(';', '\n'), n, n)

if __name__ == '__main__':
    # b3_compress takes the counter's high word as the first stack argument and the length and flags as the
    # second; b3_short takes a counter's high word of 0 and the length and flags as its only stack argument.
    open('blake3.s', 'w').write(
        '.syntax unified\n.thumb\n'
        + fn('b3_compress', body('ldr r9,[sp,#124];', 128))
        + fn('b3_short', body('mov r9,#0;', 124))
    )
