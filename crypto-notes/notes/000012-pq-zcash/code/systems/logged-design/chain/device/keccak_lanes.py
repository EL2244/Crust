# keccak_lanes.py IN OUT : from keccak_asm.h, kfo of 12 rounds, whose mode n = 8 stores lanes 0..7 only,
# and kf24 of 24 rounds.
#
# Run as:  python keccak_lanes.py keccak_asm.h OUT
#
# Line 2 (0-based) of the input holds the ARM inline assembly as a C string literal. Inside that literal,
# instructions are separated by the two characters backslash and 'n', written '\\n' below. The round body
# lies between the mode test ('cmp lr,#4' ... 'beq 6f\n') and the stack release 'add sp,#472'.
#
# The body is copied twice. The first copy is unchanged and serves every mode except 8. The second copy,
# at label 6 and reached when lr == 8, is pruned by a backward liveness pass: a store is kept only if
# its immediate offset is below 64 (the first 8 lanes of 8 bytes), and any other instruction is kept only
# if its destination register is read later by something kept.
#
# OUT receives the rewritten assembly line, the line after '#else' with 'kfo(' renamed to 'kf24(',
# and every line after '#endif'.
import re, sys

# L: input lines.  s: the assembly line.
# i: start of the mode test 'cmp lr,#4', which is replaced.
# j: first character after 'beq 6f\n' (8 characters long), the start of the round body.
# k: start of the epilogue 'add sp,#472' that follows the body.
# full: body instructions; the last split piece, empty, is dropped.
# live: registers whose current value is still needed, scanning from the end.
# o: kept instructions, collected in reverse order.
L = open(sys.argv[1]).read().split('\n')
s = L[2]
i = s.index('cmp lr,#4')
j = s.index('beq 6f\\n') + 8
k = s.index('add sp,#472', j)
full = s[j:k].split('\\n')[:-1]
live = set()
o = []

# Backward liveness scan over the body.
# op: mnemonic.  a: operand text.  r: registers named in the operands, destination first.
for x in full[::-1]:
    op, a = x.split(' ', 1)
    r = re.findall(r'\b(r\d+|lr|sp)\b', a)
    if op == 'str':
        # Keep stores into bytes 0..63 of the state; every register they name becomes live.
        if int(re.findall(r'#(\d+)', a)[0]) < 64:
            o.append(x)
            live |= set(r)
    elif r[0] in live:
        o.append(x)
        # two: two-operand form, where the destination is also a source
        # (one register, or two registers and one comma, except ror and ldr).
        two = op != 'ldr' and (len(r) == 1 or len(r) == 2 and op != 'ror' and a.count(',') == 1)
        # A pure write ends the destination's live range; a two-operand form keeps it live.
        if not two:
            live.discard(r[0])
        live |= set(r[1:])

# e: the epilogue that ends each copy of the body.
# The new line tests for mode 8, runs the full body otherwise, and at label 6 runs the pruned body.
assert 'kfo(' in L[L.index('#else') + 1], 'kfo'
e = 'add sp,#472\\npop {r4-r11,pc}\\n'
L[2] = s[:i] + 'cmp lr,#8\\nbeq 6f\\n' + s[j:k] + e + '6:\\n' + '\\n'.join(o[::-1]) + '\\n' + e + '");}'
open(sys.argv[2], 'w').write(
    '\n'.join([L[2], L[L.index('#else') + 1].replace('kfo(', 'kf24(')] + L[L.index('#endif') + 1 :])
)
