#!/usr/bin/env python3
"""arm.py IMAGE.s OUT.s [PLANT]: the binary for AArch64 with events in line. Each block, address, operand of a division, amount of a shift by a
register and target of an indirect call enters a hash, and with CT_HALVES set each upper half of a factor of a 64-bit product. The hash lives in
x29 and values pass through x18; the binary uses neither. PLANT puts a leak after each 64-bit product: branch, division, shift, product or register."""
import os, sys
names, img = {}, bytearray(); plant = sys.argv[3] if len(sys.argv) > 3 else ''
for l in map(str.strip, open(sys.argv[1])):
    if l.startswith('.section'): break
    if l.endswith(':'): names.setdefault(len(img), []).append(l[:-1])
    if l.startswith('.byte'): img += bytes(map(int, l[5:].split(',')))
code = next(a for a, n in names.items() if 'm_out1' in n)
bits = lambda w, k, n: w >> k & (1 << n) - 1
signed = lambda v, n: v - (v >> n - 1 << n)
words = {a: int.from_bytes(img[a:a + 4], 'little') for a in range(code, len(img), 4)}
def target(a, w):
    if bits(w, 26, 5) == 0b00101: return a + 4 * signed(bits(w, 0, 26), 26)
    if bits(w, 24, 8) == 0x54: return a + 4 * signed(bits(w, 5, 19), 19)
heads = {target(a, w) for a, w in words.items()}
out = ['.text', '.balign 64', 'tables:'] + ['.byte ' + ','.join(map(str, img[a:min(a + 32, code)])) for a in range(0, code, 32)]
x = lambda r: 'xzr' if r == 31 else f'x{r}'
xs = lambda r: 'sp' if r == 31 else f'x{r}'
def event(load): out.extend([load, 'eor x29, x18, x29, ror #23', 'add x29, x29, x29, lsl #7', 'eor x29, x29, x29, lsr #29'])
def block(a): event(f'mov x18, #{a // 4 % 65536}')
def cell(op, r, name): out.extend([f'adrp x18, {name}', f'{op} {r}, [x18, :lo12:{name}]'])
def address(r, name): out.extend([f'adrp x{r}, {name}', f'add x{r}, x{r}, :lo12:{name}'])
def step(a, w):
    d, n, m, b, v = bits(w, 0, 5), bits(w, 5, 5), bits(w, 16, 5), bits(w, 10, 6), bits(w, 31, 1); t = target(a, w); product = False
    if t is not None:
        if bits(w, 24, 8) == 0x54: out.append(f'b.{"eq ne hs lo mi pl vs vc hi ls".split()[bits(w, 0, 4)]} .L{t}'); block(a + 4)
        else: out.append(f'{"bl" if v else "b"} .L{t}')
        return
    if bits(w, 24, 5) == 0b10000: address(d, f'tables + {a + signed(4 * bits(w, 5, 19) + bits(w, 29, 2), 21)}'); return
    if w & ~0x3e0 == 0xD63F0000:
        event(f'mov x18, x{n}'); cell('str', 'x29', 'ct_g'); out.append(f'blr x{n}'); cell('ldr', 'x29', 'ct_g'); return
    if w == 0xD65F03C0: event('mov x18, x30')
    elif bits(w, 27, 3) == 7 and not bits(w, 25, 1):
        if bits(w, 24, 2) == 0 and bits(w, 21, 1): event(f'add x18, {xs(n)}, x{m}, uxtx #{bits(w, 12, 1) * (4 if bits(w, 26, 1) else bits(w, 30, 2))}')
        else: event(f'mov x18, {xs(n)}')
    elif bits(w, 21, 10) == 0b0011010110:
        if b == 2: event(f'mov x18, {x(n)}' if v else f'ubfx x18, {x(n)}, #0, #32'); event(f'mov x18, {x(m)}' if v else f'ubfx x18, {x(m)}, #0, #32')
        else: event(f'and x18, {x(m)}, #{63 if v else 31}')
    elif v and bits(w, 24, 7) == 0b0011011:
        product = d != 31
        if os.environ.get('CT_HALVES'): event(f'lsr x18, {x(n)}, #32'); event(f'lsr x18, {x(m)}, #32')
    out.append(f'.inst {w:#x}')
    if product and plant == 'branch': out.append(f'tbz x{d}, #3, 1f'); block(a); out.append('1:')
    if product and plant == 'division': step(a, 0x9AC0081F | d << 5 | d << 16)
    if product and plant == 'shift': step(a, 0x9AC0201F | d << 5 | d << 16)
    if product and plant == 'product': step(a, 0x9B007C1F | d << 5 | d << 16)
    if product and plant == 'register': out.extend([f'fmov d9, x{d}', 'eor v8.16b, v8.16b, v9.16b'])
for a, w in words.items():
    for n in names.get(a, []):
        if not n.startswith('m_'):      # an entry: x29 and x30 of the caller are kept in memory
            out += [f'.globl {n}', f'{n}:']; cell('str', 'x29', 'ct_fp'); cell('str', 'x30', 'ct_lr'); cell('ldr', 'x29', 'ct_g'); address(30, 'ct_back'); block(a)
    if a in heads: out.append(f'.L{a}:'); block(a)
    if w: step(a, w)
out.append('ct_back:'); cell('str', 'x29', 'ct_g'); cell('ldr', 'x29', 'ct_fp'); cell('ldr', 'x30', 'ct_lr')
out += ['ret', '.bss', '.balign 8', 'ct_fp: .skip 8', 'ct_lr: .skip 8', '.section .note.GNU-stack,"",%progbits']
open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
