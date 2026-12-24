#!/usr/bin/env python3
"""Writes rows.S: a 6 x 6 word product by rows, in four ways of handling the carries."""
out = ['.text']
ACC = ['%r8', '%r9', '%r10', '%r11', '%r12', '%r13', '%r14']
def form(name, how):
    o = ['.globl ' + name, '.p2align 6', name + ':'] + ['push ' + r for r in ('%rbx', '%rbp', '%r12', '%r13', '%r14', '%r15')]
    o += ['mov %rsp, 248(%rsi)', 'mov %rdi, 240(%rsi)', 'mov %rsi, %rsp', '.p2align 6', '1:']  # a: 0(%rsp), b: 64, result: 128
    acc = list(ACC[:6])
    o += ['xor %s, %s' % (r + 'd', r + 'd') for r in acc]
    for i in range(6):
        o.append('mov %d(%%rsp), %%rdx' % (64 + 8 * i))
        if how == 'adx':  # low halves on the carry flag, high halves on the overflow flag
            top = ACC[6] if i == 0 else free
            o.append('xor %eax, %eax')
            for j in range(6):
                hi = top if j == 5 else '%rbx'
                o += ['mulx %d(%%rsp), %%rcx, %s' % (8 * j, hi), 'adcx %%rcx, %s' % acc[j]]
                if j < 5: o.append('adox %%rbx, %s' % acc[j + 1])
            o += ['adcx %%rax, %s' % top, 'adox %%rax, %s' % top]
        else:  # the row first (one chain), then into the sum (a second chain)
            t = ['%rax', '%rbx', '%rcx', '%rbp', '%rsi', '%rdi']
            top = ACC[6] if i == 0 else free
            first = {'add': [], 'clc': ['clc'], 'xor': ['xor %r15d, %r15d']}[how]
            op = lambda j: 'add' if how == 'add' and j == 0 else 'adc'
            o += ['mulx (%%rsp), %s, %s' % (t[0], t[1])] + first
            for j in range(1, 6):
                o += ['mulx %d(%%rsp), %%r15, %s' % (8 * j, t[j + 1] if j < 5 else top), '%s %%r15, %s' % (op(j - 1), t[j])]
            o += ['adc $0, %s' % top] + first
            o += ['%s %s, %s' % (op(j), t[j], acc[j]) for j in range(6)] + ['adc $0, %s' % top]
        o.append('mov %s, %d(%%rsp)' % (acc[0], 128 + 8 * i))
        free, acc = acc[0], acc[1:] + [top]
    o += ['mov %s, %d(%%rsp)' % (r, 176 + 8 * j) for j, r in enumerate(acc)]
    o += ['decq 240(%rsp)', 'jnz 1b', 'mov 248(%rsp), %rsp'] + ['pop ' + r for r in ('%r15', '%r14', '%r13', '%r12', '%rbp', '%rbx')] + ['ret']
    out.extend(o)
for h in ('adx', 'add', 'clc', 'xor'):
    form('rows_' + h, h)
out.append('.section .note.GNU-stack,"",@progbits')
open('rows.S', 'w').write('\n'.join(out) + '\n')
