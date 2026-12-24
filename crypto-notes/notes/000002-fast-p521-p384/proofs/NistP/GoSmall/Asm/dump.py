#!/usr/bin/env python3
"""dump.py PACKAGE_DIR GOARCH OUT.S [avx2|slow]: (with avx2, of avx2_amd64.s; with slow, drainSlowly; without, the rest) builds the package's test binary and writes every function that comes from its .s files, as GNU objdump reads
the bytes, in the text that ../../Machine reads.  Addresses become labels, and read-only data their bytes.
The text is then assembled and read back, and has to give the same instructions.  Trusted, with objdump, for: the program of the theorems is what Go linked."""
import os, re, subprocess, sys, tempfile
pkg, arch, out = os.path.realpath(sys.argv[1]), sys.argv[2], sys.argv[3]
tool = lambda t: ('aarch64-linux-gnu-' if arch == 'arm64' else '') + t
run = lambda *a, **k: subprocess.run(a, check=True, capture_output=True, text=True, **k).stdout
kept = tempfile.TemporaryDirectory(); tmp = kept.name
go = lambda *a, **k: run('go', *a, cwd=pkg, env=dict(os.environ, GOARCH=arch, CGO_ENABLED='0'), **k)
go('vet', '.')      # among others, the arguments' offsets against the declarations
go('test', '-c', '-o', tmp + '/t', '.')
linked = os.environ.get('LINKED')      # another link of the package (linked.sh)
if linked:
    open(tmp + '/names', 'w').write(''.join('%s %s\n' % m for m in set(re.findall(r' (\S+/(fastp\.\S+))$', run(tool('nm'), linked), re.M))))
    run(tool('objcopy'), '--redefine-syms', tmp + '/names', linked, tmp + '/t')
syms = {w[3]: (int(w[0], 16), int(w[1], 16), w[2]) for w in map(str.split, run(tool('nm'), '-S', tmp + '/t').splitlines()) if len(w) == 4}
label = lambda s: 'Lgo_' + re.sub(r'\W', '_', s.lower().lstrip('$').removeprefix('fastp.'))
code = sorted((d[0], s) for s, d in syms.items() if d[2] in 'tT')
where = go('tool', 'addr2line', tmp + '/t', input=''.join('0x%x\n' % a for a, _ in code)).splitlines()[1::2]
home = next(os.path.dirname(f) for (_, s), f in zip(code, where) if s.startswith('fastp.') and '.s:' in f) if linked else pkg
names = [s for (_, s), f in zip(code, where, strict=True) if re.fullmatch(re.escape(home) + r'/(?!internal/checkasm/).*\.s:\d+', f)]
assert 'fastp/' not in go('list', '-deps', '.')      # checkasm serves tests only
open(tmp + '/go_asm.h', 'w').close()
go('tool', 'asm', '-gensymabis', '-p', 'fastp', '-I', tmp, '-I', go('env', 'GOROOT').strip() + '/pkg/include', '-o', tmp + '/abis', *go('list', '-f', '{{join .SFiles " "}}').split())
assert linked or {l.split()[1] + '.abi0' for l in open(tmp + '/abis') if l.startswith('def')} == {n for n in names if n.startswith('fastp.')}, 'a function is not linked'
avx2 = sys.argv[4:] == ['avx2']
names = [s for (_, s), f in zip(code, where) if s in names and ('/avx2_amd64.s:' in f) == avx2 and (s == 'fastp.drainSlowly.abi0') == (sys.argv[4:] == ['slow'])]
entries = {syms[n][0]: label(n.removesuffix('.abi0') if n.startswith('fastp.') else n + '_local') for n in names}
assert len(set(entries.values())) == len(names) and not any(re.search(r'_(\d+|local)$', label(n.removesuffix('.abi0'))) for n in names)      # labels that this script makes end so


def listing(file, lo=0, hi=None):
    """address and text of each instruction; no byte is left out"""
    r, code = ['--start-address=%d' % lo, '--stop-address=%d' % hi] if hi else [], []
    for m in re.finditer(r'^ *([0-9a-f]+):\t([0-9a-f ]+)\t(.*)$', run(tool('objdump'), '-dz', '--insn-width=16', *r, file), re.M):
        assert int(m[1], 16) == lo
        code.append((lo, re.sub(r'\s+', ' ', m[3].split('//')[0]).strip()))
        lo += len(m[2].replace(' ', '')) // 2
    assert hi in (None, lo)
    return code


text, data, want = [], {}, []
for n in names:
    lo, size, _ = syms[n]
    here = entries[lo]
    code = listing(tmp + '/t', lo, lo + size)
    assert re.match('ret|jmp|b ', [i for _, i in code if i != 'udf #0'][-1]), n + ': runs off its end'
    if here == 'Lgo_cpumodel':      # the model has no cpuid: this text is read, not proved
        assert [i for _, i in code] == ['xor %eax,%eax', 'cpuid', 'mov %ebx,0x8(%rsp)', 'mov $0x1,%eax', 'cpuid', 'mov %eax,0xc(%rsp)', 'ret'], code
        continue
    if here == 'Lgo_implementer':      # the model has no such register: this text is read, not proved
        assert [i for _, i in code if i != 'udf #0'] == ['mrs x0, midr_el1', 'ubfx x0, x0, #24, #8', 'str x0, [sp, #8]', 'ret'], code
        continue
    targets = sorted({int(m[1], 16) for _, i in code for m in [re.search(r' (?:0x)?([0-9a-f]+) <[^>]*>$', i)] if m and '#' not in re.sub('#[0-9]+', '', i) and not i.startswith('adrp')})
    targets = [t for t in targets if t not in entries]
    assert all(lo <= t < lo + size for t in targets), n + ': a jump or call leaves the functions'
    text.append(here + ':')
    page = None
    for a, i in code:
        m = re.fullmatch(r'adrp (x\d+), ([0-9a-f]+) <.*', i)
        if m:       # a page and the offset that the next instruction adds
            off = re.fullmatch('add %s, %s, #0x([0-9a-f]+)' % (m[1], m[1]), dict(code)[a + 4])
            assert a + 4 not in targets, (n, i)
            at = int(m[2], 16) + int(off[1], 16)
            page = next((s for s, d in syms.items() if d[0] == at and d[1] and d[2] in 'rR' and at % 8 == 0), None)
            if page == '$i128.' + '0' * 32: page, syms['$zeros'] = '$zeros', syms[page]
            if not page:      # in the test binary the linker gives sixteen zeros no name
                lo2, n2 = re.search(r' \.rodata +(\w+) +(\w+)', run(tool('objdump'), '-h', tmp + '/t')).group(2, 1)
                assert int(lo2, 16) <= at <= int(lo2, 16) + int(n2, 16) - 16 and at % 8 == 0 and syms.setdefault('$zeros', (at, 16, 'r'))[0] == at
                page = '$zeros'
            data[page] = syms[page]
            i = 'adrp %s, %s' % (m[1], label(page))
        elif page:
            i, page = re.sub('#.*', ':lo12:' + label(page), i), None
        if a in targets: text.append('%s_%d:' % (here, targets.index(a)))
        m = re.fullmatch(r'(.*?)-?0x[0-9a-f]+\(%rip\)(.*?) # ([0-9a-f]+) <([\w.]+)(\+0x[0-9a-f]+)?>', i)
        if m:
            d = syms[m[4]]
            assert d[0] % 8 == 0 and int(m[3], 16) == d[0] + int(m[5] or '0', 16)
            data[m[4]] = d
            i = '%s%s+%d(%%rip)%s' % (m[1], label(m[4]), int(m[5] or '0', 16), m[2])
        i = re.sub(r' (?:0x)?([0-9a-f]+) <[^>]*>$', lambda m: ' ' + (entries.get(int(m[1], 16)) or '%s_%d' % (here, targets.index(int(m[1], 16)))), i)
        i = re.sub(r' *//.*', '', i)
        text.append('  ' + re.sub(r'\{v(\d+)(\.\w+)-v(\d+)\2\}', lambda m: '{%s}' % ', '.join('v%d%s' % (k, m[2]) for k in range(int(m[1]), int(m[3]) + 1)), i))      # a range of registers as a list
        want.append(re.sub(r':lo12:@', '#0x0', re.sub(r'Lgo_\w+(\+\d+)?', '@', i)))
head = ['#include "fastp_asm%s.h"' % ('_a64' * (arch == 'arm64')), '/* Written by dump.py from the bytes that %s linked for %s; do not edit. */' % (go('env', 'GOVERSION').strip(), go('env', 'GOOS').strip()), 'FASTP_TEXT go_small'] + ['#@ vl any'] * (arch == 'arm64')
for s, (a, size, kind) in sorted(data.items()):
    assert kind in 'rR', s + ': not read-only'
    dump = run(tool('objdump'), '-s', '--start-address=%d' % a, '--stop-address=%d' % (a + size), tmp + '/t')
    b = bytes.fromhex(''.join(''.join(l[1:].split('  ')[0].split()[1:]) for l in dump.splitlines() if re.match(r' [0-9a-f]+ ', l)))
    assert len(b) == size and size % 8 == 0
    text += ['FASTP_RODATA ' + label(s)[1:], '  .p2align 3, 0x0', label(s) + ':']
    text += ['  .quad 0x%x' % int.from_bytes(b[k:k + 8], 'little') for k in range(0, size, 8)]
pair = r'adrp (x\d+), (\w+)\n  add .*'      # one instruction in the model
open(out, 'w').write(re.sub(pair, r'FASTP_ADR \1, \2', '\n'.join(head + text) + '\n'))
features = '.arch armv8-a\n' if arch == 'arm64' else '.arch generic64\n.arch .avx2\n.arch .bmi\n.arch .bmi2\n' if avx2 else '.arch generic64\n.arch .avx512f\n.arch .avx512vl\n.arch .avx512dq\n.arch .avx512bw\n.arch .avx512_vbmi2\n.arch .avx512ifma\n.arch .bmi\n.arch .bmi2\n'      # what init asks the processor for
SVE = ['Lgo_%s_local' % n for n in ('three384', 'four384', 'three521', 'four521')] * (arch == 'arm64')      # SVE2 only behind the test of the word sve
for n in SVE:
    k = text.index(n + ':')
    assert text[k + 1:k + 5] == ['  ldr x4, [x3, #1488]', '  cbnz x4, %s_0' % n, '  b %sneon_local' % n[:-6], n + '_0:'], n
    assert sum(l.endswith(' ' + n + '_0') for l in text) == 1
    end = next(j for j in range(k + 1, len(text)) if text[j][:-1] in entries.values() or text[j].startswith('FASTP'))
    text[k + 4] += '\n.arch armv8-a+sve2'; text[end] = '.arch armv8-a\n' + text[end]
open(tmp + '/x.s', 'w').write(features + '\n'.join(re.sub(r'^FASTP_RODATA.*', '.section .rodata', l) for l in text) + '\n')
run(tool('as'), '-o', tmp + '/x.o', tmp + '/x.s')
back = [re.sub(r'-?0x[0-9a-f]+\(%rip\)', '@(%rip)', re.sub(r' *(#|//) .*', '', re.sub(r' (?:0x)?[0-9a-f]+ <[^>]*>$', ' @', i))) for _, i in listing(tmp + '/x.o')]
same = lambda i: re.sub(r'\{evex\} |(?<=[, ])0x0(?=\()', '', i)      # encodings that mean the same
bad = [(a, b) for a, b in zip(want, back) if same(a) != same(b)]
assert len(want) == len(back) and not bad, bad[:5]
if arch == 'arm64':      # by mnemonic: on Arm's list for DIT as code/tools/dit_a64.txt has it, or named here and in README.md
    rows = [l.split() for l in open(os.path.dirname(os.path.realpath(__file__)) + '/../../../../code/tools/dit_a64.txt') if l[0] != '#']
    alias = dict(sxtw='sbfx', ngc='sbc', uxtl='ushll')
    for i in want:
        op, kind = i.split()[0].split('.')[0], 'sve' if re.search(r'\b[zp]\d', i) else 'neon' if re.search(r'\b[vqdshb]\d', i) else 'base'
        op = op.rstrip('2') if kind == 'neon' and not re.match('zip|uzp|trn|ld|st', op) else op
        says = {r[3] for r in rows if r[:2] == [kind, alias.get(op, op)]}
        assert says and 'no' not in says or op in ('rshrn', 'fmov', 'ld1', 'udf', 'adrp'), i
body = lambda t, n: re.search(r'(?ms)^%s:\n.*?(?=^Lgo_[a-z\d]+(_local)?:|^FASTP|\Z)' % n, t)[0]
for n in {'Lgo_drain', 'Lgo_drainslowly', 'Lgo_zeroregisters', 'Lgo_zeroregistersarm'} & set(entries.values()):      # what these are for is more than their theorems say
    assert body(open(out).read(), n) == body(open(os.path.dirname(os.path.realpath(__file__)) + '/pinned.txt').read(), n), n
for n in {'Lgo_mul521', 'Lgo_wide521', 'Lgo_double521', 'Lgo_steps521'} & set(entries.values()) if arch == 'amd64' and 'Lgo_wide521' in entries.values() else ():
    text = body(open(out).read(), n)      # the tail follows the jump back, and R12 is the pace
    assert re.search(r'\n  j(g|ne) \w+\n  test %r12,%r12\n  jns (\w+)\n  vpxorq %xmm16,%xmm16,%xmm16\n(  vmovdqu64 %ymm16,\(%r8\)\n){40}\2:\n  vzeroupper\n', text) and text.count('vzeroupper') == 1, n
    assert re.findall(r'.*%r12.*', text) == ['  vmovq %xmm16,%r12', '  test %r12,%r12'] and re.findall(r'.*%r12.*', body(open(out).read(), 'Lgo_product521x%d_local' % (8 if 'wide' in n else 4))) in ([], ['  test %r12d,%ecx']), n
assert len(re.findall(r'\n  movl \$0x1fbf,\(%rsp\)\n  stmxcsr \(%rsp\)\n', open(out).read())) == open(out).read().count('stmxcsr')      # the models give the first store no use
print(len(want), 'instructions,', len(data), 'data symbols')
