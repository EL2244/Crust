#!/usr/bin/env python3
"""a64_formats.py: GNU as for ELF (which xcheck64 compares with the parser), LLVM for ELF and LLVM for Mach-O produce the same encoding of each
AArch64 function, with the same targets of calls and addresses, and the same constants."""
import glob, os, re, subprocess, sys, tempfile
code = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code/asm')
run = lambda *a: subprocess.run(a, check=True, capture_output=True, text=True).stdout
def read(cc, f, names):
    with tempfile.TemporaryDirectory() as t:
        run(*cc, '-c', '-I' + code + '/include', f, '-o', t + '/o')
        text, data = run('llvm-objdump', '-dr', '--show-all-symbols', t + '/o'), run('llvm-objdump', '-s', '-t', t + '/o')
    out, now, where = {}, None, {}
    for l in text.splitlines():
        if m := re.match(r'([0-9a-f]+) <(\w+)>:', l):
            if m[2] in names: now = out.setdefault(m[2], []); where[int(m[1], 16)] = m[2]
        elif (m := re.match(r'\s+[0-9a-f]+:\s+(R_AARCH64|ARM64_RELOC)_(\w+)\s+(\S+)', l)) and now is not None:
            now[-1][1].append((m[2], m[3]))
        elif (m := re.match(r'\s*([0-9a-f]+): ([0-9a-f]{8})\s+(.*)', l)) and now is not None:
            now.append([int(m[2], 16), [], int(m[1], 16)])
    sections, table, name = {}, {}, None
    for l in data.splitlines():
        if m := re.match(r'Contents of section (\S+):', l): name = m[1].split(',')[-1]; sections[name] = [None, b'']
        elif (m := re.match(r' ([0-9a-f]{4,}) ((?:[0-9a-f]{2,8} )+)', l)) and name:
            if sections[name][0] is None: sections[name][0] = int(m[1], 16)
            sections[name][1] += bytes.fromhex(m[2].replace(' ', ''))
        elif (m := re.match(r'([0-9a-f]{16}) .{7} (\S+)\s+(?:[0-9a-f]{16} )?(?:\.hidden )?(\S+)$', l)): table[m[3]] = (m[2].split(',')[-1], int(m[1], 16))
    start = lambda s: (s, sections[s][0]) if s in sections else table[s]
    constants = [s for s in sections if re.match(r'\.rodata|__const', s)]
    for fn in out.values():
        while fn and fn[-1][0] in (0xd503201f, 0): fn.pop()  # padding
        for i in fn:
            w, rel, at = i
            if w & 0xffffffe0 == 0x4f00e400: w = w & 31 | 0x6f00e400  # movi v.16b, #0 stands for movi v.2d, #0 on Mach-O
            kinds = [k for k, _ in rel if k != 'ADDEND']
            if kinds:
                sym, _, add = [s for k, s in rel if k != 'ADDEND'][0].partition('+')
                add = int(add or '0', 16) + sum(int(s, 16) for k, s in rel if k == 'ADDEND')
                if re.search('CALL26|JUMP26|BRANCH26', kinds[0]): i[:] = [w >> 26, re.sub(r'^\.text\.|^_', '', sym), add]
                else:  # an address of constants, from the start of their section
                    s, a = start(sym)
                    i[:] = [w & (0x9f00001f if re.search('PAGE21|PG_HI21', kinds[0]) else 0xffc003ff), s in constants, a + add - sections[s][0]]
            elif w >> 26 in (0x05, 0x25) and (to := at + 4 * ((w & 0x3ffffff ^ 1 << 25) - (1 << 25))) in where and not fn[0][2] <= to <= fn[-1][2]:
                i[:] = [w >> 26, where[to], 0]
            else: i[:2] = [w, None]
        for i in fn:
            if i[1] is None: i[2] = 0
    assert len(constants) < 2
    return out, [(sections[s][1], sections[s][0] % 64) for s in constants]
bad = words = 0
for f in sorted(glob.glob(code + '/aarch64/*.S')):
    text = open(f).read()
    names = re.findall(r'^ *FASTP_(?:LOCAL|STATIC|FUNC) (\w+)', text, re.M)
    a, *others = [read(cc, f, names) for cc in ([os.environ.get('CC', 'aarch64-linux-gnu-gcc')], ['clang', '--target=aarch64-linux-gnu'], ['clang', '--target=arm64-apple-macos'])]
    for what, b in zip(('LLVM, ELF', 'LLVM, Mach-O'), others):
        for n in names:
            if not a[0].get(n) or a[0][n] != b[0].get(n): bad += 1; print(os.path.basename(f), what, n, next((x for x in zip(a[0].get(n, []), b[0].get(n, [])) if x[0] != x[1]), 'length'))
        if a[1] != b[1]: bad += 1; print(os.path.basename(f), what, 'constants')
    words += sum(map(len, a[0].values()))
print(words, 'words,', bad, 'differences')
sys.exit(bad != 0 or not words)
