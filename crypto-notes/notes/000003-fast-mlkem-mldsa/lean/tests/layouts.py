#!/usr/bin/env python3
"""layouts.py TARGET SEAM: sizes and offsets of the structures of Gen/Text/TARGET.c, by the C parser of the proofs and by clang."""
import re, subprocess, sys, tempfile
target, seam = sys.argv[1:]
arch = 'aarch64' if target in ('neon', 'sha3', 'v2', 'apple') else 'x86_64'
head = 'typedef __SIZE_TYPE__ size_t;' + ''.join(f'typedef __{s}INT{n}_TYPE__ {s.lower()}int{n}_t;' for s in ('', 'U') for n in (8, 16, 32, 64))
text = head + 'void *memcpy(), *memset(), *memmove(); int memcmp();\n' + re.sub(r'^#include.*\n', '', open(f'Gen/Text/{target}.c').read(), flags=re.M)
clang = ['clang', f'--target={arch}-linux-gnu', '-w', '-x', 'c', '-']
ast = subprocess.run(clang + ['-fsyntax-only', '-Xclang', '-ast-dump', '-fno-color-diagnostics'], input=text, capture_output=True, text=True, check=True).stdout
uses, fields, local, name = [], [], 0, None
for l in ast.splitlines():
    if re.match(r'[|\x60]-RecordDecl .* definition', l):
        fields = []
        if m := re.search(r'(struct|union) (\w+) definition', l): name = f'{m[1]} {m[2]}'; uses.append(f'sizeof({name})')
        else: name = None
    elif m := re.match(r'[| ] [|\x60]-FieldDecl .* (\w+) \'', l):
        fields.append(m[1])
        if name: uses.append(f'offsetof({name}, {m[1]})')
    elif (m := re.match(r"[|\x60]-TypedefDecl .* (\w+) '(struct|union) (\w+)'", l)) and not name and not m[1].startswith('__'):
        uses += [f'sizeof({m[1]})'] + [f'offsetof({m[1]}, {f})' for f in fields]
    elif re.match(r'[| ] .*-RecordDecl .* definition', l): local += 1
ir = subprocess.run(clang + ['-S', '-emit-llvm', '-o', '-'], input=text + ''.join(f'size_t probe{i} = {u.replace("offsetof", "__builtin_offsetof")};\n' for i, u in enumerate(uses)),
                    capture_output=True, text=True, check=True).stdout
want = dict(re.findall(r'@(probe\d+) = .* i64 (\d+)', ir))
with tempfile.NamedTemporaryFile('w') as f:
    f.write(''.join(f'size_t fastpq_probe{i}(void) {{ return {u.replace("offsetof", "__builtin_offsetof")}; }}\n' for i, u in enumerate(uses))); f.flush()
    got = dict(l.split() for l in subprocess.run([seam, target, '--probe', f.name], stdout=subprocess.PIPE, text=True, check=True).stdout.splitlines())
bad = [u for i, u in enumerate(uses) if got.get(f'fastpq_probe{i}') != want[f'probe{i}']]
print(f'{target}: {len(uses)} sizes and offsets, {len(bad)} differ', *bad, f'({local} structures inside others or inside functions)')
sys.exit(bool(bad) or not uses)
