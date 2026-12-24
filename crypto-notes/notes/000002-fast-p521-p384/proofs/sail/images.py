#!/usr/bin/env python3
"""images.py: writes Transfer/Arm/Image*.lean and Transfer/X86/Image*.lean, the machine code that the theorems speak of, and the modules that check it.
An image holds the bytes that GNU binutils make of code/small/asm or that Go links, the place of each instruction of the text that
our proofs read, and the holes that a linker fills with addresses of data.  Trusted, with these tools, for: the image is the shipped code."""
import glob, os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__)); note = here + '/../..'; texts = here + '/../NistP'
kept = tempfile.TemporaryDirectory(); tmp = kept.name
A, X = 'aarch64-linux-gnu-', 'x86_64-linux-gnu-'
run = lambda *a, **k: subprocess.run(a, check=True, stdout=subprocess.PIPE, text=True, **k).stdout
little = lambda b, **k: int.from_bytes(b, 'little', **k)
label = lambda s: 'Lgo_' + re.sub(r'\W', '_', s.lower().lstrip('$').removeprefix('fastp.'))      # as in GoSmall/Asm/dump.py


def renew(file, text):
    if not os.path.exists(file) or open(file).read() != text: open(file, 'w').write(text)


def need(ok, why):
    if not ok: raise SystemExit(why)


def symbols(tool, file):
    return [(int(w[0], 16), int(w[1], 16), w[2], w[3]) for w in map(str.split, run(tool + 'nm', '-S', file).splitlines()) if len(w) == 4]


def marks(tool, file, base):
    return {w[2]: int(w[0], 16) - base for w in map(str.split, run(tool + 'nm', file).splitlines()) if len(w) == 3}


def contents(tool, file, lo, hi):
    dump = run(tool + 'objdump', '-s', f'--start-address={lo}', f'--stop-address={hi}', file)
    return bytes.fromhex(''.join(''.join(l[1:].split('  ')[0].split()[1:]) for l in dump.splitlines() if re.match(r' [0-9a-f]+ ', l)))


def quads(lines, name):
    rest = lines[lines.index(name + ':') + 1:]
    n = next((k for k, l in enumerate(rest) if not l.startswith('  .quad')), len(rest))
    return b''.join(int(l.split()[1], 16).to_bytes(8, 'little') for l in rest[:n])


def text_bytes(tool, file):
    run(tool + 'objcopy', '-O', 'binary', '-j', '.text', file, file + '.bin')
    return open(file + '.bin', 'rb').read()


def relocations(tool, obj):
    return re.findall(r'^([0-9a-f]+) (R_\w+) +(\S+)', run(tool + 'objdump', '-r', '-j', '.text', obj), re.M)


def go(arch):
    need('GO_TESTS' in os.environ or 'go1.27.5 ' in run('go', 'version'), 'another version of Go')
    if 'GO_TESTS' in os.environ: return f'{os.environ["GO_TESTS"]}/go-{arch}.test'      # linked before
    run('go', 'test', '-c', '-o', f'{tmp}/{arch}', '.', cwd=note + '/go', env=dict(os.environ, GOOS='linux', GOARCH=arch, CGO_ENABLED='0'))
    return f'{tmp}/{arch}'


def arm_link(src, out):
    """The code at 0x400000, the data from 0x500000"""
    cpp = run(A + 'cpp', '-P', '-undef', '-I' + os.path.dirname(src), f'-I{texts}/Machine/include', '-D__aarch64__', '-D__AARCH64EL__', '-D__LP64__', '-D__ELF__', src)
    run(A + 'as', '-L', '-I' + os.path.dirname(src), f'-I{texts}/Machine/include', '-march=armv9-a+sve2+sha3+sb', '-o', out + '.o', input=cpp)
    rel = relocations(A, out + '.o'); need({r[1] for r in rel} <= {'R_AARCH64_ADR_PREL_PG_HI21', 'R_AARCH64_ADD_ABS_LO12_NC'}, 'other relocations')
    open(tmp + '/a.ld', 'w').write('SECTIONS { . = 0x400000; .text : { *(.text*) } . = 0x500000; .rodata : { *(.rodata*) } /DISCARD/ : { *(*) } }')
    run(A + 'ld', '-e', '0', '-T', tmp + '/a.ld', '-o', out, out + '.o'); run(A + 'objcopy', '-O', 'binary', '-j', '.rodata', out, out + '.rodata')
    b = text_bytes(A, out)
    return [little(b[i:i + 4]) for i in range(0, len(b), 4)], sorted(int(r[0], 16) // 4 for r in rel), open(out + '.rodata', 'rb').read()


def arm(name, prog, test, text, shipped=None, binary=None):
    """The text is assembled with a mark before each instruction and block.  The words come from the shipped file, or are compared with Go's link."""
    lines = open(text).read().split('\n'); out, k, blocks, data, fresh = [], 0, 0, False, False
    for l in lines:
        if l.startswith('FASTP_RODATA'):
            if not data and out[-1].endswith(':'): out.append(f'Xpos{k}:'); k += 1      # labels at the end of code name a trap, which lies in the padding
            data, fresh, align, l = True, True, 0, '.section .rodata'
        elif l.startswith('FASTP_TEXT'): data, l = False, '.text'
        elif data and (m := re.match(r'  .p2align (\d+)', l)): fresh, align = fresh or int(m[1]) > align, max(align, int(m[1]))      # a block ends where more alignment is asked
        elif data and l.endswith(':') and (fresh or binary): out.append(f'Xblock{blocks}:'); blocks += 1; fresh = False
        elif not data and re.match(r' +([^ .]|\.inst)', l): out.append(f'Xpos{k}:'); k += 1
        out.append(re.sub(r'FASTP_ADR (?=x)', 'adr ', l) if shipped else l)      # with one space, adr itself
    open(tmp + '/a.S', 'w').write('\n'.join(out) + '\n')
    words, holes, rodata = arm_link(tmp + '/a.S', tmp + '/a'); at = marks(A, tmp + '/a', 0x400000)
    if shipped:
        mine, (words, h, d) = words, arm_link(shipped, tmp + '/b'); there = marks(A, tmp + '/b', 0x400000)
        need(len(mine) == len(words) and (h, d) == (holes, rodata) and all(x == y or x == 0xd503201f and y in (0xd503233f, 0xd50323bf) for x, y in zip(mine, words)), 'machine.S and machine_aarch64.S differ')
        need([a == at[s.replace('fastp_', 'Lm_')] for s, a in there.items() if s.startswith('fastp_run_')] == [True] * 5, 'the entries lie elsewhere')
    else:
        first = next(a for a, _, _, s in symbols(A, binary) if label(s.removesuffix('.abi0')) + ':' == next(l for l in lines if l.endswith(':')))
        b = contents(A, binary, first, first + 4 * len(words)); linked = [little(b[i:i + 4]) for i in range(0, len(b), 4)]
        need(len(linked) == len(words) and all(x == y or i in holes for i, (x, y) in enumerate(zip(words, linked))), 'Go linked other words')
        names = [l.split()[2] for l in lines if l.startswith('  FASTP_ADR')]; place = {}
        for h, s in zip(holes[::2], names, strict=True):      # a hole makes, in the same register, the one address at which the bytes of its symbol lie
            w, v = linked[h:h + 2]; page = (w >> 5 & 0x7ffff) << 2 | w >> 29 & 3
            need(w & 0x9f000000 == 0x90000000 and v & 0xffc00000 == 0x91000000 and w & 31 == words[h] & 31 == v & 31 == v >> 5 & 31, 'not adrp and add')
            a = (first + 4 * h & ~0xfff) + (page - (page >> 20 << 21) << 12) + (v >> 10 & 0xfff)
            need(place.setdefault(s, a) == a and contents(A, binary, a, a + len(quads(lines, s))) == quads(lines, s), 'other data: ' + s)
    pos = [at[f'Xpos{i}'] for i in range(k)]; pos.append(max(4 * len(words), pos[-1] + 4))
    arm_write(name, prog, b''.join(w.to_bytes(4, 'little') for w in words), pos, [(4 * h, words[h]) for h in holes], [at[f'Xblock{j}'] for j in range(blocks)], test)


def arm_write(name, prog, code, pos, refs, places, test):
    """As x86_write; refs: the first byte of a hole and its word in the example of a link; test: a module and the test of the words in it."""
    M, P, hexs = 512, 4, lambda l: '[' + ', '.join(map(hex, l)) + ']'
    code = bytearray(code); n = -(-(len(pos) - 1) // M); cut = [0] + [pos[M * j] for j in range(1, n)] + [len(code)]; body = holes = ''
    for h, _ in refs: code[h:h + 4] = bytes(4)
    for j in range(n):
        b, mine = code[cut[j]:cut[j + 1]], [r for r in refs if cut[j] <= r[0] < cut[j + 1]]; whole = len(b) // 16 * 16
        gaps = [h - e for (h, _), e in zip(mine, [cut[j]] + [h + 4 for h, _ in mine])]
        body += f'def piece{j} : List Byte × List Nat := (unpack {hexs(little(b[k:k + 16]) for k in range(0, whole, 16))} {hexs(b[whole:])}, {gaps})\n'
        holes += f'{hexs(v for _, v in mine)}, '
    L = range(-(-len(pos) // M)); names = ', '.join(f'labels{j}' for j in L); body += ''.join(f'def labels{j} : List Nat := {pos[M * j:M * j + M]}\n' for j in L)
    body += f'def object : Object := ⟨true, [{", ".join(f"piece{j}" for j in range(n))}], [{names}].flatten, {prog[1]}.data⟩\n'
    body += f'def spots : List Nat := {places}\ndef holes : List (List (BitVec 32)) := [{holes[:-2]}]\ndef linked : Choice := (fun j => .ofNat 64 (spots.getD j 0), fun j k => (holes.getD j []).getD k 0)\n'
    file = lambda f, imports, text: renew(f'{here}/Transfer/Arm/{f}.lean', ''.join(f'import {m}\n' for m in imports) + f'/-! Written by images.py. -/\nnamespace SailArm.Code.{name}\n'
        f'open Isa Isa.Core Isa.Link\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\n{text}end SailArm.Code.{name}\n')
    file('Image' + name, ['Isa.LinkHoles', prog[0]], body)
    file('Cut' + name, ['Isa.LinkFast', 'Transfer.Arm.Image' + name], f'def cut : Cut := ⟨[{", ".join(f"{prog[1]}.code.part{j}" for j in range(-(-(len(pos) - 1) // 256)))}], [{names}], 256, {M // 256}⟩\n'
         f'theorem fits : cut.Fits {prog[1]} object ∧ cut.t * cut.r = {M} := ⟨⟨by simp only [cut, List.flatten_cons, List.flatten_nil]; rfl, rfl, by decide +kernel⟩, rfl⟩\n')
    parts = [(a, min(a + P, n)) for a in range(0, n, P)]; args = f'{prog[1]} object test {M} {n}'
    for a, b in parts:
        t = f'noncomputable opaque w{a} : Worst (Part {args} {a} {b})\n'
        t += ''.join(f'theorem open{j} : partK cut object test {n} w{a}.1 {j} = true := by decide +kernel\ntheorem shut{j} : Cut.pieceOk.k cut object [] {n} linked {j} = true := by decide +kernel\n' for j in range(a, b))
        t += f'theorem part{a} : ∀ c, Part {args} {a} {b} c := w{a}.all {"(" * (b - a)}Part.nil{"".join(f".more fits open{j})" for j in range(a, b))}\n'
        file(f'Link{name}{a}', [test, 'Transfer.Arm.Cut' + name], t)
    t = f'noncomputable opaque w : Worst (Short {prog[1]} object)\ntheorem short : shortOk {prog[1]} object w.1 = true := by decide +kernel\n'
    t += f'theorem checked : Checked {args} := ⟨rfl, by decide +kernel, by decide +kernel, fun c => {"(" * len(parts)}{"".join((f".join (part{a} c))" if a else "part0 c)") for a, _ in parts)}, w.all (.of short)⟩\n'
    t += f'theorem placed : Placed {prog[1]} (object.link linked) 0 := ⟨rfl, (Resolved.ofPieces (m := {M}) (n := {n}) ({"".join(f"Nat.forall_lt_succ_left.2 ⟨shut fits shut{j}, " for j in range(n))}fun _ h => absurd h (Nat.not_lt_zero _){"⟩" * n}) checked.len fun _ => rfl).2, by decide⟩\n'
    t += f'theorem marked (c) : Marked {prog[1]} (object.link c) := checked.marked c\n'
    file('Link' + name, [f'Transfer.Arm.Link{name}{a}' for a, _ in parts], t)
    print(f'Arm/Image{name}: {len(pos) - 1} instructions, {len(code) // 4} words, {len(refs)} holes, {len(parts)} modules')


def x86_write(name, prog, code, pos, refs, places):
    """refs: the first byte of a hole, its block, its value if the block lay at the first byte of code; places: where the blocks lie in the example of a link.
    Writes the object in pieces of M instructions, and modules that check P pieces each."""
    M, P, hexs = 512, 4, lambda l: '[' + ', '.join(map(hex, l)) + ']'
    code = bytearray(code); need(len({h for h, _, _ in refs}) == len(refs), name + ': holes')
    for h, _, _ in refs: code[h:h + 4] = bytes(4)
    n = -(-(len(pos) - 1) // M); cut = [0] + [pos[M * j] for j in range(1, n)] + [len(code)]; body = holes = ''
    for j in range(n):
        b, mine = code[cut[j]:cut[j + 1]], [r for r in refs if cut[j] <= r[0] < cut[j + 1]]; whole = len(b) // 16 * 16
        gaps = [h - e for (h, _, _), e in zip(mine, [cut[j]] + [h + 4 for h, _, _ in mine])]
        body += f'def piece{j} : List Byte × List Nat := (unpack {hexs(little(b[k:k + 16]) for k in range(0, whole, 16))} {hexs(b[whole:])}, {gaps})\n'
        holes += f'{hexs((v + places[k]) % 2 ** 32 for _, k, v in mine)}, '
    L = range(-(-len(pos) // M)); names = ', '.join(f'labels{j}' for j in L); body += ''.join(f'def labels{j} : List Nat := {pos[M * j:M * j + M]}\n' for j in L)
    whole = f'def object : Object := ⟨false, [{", ".join(f"piece{j}" for j in range(n))}], [{names}].flatten, {prog[1]}.data⟩\n'
    body += f'def spots : List Nat := {places}\ndef holes : List (List (BitVec 32)) := [{holes[:-2]}]\ndef linked : Choice := (fun j => .ofNat 64 (spots.getD j 0), fun j k => (holes.getD j []).getD k 0)\n'
    file = lambda f, imports, text: renew(f'{here}/Transfer/X86/{f}.lean', ''.join(f'import {m}\n' for m in imports) + f'/-! Written by images.py. -/\nnamespace SailX86.{name}\n'
        f'open Isa Isa.Core Isa.Link\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\n{text}end SailX86.{name}\n')
    file('Image' + name, ['Isa.LinkHoles'], body)
    file('Cut' + name, ['Isa.LinkFast', prog[0], 'Transfer.X86.Image' + name], whole + f'def cut : Cut := ⟨[{", ".join(f"{prog[1]}.code.part{j}" for j in range(-(-(len(pos) - 1) // 256)))}], [{names}], 256, {M // 256}⟩\n'
         f'theorem fits : cut.Fits {prog[1]} object ∧ cut.t * cut.r = {M} := ⟨⟨by simp only [cut, List.flatten_cons, List.flatten_nil]; rfl, rfl, by decide +kernel⟩, rfl⟩\n')
    parts = [(a, min(a + P, n)) for a in range(0, n, P)]; args = lambda a: f'{prog[1]} object masks{a} {M} {n}'
    for a, b in parts:
        t = f'def masks{a} : Masks := masks% [{", ".join(f"({M * j}, piece{j}.1.drop {pos[M * j] - cut[j]}, labels{j} ++ {pos[M * j + M:M * j + M + 1]})" for j in range(a, b))}]\nnoncomputable opaque w{a} : Worst (Part {args(a)} {a} {b})\n'
        t += ''.join(f'theorem open{j} : partK cut object masks{a} {n} w{a}.1 {j} = true := by decide +kernel\ntheorem shut{j} : Cut.pieceOk.k cut object masked {n} linked {j} = true := by decide +kernel\n' for j in range(a, b))
        t += f'theorem part{a} : ∀ c, Part {args(a)} {a} {b} c := w{a}.all {"(" * (b - a)}Part.nil{"".join(f".more fits open{j})" for j in range(a, b))}\n'
        file(f'Link{name}{a}', ['Transfer.X86.Check', 'Transfer.X86.Cut' + name], t)
    t = f'noncomputable opaque w : Worst (Short {prog[1]} object)\ntheorem short : shortOk {prog[1]} object w.1 = true := by decide +kernel\n'
    file(f'Link{name}Size', ['Transfer.X86.Check', 'Transfer.X86.Cut' + name], t + f'theorem size : {prog[1]}.code.length ≤ {M} * {n} ∧ object.labels.length = {prog[1]}.code.length + 1 := by decide +kernel\n')
    t = f'def masks : Masks := {" ++ ".join(f"masks{a}" for a, _ in parts)}\n'
    t += f'theorem checked : Checked {prog[1]} object masks {M} {n} := ⟨rfl, size.1, size.2, fun c => {"(" * len(parts)}{"".join((f".join (part{a} c))" if a else "part0 c)") for a, _ in parts)}, w.all (.of short)⟩\n'
    t += f'theorem resolved : Resolved {prog[1]} (object.link linked) masked 0 := (Resolved.ofPieces (m := {M}) (n := {n}) ({"".join(f"Nat.forall_lt_succ_left.2 ⟨shut fits shut{j}, " for j in range(n))}fun _ h => absurd h (Nat.not_lt_zero _){"⟩" * n}) checked.len fun h => absurd h (by decide)).2\n'
    file('Link' + name, [f'Transfer.X86.Link{name}{a}' for a in ['Size'] + [a for a, _ in parts]], t)
    print(f'X86/Image{name}: {len(pos) - 1} instructions, {len(refs)} holes, {len(parts)} modules')


def x86_small():
    """The shipped file, linked at 0x10000 with its data from 0x110000; the text of the proofs, with a mark before each instruction and block, must give the same bytes.  The trap that ends the text has no byte."""
    text = re.sub(r'FASTP_LOCAL (\w+)', r'.p2align 5\n\1:\n  endbr64', open(texts + '/Small/X86/machine.S').read()); out, k, blocks, data, fresh = [], 0, 0, False, False
    text, last = text.split('FASTP_TEXT last_part\n'); need(last.split() == ['int3'], 'machine.S ends otherwise')
    for l in text.split('\n')[2:]:
        t = l.strip()
        if t.startswith('FASTP_RODATA'): data, l = True, '.section .rodata'
        elif t.startswith('FASTP_TEXT'): data, l = False, '.text'
        elif t.startswith('FASTP_'): continue
        elif data and t.startswith('.p2align'): fresh = True
        elif data and t.endswith(':') and fresh: out.append(f'block_{blocks}:'); blocks += 1; fresh = False
        elif not data and t and not t.startswith('.') and not t.endswith(':'): out.append(f'mark_{k}:'); k += 1
        out.append(l)
    open(tmp + '/m.s', 'w').write('\n'.join(out) + '\n')
    open(tmp + '/l.ld', 'w').write('SECTIONS { . = 0x10000; .text : { *(.text) } . = 0x110000; .rodata : { *(.rodata) } /DISCARD/ : { *(*) } }'); asm = note + '/code/small/asm'
    for src, o in ((asm + '/machine_x86_64.S', 'a'), (tmp + '/m.s', 'b')):
        run(X + 'gcc', '-c', '-I', asm, '-o', f'{tmp}/{o}.o', src); run(X + 'ld', '-T', tmp + '/l.ld', '-e', '0', '-o', f'{tmp}/{o}', f'{tmp}/{o}.o')
        for s in ('text', 'rodata'): run(X + 'objcopy', '-O', 'binary', '-j', '.' + s, f'{tmp}/{o}', f'{tmp}/{o}.{s}')
    for s in ('text', 'rodata'): need(open(f'{tmp}/a.{s}', 'rb').read() == open(f'{tmp}/b.{s}', 'rb').read(), 'machine.S and machine_x86_64.S differ')
    text_bytes(X, tmp + '/a.o'); need(f"'{' '.join(run('cksum', tmp + '/a.o.bin').split()[:2])}'" in open(asm + '/../Makefile').read(), 'not the bytes of make check-bytes')
    at = marks(X, tmp + '/b', 0x10000); code = open(tmp + '/a.text', 'rb').read(); place = [at[f'block_{j}'] for j in range(blocks)]; refs = []
    for l in run(X + 'objdump', '-r', '-j', '.text', tmp + '/a.o').splitlines():
        if re.match(r'[0-9a-f]{16} ', l):
            need(l.split()[1] == 'R_X86_64_PC32' and '.rodata' in l, l); h = int(l.split()[0], 16); v = little(code[h:h + 4], signed=True)
            refs.append((h, 0, v - place[0]))
    pos = [at[f'mark_{i}'] for i in range(k)] + [len(code), len(code) + 1]; entries = [s for s in marks(X, tmp + '/a', 0x10000).items() if s[0].startswith('fastp_run_')]
    need(entries and all(a == at[s.replace('fastp_run_', 'fastprun_')] and a in pos for s, a in entries), 'the entries lie elsewhere')
    x86_write('Small', ('NistP.Small.X86.Program.Code', 'NistP.Small.X86.machine'), code, pos, sorted(refs), place)


def x86_go(name, prog, text, binary):
    """The k-th instruction of a function of the text is the k-th of that function in Go's link."""
    S = symbols(X, binary); lines = open(text).read().split('\n'); cut = next(i for i, l in enumerate(lines) if l.startswith('FASTP_RODATA'))
    fn = {label(n[:-5]) if n.endswith('.abi0') else label(n) + '_local': (a, z) for a, z, t, n in S if t in 'tT' and (re.fullmatch(r'fastp\..*\.abi0', n) or '.' not in n)}
    rows = lambda lo, hi: [(int(m[1], 16), bytes.fromhex(m[2]), m[3]) for m in re.finditer(r'^ *([0-9a-f]+):\t([0-9a-f ]+)\t(.*)$',
        run(X + 'objdump', '-dz', '--insn-width=16', f'--start-address={lo}', f'--stop-address={hi}', binary), re.M)]
    units = []
    for l in lines[:cut]:
        if l.endswith(':') and l[:-1] in fn: units.append((fn[l[:-1]], []))
        elif l.startswith('  '): units[-1][1].append(l)
    need(units == sorted(units), 'another order'); base = units[0][0][0]; end = sum(units[-1][0])
    pairs = [p for (a, z), ls in units for p in zip(rows(a, a + z), ls, strict=True)]
    blocks = [l[:-1] for l in lines[cut:] if l.endswith(':')]; place = {label(n): (a, z, t) for a, z, t, n in S if t in 'rRdDbB'}; refs = []
    for n in blocks:
        a, z, t = place[n]; need(z == len(quads(lines, n)) and t in 'rR' and contents(X, binary, a, a + z) == quads(lines, n), 'other data: ' + n)
    for (a, b, shown), l in pairs:
        if m := re.search(r'(Lgo_\w+)\+(\d+)\(%rip\)', l):
            after, to = a + len(b), int(re.search(r'# ([0-9a-f]+)', shown)[1], 16)
            need(place[m[1]][0] + int(m[2]) == to and abs(place[m[1]][0] - base) < 2 ** 30, 'another address: ' + l)
            refs.append((a - base + b.index(((to - after) % 2 ** 32).to_bytes(4, 'little')), blocks.index(m[1]), (int(m[2]) - (after - base)) % 2 ** 32))
    x86_write(name, prog, contents(X, binary, base, end), [a - base for (a, _, _), _ in pairs] + [end - base], refs, [2 ** 20 + 2 ** 12 * j for j in range(len(blocks))])


want = lambda n: len(sys.argv) < 2 or n in sys.argv
if want('ArmSmall'): arm('Small', ('NistP.Small.A64.Only.Text', 'NistP.Small.A64.machine'), 'Transfer.Arm.TestSmall', texts + '/Small/A64/machine.S', shipped=note + '/code/small/asm/machine_aarch64.S')
if want('ArmGo'): arm('Go', ('NistP.GoSmall.Asm.NeonCode', 'NistP.GoSmall.Asm.neon'), 'Transfer.Arm.TestGo', texts + '/GoSmall/Asm/neon.S', binary=go('arm64'))
if want('X86Small'): x86_small()
if want('X86Go'):
    amd64 = go('amd64')
    x86_go('GoIfma', ('NistP.GoSmall.Asm.IfmaCode', 'NistP.GoSmall.Asm.ifma'), texts + '/GoSmall/Asm/ifma.S', amd64)
    x86_go('GoAvx', ('NistP.GoSmall.Asm.Avx2Code', 'NistP.GoSmall.Asm.avx2'), texts + '/GoSmall/Asm/avx2.S', amd64)
