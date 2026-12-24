#!/usr/bin/env python3
"""listing.py FOLDER SOURCE.c [OUT.s]: the binary in FOLDER as assembly, with the lines of the printed C as comments.
LLVM disassembles the bytes; image.map, which the compiler writes, gives the places of statements and the names of addresses.
It fails unless each procedure shows the lines of its function in SOURCE.c, all and in order, and the GNU assembler turns the text into
image.bin again. Places and names are taken from the map unchecked.
It needs llvm-mc, llvm-objdump, and as and objcopy of GNU binutils for the target."""
import collections, re, subprocess, sys, tempfile
folder, source = sys.argv[1:3]; bytes_ = open(folder + '/image.s').read(); arm = '0xc0000000' in bytes_  # the property BTI
triple, rem = ('aarch64-linux-gnu', '//') if arm else ('x86_64-linux-gnu', '#')
image = open(folder + '/image.bin', 'rb').read(); work = tempfile.TemporaryDirectory(); W = work.name
def run(*a):
    r = subprocess.run(a, capture_output=True, text=True)
    if r.returncode or r.stderr: sys.exit('FAILED listing: %s says %s' % (a[0], r.stderr[:600]))
    return r.stdout

# ---- the map; the parts have the labels of image.s, in order
labels = re.findall(r'(?m)^(\w+):$', bytes_)[1:]
C = {m[1]: m[0].split('\n') for m in re.finditer(r'(?ms)^static [^\n(]*?\b(?:p|prog|mldsa)_(\w+?)(?:_body)?\(.*?^}$', open(source).read())}
parts, lines, text_of, notes = [], collections.defaultdict(list), collections.defaultdict(list), {}
for w in (l.split('\t') for l in open(folder + '/image.map').read().split('\n')[:-1]):
    if w[0] in ('table', 'code') and len(parts) == len(labels): sys.exit('FAILED listing: the map is for another binary')
    if w[0] in ('table', 'code'): parts.append((labels[len(parts)], w[0], *map(int, w[1:])))
    elif len(w) == 2: notes[int(w[0])] = w[1]
    else: lines[int(w[0])].append((int(w[1]), *w[2:])); text_of[parts[-1][0], w[2]].append(w[3])
if len(parts) != len(labels) or any(p[1] == 'code' and p[0][2:] in C and (p[0], '') not in text_of for p in parts): sys.exit('FAILED listing: the map is for another binary')
start = {p[2]: p[0] for p in parts}
def symbol(a):
    b = max(x for x in start if x <= a); return start[b] + ('+%d' % (a - b)) * (a > b)

# ---- each procedure shows the lines of its function in the C, all and in order, and so does each inlined one, as often as it occurs
silent = re.compile(r'}|\(void\)io; .*|uint\d+_t \w+\[\d+\] = \{0\};|.* = work->.*').fullmatch
for (part, inlined), said in text_of.items():
    f = inlined or part[2:]
    if f not in C and said[0].startswith('calls the callback'): continue
    want, got = ([l.strip() for l in x if not silent(l.strip())] for x in (C.get(f, []), said))
    if inlined: want = want[1:] * max(1, len(got) // max(1, len(want) - 1))
    elif want and want[0].endswith(got[0][len(f):] + ' {'): want[0] = got[0]
    if got != want: sys.exit('FAILED listing: the map of %s differs from the C at the line "%s"' % (f, next((x for x, y in zip(got, want) if x != y), 'last')))

# ---- the instructions
ends = [p[2] for p in parts[1:]] + [len(image)]
row = lambda b: '.inst ' + ','.join(str(int.from_bytes(b[i:i + 4], 'little')) for i in range(0, len(b), 4)) if arm else '.byte ' + ','.join(map(str, b))
open(W + '/image.s', 'w').write(''.join('%s: %s\n' % (p[0], row(image[p[2]:e])) for p, e in zip(parts, ends)))
run('llvm-mc', '-triple=' + triple, '-filetype=obj', W + '/image.s', '-o', W + '/image.o')
text = run('llvm-objdump', '-d', '-z', '--no-print-imm-hex', *(['--mattr=+bti'] if arm else ['-M', 'intel']), W + '/image.o')
code = {int(m[1], 16): re.sub(r'\s+', ' ', m[2]) for m in re.finditer(r'(?m)^ *([0-9a-f]+):[ 0-9a-f]+\s*\t(.*)$', text)}
inside = sorted(a for a in code if any(p[1] == 'code' and p[2] <= a < p[3] for p in parts)); local = set()
for a, e in zip(inside, inside[1:] + [len(image)]):
    t, b = code[a], image[a:e]
    if m := re.fullmatch(r'(j\w+|b|b\.\w+) 0x(\w+) <.*', t): local.add(int(m[2], 16)); t = '%s .L%d' % (m[1], int(m[2], 16))
    elif m := re.fullmatch(r'(call|bl|adr \w+,) 0x(\w+) <.*', t): t = m[1] + ' ' + symbol(int(m[2], 16))
    elif m := re.fullmatch(r'(.*\[rip) . \d+\] # 0x(\w+) <.*', t): t = '%s + %s]' % (m[1], symbol(int(m[2], 16)))
    t = re.sub(' *(//|#) .*', '', t)
    if not re.match('[a-z]', t): sys.exit('FAILED listing: no instruction at %d' % a)
    if not arm:  # where x86-64 has two encodings, the text names the one in the binary
        rex, op, rm = (b[0], b[1], b[2:3]) if b[0] >> 4 == 4 else (0, b[0], b[1:2])
        if op in b'\x03\x0b\x23\x2b\x33\x3b\x8b' and rm >= b'\xc0' or op == 0x81 and not rex & 1 and not rm[0] & 7: t = '{load} ' + t
        if op == 0xc1 and t.endswith(', 1'): t = t[:-1] + 'offset one'
    if t.endswith('lsl #12') and notes.get(e, '')[:1] == '&': notes.pop(a, 0)  # the first half of an address
    code[a] = t

# ---- the text
out = ['%s %s' % (rem, l) for l in """The binary image.bin as assembly, written by listing.py. Comments give the lines of the printed C where their code starts, and in
brackets the registers or values that variables have there. "f:" marks a line of the inlined procedure f, and f.x a variable of its
caller f. After each instruction stand its offset and what it addresses: x+n is byte n of x, &x the address of x, =n a constant,
"scratch" 16 bytes without a name in the C, "zeros" the clearing of local arrays.
{0} points to the frame of the procedure in the workspace. Its first word is io, the table of callbacks, and the parameters follow
(work is the workspace itself and has no word). A call puts its arguments at the start of the next frame, and the result comes back
in {1}. The callback reveal takes an address p, a length len and the size word of an element; the others take two addresses and lengths.
The entries come last: they save registers, call the body, and clear workspace, registers and stack.""".format(*(('x28', 'x0') if arm else ('r15', 'rax'))).split('\n')]
out += ['\t.arch armv8.5-a'] if arm else [rem + ' {load} and "offset one" select one of two encodings of the same instruction.', '\t.intel_syntax noprefix']
out.append('\t.text')
for (name, kind, a, *x), e in zip(parts, ends):
    out += ['', '\t.globl ' + name] if name[:2] != 'm_' else ['']
    if kind == 'table':
        (w, n), per = x, 4 if x[0] == 8 else 8; v = [int.from_bytes(image[a + w * i:a + w * i + w], 'little') for i in range(n)]; end = a + w * n
        out += [name + ':'] + ['\t.%dbyte %s' % (w, ', '.join(('0x%016x' if w == 8 else '%d') % k for k in v[i:i + per])) for i in range(0, n, per)]
    else:
        end = x[0]; here = [k for k in inside if a <= k < end]
        for k in here + [end]:
            said = lines.pop(k, [])
            if k == a: out += ['%s %s' % (rem, y) for l in said[:1] for y in l[2:]] + [name + ':']
            if k in local: out.append('.L%d:' % k)
            out += ['\t%s %s%s%s%s' % (rem, '  ' * depth, f + ': ' * bool(f), t, '   [%s]' % at * bool(at)) for depth, f, t, at in said[k == a:]]
            if k < end: out.append(('\t%-44s %s %d %s' % (code[k], rem, k, notes.pop(k, ''))).rstrip())
    if end < e: out.append('\t.fill %d, 1, %d' % (e - end, image[end]))
out = '\n'.join(out + ['\t.set one, 1'] * (not arm)).replace('.1byte', '.byte') + '\n'
if lines or notes: sys.exit('FAILED listing: the map names places between instructions')

# ---- and back
open(W + '/back.s', 'w').write(out); run(triple + '-as', W + '/back.s', '-o', W + '/back.o')
run(triple + '-objcopy', '-O', 'binary', '-j', '.text', W + '/back.o', W + '/back.bin')
if open(W + '/back.bin', 'rb').read() != image: sys.exit('FAILED listing: the text does not assemble to image.bin')
(open(sys.argv[3], 'w') if sys.argv[3:] else sys.stdout).write(out)
