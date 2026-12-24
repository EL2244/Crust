"""image.py ORDERS WORK [GEN]: compares the files in GEN (moulin/binary/gen) with the binaries under the end theorems, read from the objects in WORK.
ORDERS has the lines "top MODULE" and "image THEOREM OTHERS [phase|batch|checks]" (Image.lean; one line for each theorem on entries of a binary; those of the coordinator lie in GEN-phase and GEN-batch, those of the tests of the calling program in GEN-caller).
It writes only into WORK/image. The last line is "images: equal" or "images: FAILED"."""
import glob, os, re, shutil, struct, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ORDERS, work = [x.split() for x in open(sys.argv[1]) if x.strip() and x[0] != '#'], os.path.realpath(sys.argv[2]); gen = os.path.realpath(sys.argv[3]) + '/moulin/binary/gen'
out = work + '/image'; os.makedirs(out, exist_ok=True)
L = os.environ.get('LEANROOT') or subprocess.run(['lean', '--print-prefix'], cwd=HERE, capture_output=True, text=True).stdout.strip() or sys.exit('no lean')
ASK = [w[1] for w in ORDERS if w[0] == 'top'] + [x for w in ORDERS if w[0] == 'image' for x in ((w + ['moulin'])[3], w[1], w[2])]
AT = {'moulin': gen, 'phase': gen + '-phase', 'batch': gen + '-batch', 'checks': gen + '-caller'}; PRE = {'moulin': 'moulin', 'phase': 'phase', 'batch': 'batch', 'checks': 'checks'}; MINE = sorted(set(ASK[1::3]))
# assembler, machine, property of the note (IBT, BTI)
TARGET = {t: (['llvm-mc', '-triple=' + arch + '-linux-gnu', '-filetype=obj'], machine, prop) for t, arch, machine, prop in (('x64', 'x86_64', 62, 0xc0000002), ('a64', 'aarch64', 183, 0xc0000000))}
FILES = {'image.s', 'image.bin', 'image.spec', 'image.map'}
HEAD = '''#ifndef @P_H
#define @P_H
#include <stdint.h>
#if !defined(__ELF__) || !defined(__LP64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || defined(__arm64e__) || !defined(%s)
#error "The image is for another target."
#endif

#ifndef MOULIN_IO
#define MOULIN_IO
/* Filled by the caller. The arrays passed to an entry are disjoint, and no pointer is null.
   An entry leaves the store in pub and sec. A call runs whole and alone, the public part is read between calls only, and the store is never copied; after a call that was cut the store is wiped. Pointers given to callbacks hold until these return.
   @E, starts get zero stores, later calls the same arrays unchanged, with priv and coins empty. Further rules: RULES.md.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct moulin_io {
  void *ctx;
  /* reads nothing and returns 1; it is no veto */
  int (*commit)(void *ctx, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len);
  /* these bytes turn public; the caller does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
  void (*reveal32)(void *ctx, uint32_t *p, uint64_t words);
} moulin_io;
#endif

/* Frames of the code. Owned by the caller, any content, for one call at a time. */
typedef union @p_work { uint64_t align_; uint8_t bytes[%d]; } @p_work;
#define @P_WORK_BYTES sizeof(@p_work)
/* The stack that a call uses and wipes. Callbacks and signal frames must fit into it, or wipe what they use below it. */
#define @P_STACK_BYTES %d

'''
def header(b, t, p):
    if p != 'moulin':  # the same text but for the rules of parties
        return re.sub(r', the public part .*? wiped|   make and asm .*\n', '', header(b, t, 'moulin')).replace('moulin_', p + '_').replace('MOULIN_', p.upper() + '_')
    arr = lambda n, out, k: ('' if out == 'true' else 'const ') + ('uint8_t *%s, uint64_t %s_len' % (n, n) if k == '-' else 'uint8_t %s[%s]' % (n, k))
    return HEAD.replace('@E', 'make, asm and hear get empty stores (hear: the file as msg and priv)' if 'j_hear' in b['entry'] else 'make and asm get empty stores').replace('@p', p).replace('@P', p.upper()) % ({'x64': '__x86_64__', 'a64': '__aarch64__'}[t], max(e[1] for e in b['entry'].values()), b['stack']) + ''.join('void %s_%s(const moulin_io *io, %s_work *work, %s);\n' % (
        p, n, p, ', '.join(arr(*x.split(':')) for x in e[2].split(','))) for n, e in sorted(b['entry'].items(), key=lambda x: x[1])) + '#endif\n'
def source(b, prop, p):
    t, at, names = '/* The image: these bytes and nothing else. */\n\t.text\n\t.balign 64\n\t.globl {0}_image\n{0}_image:\n'.format(p), 0, {e[0]: n for n, e in b['entry'].items()}
    for part in b['parts']:
        if at in names: t += '\t.globl {0}\n\t.type {0}, %function\n{0}:\n'.format(p + '_' + names[at])
        t += ''.join('\t.byte ' + ','.join(map(str, part[i:i + 32])) + '\n' for i in range(0, len(part), 32)); at += len(part)
    return t + ('\t.section .note.GNU-stack,"",%%progbits\n\t.section .note.gnu.property,"a"\n\t.balign 8\n\t.long 4, 16, 5\n\t.asciz "GNU"\n'
                '\t.long 0x%x, 4, 1, 0\n' % prop)
failed = []; sys.set_int_max_str_digits(0)
def fail(*a): failed.append(a); print('FAILED image:', *a, flush=True)

def proved():
    shutil.copy(HERE + '/Image.lean', out + '/Image.lean')
    env = {'PATH': L + '/bin:/usr/bin:/bin', 'LEAN_PATH': work + '/obj', 'LEAN_SYSROOT': L, 'LEAN_NUM_THREADS': '1'}
    p = subprocess.run([L + '/bin/lean', '--tstack=1000000', '--run', out + '/Image.lean'] + ASK, env=env, cwd=out, capture_output=True, text=True)
    if p.returncode or not p.stdout.endswith('\nend\n'): sys.exit('the binaries could not be read: ' + (p.stdout[-300:] + p.stderr)[-1500:] + '\nimages: FAILED')
    return p.stdout
text = open(os.environ['READ']).read() if os.environ.get('READ') else proved()  # READ: a reading made before, in place of the proved one
open(out + '/read.txt', 'w').write(text)
B = {}
for w in (x.split() for x in text.split('\n')[:-2]):
    b = B.setdefault((w[1], w[2]), {'entry': {}})
    if w[0] == 'entry':
        e = (int(w[4]), int(w[5]), w[6])
        if b['entry'].setdefault(w[3], e) != e or not re.fullmatch(r'[a-z][a-z0-9_]*', w[3]): fail(w[1], w[2], 'the entry', w[3])
    else:
        k, v = ('stack', int(w[3])) if w[0] == 'stack' else ('hooks', w[3:]) if w[0] == 'hooks' else ('parts', [(int(v) % 256 ** int(n)).to_bytes(int(n), 'little') for n, v in (x.split(':') for x in w[3].split(','))])
        if b.setdefault(k, v) != v: fail(w[1], w[2], 'two theorems name two binaries')

def elf(d):
    """machine, sections (name: type, flags, alignment, content) and symbols (name, binding, section, value)"""
    assert d[:6] == b'\x7fELF\2\1' and struct.unpack_from('<H', d, 16)[0] == 1
    at, (size, n, names) = struct.unpack_from('<Q', d, 40)[0], struct.unpack_from('<HHH', d, 58)
    raw = [struct.unpack_from('<IIQQQQIIQQ', d, at + size * i) for i in range(n)]
    body = lambda s: d[s[4]:s[4] + s[5]] if s[1] != 8 else bytes(s[5])
    name = lambda t, k: t[k:t.index(b'\0', k)].decode()
    secs = [(name(body(raw[names]), s[0]), s) for s in raw]
    syms = [(name(body(raw[s[6]]), x[0]), x[1] >> 4, secs[x[3]][0] if x[3] < n else '?', x[4])
            for _, s in secs if s[1] == 2 for x in struct.iter_unpack('<IBBHQQ', body(s))]
    assert len({k for k, _ in secs}) == n
    return struct.unpack_from('<H', d, 18)[0], {k: (s[1], s[2], s[8], body(s)) for k, s in secs}, syms

for p in MINE:
    found = {os.path.relpath(os.path.join(r, f), AT[p]) for r, ds, fs in os.walk(AT[p], onerror=sys.exit) for f in ds + fs}
    known = {x for t in TARGET for x in [t] + [t + '/' + f for f in FILES | {PRE[p] + '.h'}]}
    if found - known or any(map(os.path.islink, [HERE, os.path.dirname(HERE), AT[p]] + [AT[p] + '/' + f for f in found])): fail('links, or files of no binary:', *sorted(found - known)[:10])
if sorted(B) != [(p, t) for p in MINE for t in ('a64', 'x64')]: fail('binaries are missing')
for (p, t), b in sorted(B.items()):
    d, o, (asm, machine, prop) = '%s/%s/' % (AT[p], t), '%s/%s-%s.o' % (out, p, t), TARGET[t]
    before, b['bytes'] = len(failed), b''.join(b['parts'])
    try: src, h = open(d + 'image.s', newline='').read(), open(d + PRE[p] + '.h', newline='').read()
    except OSError as e: fail(e); continue
    if re.sub(r'(?m)^m_\w+:\n', '', src, flags=re.A) != source(b, prop, PRE[p]): fail(p, t, 'image.s is not the text of the binary')  # local labels apart
    if h != header(b, t, PRE[p]): fail(p, t, 'the header is not the text of the heads, workspace and stack')
    r = subprocess.run(asm + [d + 'image.s', '-o', o], capture_output=True, text=True)
    if r.returncode or r.stderr: fail(p, t, 'the assembler says', r.stderr[:300]); continue
    m, secs, syms = elf(open(o, 'rb').read())
    if m != machine: fail(p, t, 'another machine')
    kind, flags, align, data = secs['.text']
    if data != b['bytes']: fail(p, t, '.text differs from the binary, from byte', next((i for i, (x, y) in enumerate(zip(data, b['bytes'])) if x != y), min(len(data), len(b['bytes']))))
    if (kind, flags) != (1, 6) or align % 16 or not align: fail(p, t, 'kind or alignment of .text')
    if secs.get('.note.GNU-stack', (0, 4))[1] & 4: fail(p, t, 'the stack would be executable')
    if secs.get('.note.gnu.property', (0, 0, 0, b''))[3] != struct.pack('<III4sIIII', 4, 16, 5, b'GNU', prop, 4, 1, 0): fail(p, t, 'the note on properties')
    for k, s in secs.items():
        if s[0] in (4, 9) or not (k in ('', '.text', '.note.gnu.property', '.symtab', '.strtab', '.shstrtab') or not s[3]): fail(p, t, 'section', k)
    want = sorted([(PRE[p] + '_' + n, '.text', a) for n, (a, *_) in b['entry'].items()] + [(PRE[p] + '_image', '.text', 0)])
    if sorted((n, s, v) for n, bind, s, v in syms if bind) != want: fail(p, t, 'the global symbols are not the entries at their places')
    if open(d + 'image.bin', 'rb').read() != b['bytes']: fail(p, t, 'image.bin differs')
    spec = 'stack %d\n' % b['stack'] + ''.join('entry %s %d %d\n' % (n, *e[:2]) for n, e in sorted(b['entry'].items(), key=lambda x: x[1]))
    if open(d + 'image.spec', newline='').read() != spec + ''.join('hook %s\n' % x.replace(':', ' ') for x in ''.join(b['hooks']).split(',') if x): fail(p, t, 'image.spec differs')
    if len(failed) == before: print('image %s %s: %d bytes, %d entries, workspace %d, stack %d' % (p, t, len(data), len(b['entry']), max(e[1] for e in b['entry'].values()), b['stack']), flush=True)
print('images: FAILED' if failed else 'images: equal' + (' (draft)' if os.environ.get('READ') else ''))
sys.exit(1 if failed else 0)
