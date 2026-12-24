#!/usr/bin/env python3
"""run.py --gen DIR --scen DIR --calls DIR --work DIR [--image DIR] [--builds a,b] [--methods a,b] [--only PREFIX,..] [--runs N] [--define X] [-j N]
Builds the printed code in several ways on x86-64 and examines the calls of the scenarios. One line for each build, scenario and method.
Methods: static, asm (traces), shadow (taint), residue, halves. --calls holds calls.h; --image adds the build image, a binary for x86-64."""
import argparse, glob, hashlib, os, re, shutil, subprocess as sp, sys
from concurrent.futures import ThreadPoolExecutor
D = os.path.dirname(os.path.abspath(__file__))
if shutil.which('rustc'): os.environ['RUSTUP_TOOLCHAIN'] = sp.run(['rustc', '--print', 'sysroot'], cwd=D, capture_output=True, text=True).stdout.strip()      # as machine/rust-toolchain.toml names it
p = argparse.ArgumentParser()
for x in ('gen', 'scen', 'calls', 'work'): p.add_argument('--' + x, required=True)
for x in ('image', 'builds', 'only', 'define'): p.add_argument('--' + x, default='')
p.add_argument('--methods', default='static,asm,shadow,residue'); p.add_argument('--runs', type=int, default=4)
p.add_argument('--resume', action='store_true'); p.add_argument('-j', type=int, default=1); p.add_argument('--limit', type=int, default=3000)
a = p.parse_args(); G = os.path.abspath(a.gen); methods = a.methods.split(','); halves = methods == ['halves']      # with CT_HALVES set: asm under another name
if halves: methods = ['asm']
C = {f'{cc}{o}{v}': (cc, [o] + (['-march=x86-64' + v] if v else [])) for cc in ('gcc', 'clang') for o in ('-O1', '-O2', '-O3', '-Os') for v in ('', '-v3')}
R = {f'rust-O{o}{v}': ('rustc', ['-C', f'opt-level={o}'] + (['-C', 'target-cpu=x86-64' + v] if v else [])) for o in ('1', '2', '3', 's') for v in ('', '-v3')}
CALLER = {'caller-gcc': ('gcc', ['-O2', '-ffreestanding', '-fstack-clash-protection', '-fPIC']), 'caller-rust': ('rustc', ['-C', 'opt-level=2', '-C', 'llvm-args=-x86-cmov-converter=false'])}      # without the last flag a share decides a branch in j_key4
ALL = {**CALLER, **C, **R, **({'image': ('gcc', [])} if a.image else {})}
entries = re.findall(r'(?m)^void prog_(\w+)\(const prog_io', open(G + '/c/prog.h').read())
scen = [s for s in sorted(glob.glob(os.path.abspath(a.scen) + '/*.sc')) if not a.only or any(os.path.basename(s).startswith(o) for o in a.only.split(','))]
def sh(cmd, cwd, ok=(0,), limit=600):
    """With --resume each finished command is kept, so that a run that was cut goes on where it stood."""
    if not a.resume: return run(cmd, cwd, ok, limit)
    f = cwd + '/.done/' + hashlib.sha256(repr(cmd).encode()).hexdigest()[:24]
    if not os.path.exists(f): out = run(cmd, cwd, ok, limit); os.makedirs(cwd + '/.done', exist_ok=True); open(f + '.t', 'w').write(out); os.rename(f + '.t', f)
    return open(f).read()
def run(cmd, cwd, ok, limit):
    r = sp.run(['timeout', '-k', '5', str(limit)] + cmd, cwd=cwd, capture_output=True, text=True)
    if ok and r.returncode not in ok: raise RuntimeError(' '.join(cmd)[:200] + '\n' + (r.stdout + r.stderr)[-1500:])
    return r.stdout + r.stderr
os.makedirs(a.work, exist_ok=True); W = os.path.abspath(a.work)
E = ['-DENTRIES=' + ' '.join(f'X({e})' for e in entries)]; DEF = ['-D' + a.define] if a.define else []
ALLOWED = re.compile(r'memcpy|memmove|memset|__stack_chk_fail|_GLOBAL_OFFSET_TABLE_|_Unwind_Resume|rust_eh_personality|_R\w*4core\w*(panic\w*|_fail|_failed)')      # all other calls out are refused
def text(o, w):
    """The instructions of an object, without padding and addresses."""
    cut = lambda l: re.sub(r'#.*?(\t|$)|\b[0-9a-f]+ <[^>]*>|\b[0-9a-f]+: (?=R_)|\.L\w+|[-+]0x[0-9a-f]+$|\.rodata\S*|(?<=GOTPCREL)X|REX_', '', l.split('\t', 1)[1]).split()
    return [cut(l) for l in sh(['objdump', '-d', '-r', '-w', '--no-show-raw-insn', o], w).split('\n') if re.match(r'^\s*[0-9a-f]+:\t', l) and not re.search(r'\bnop[wl]?\b|xchg   %ax,%ax|int3', l)]
def independent(w):
    """Each instruction that llvm-mca marks as load or store has an event, or an address that the control flow fixes."""
    sys.path.insert(0, D); import x86
    seen = sorted({' '.join(l.split('#')[0].split()) for l in open(w + '/p.s') if re.match(r'^\t[a-z]', l)})
    body = [s for s in seen if not re.match(r'^(j|call|ret|notrack|bnd|endbr)', s)]
    open(w + '/mca.s', 'w').write('\n'.join(re.sub(r'[.\w$]+@GOTPCREL|\.L[\w.$]+|_[A-Za-z][\w.$]*', 'x', s) for s in body) + '\n')
    out = sh(['llvm-mca', '-mcpu=skylake-avx512', '--instruction-tables', '--instruction-info', '--resource-pressure=0', 'mca.s'], w)
    rows = out.split('Instructions:\n', 1)[1].split('\n')[:len(body)]; miss = []
    for s, r in zip(body, rows):
        if '*' not in r[21:35]: continue
        pre, m, ops = x86.parse(s); ev = x86.events(pre, m, ops)
        fixed = m.startswith(('push', 'pop', 'leave', 'ud2', 'nop')) or any(x86.mem(o) and (x86.mem(o)[0] == 'fs' or (x86.mem(o)[2] in ('rip', 'rsp', None) and not x86.mem(o)[3])) for o in ops)
        if not fixed and not any(e[0] == 'addr' or (e[0] == 'reg' and e[1] in ('rdi', 'rsi')) or e[0] == 'vec' for e in ev): miss.append(s)
    return miss
def name(site, w, f='/sites'):
    if site >> 16 == 15: return 'call out ' + ['', 'commit', 'reply', 'reveal', 'memcpy', 'memset', 'memcmp'][site & 15]
    for l in open(w + f):
        if l.startswith(f'{site}\t'): return ' '.join(l.split('\t')[1:]).strip()
    return str(site)
def report(out, w):
    last = out.strip().split('\n')[-1]; m = re.search(r'^first (\d+)', out, re.M)
    if not last.startswith('LEAK'): return last
    kinds = sorted({k for l in re.findall(r'^differs.*:(.*)$', out, re.M) for k in l.split()})
    more = [name(int(x), w) for x in re.findall(r'^site (\d+)', out, re.M)]; n = re.search(r'^sites (\d+)', out, re.M)
    return 'LEAK ' + ','.join(kinds) + (f'; first at {name(int(m.group(1)), w)}' if m else '') + \
        (f'; {n.group(1)} sites: ' + ' | '.join(list(dict.fromkeys(more))[:4]) if n and int(n.group(1)) < 40 else '')
def build(b):
    cc, fl = ALL[b]; w = f'{W}/{b}'; os.makedirs(w, exist_ok=True); rows = []
    def put(s, m, r): rows.append(r); print(f'{b:22} {s:14} {"halves" if halves else m:7} {r}', flush=True)
    link = lambda out, o, ad, *x: sh(['gcc', '-static', '-no-pie', 'runner.o', 'event.o', *ad, o, *x, '-o', out], w)
    base = lambda s: os.path.basename(s)[:-3]
    try:
        sh(['gcc', '-O2', '-I' + os.path.abspath(a.calls), '-c', D + '/runner.c', '-o', 'runner.o'], w); sh(['gcc', '-O2', '-mgeneral-regs-only', '-c', D + '/event.c', '-o', 'event.o'], w)
        if cc == 'rustc':
            lib = glob.glob(sh(['rustc', '--print', 'sysroot'], w).strip() + '/lib/rustlib/x86_64-unknown-linux-gnu/lib')[0]
            alone = ['-C', 'panic=abort', '-C', 'relocation-model=static']; fl = fl + ['--edition', '2021', '-C', 'codegen-units=1', '-C', 'debuginfo=1', '--cap-lints', 'allow'] + alone * (b not in CALLER)
            cfg = ['--cfg', a.define.lower().replace('=', '="') + '"'] if a.define else []
            for e in ('asm=p.s', 'obj=p.o,link=libprog.rlib'):      # apart: in one run the two can differ
                sh(['rustc', *fl, *cfg, '--crate-type', 'rlib', '--crate-name', 'prog', '--emit', e, G + '/rust/src/lib.rs'], w, limit=1800)
            open(w + '/adapt.rs', 'w').write(open(D + '/adapt.rs').read().replace('entries!(ENTRIES)', 'entries!(' + ' '.join(f'"{e}" {e}' + '_' * (f'pub fn {e}_(' in open(G + '/rust/src/lib.rs').read()) for e in entries) + ')'))
            sh(['rustc', *fl, *alone, '--crate-type', 'rlib', '--extern', 'prog=libprog.rlib', '--emit', 'obj=adapt.o', 'adapt.rs'], w)
            ad, tail, asm = ['adapt.o'], glob.glob(lib + '/libcore-*.rlib') + glob.glob(lib + '/libcompiler_builtins-*.rlib'), 'clang'
            t = re.sub(r'(?m)^\t\.(ident|att_syntax).*$', '', re.sub(r'\.prefalign\s+(\d+).*', r'.p2align \1', open(w + '/p.s').read())); open(w + '/p.s', 'w').write(t)
        elif b == 'image':      # the binary under the names of the printed header
            os.makedirs(w + '/h', exist_ok=True); I = os.path.abspath(a.image)
            for x, y in (('moulin.h', 'h/prog.h'), ('image.s', 'image.s')): open(f'{w}/{y}', 'w').write(open(f'{I}/{x}').read().replace('moulin_', 'prog_').replace('MOULIN_', 'PROG_'))
            sh(['as', 'image.s', '-o', 'p.o'], w); open(w + '/p.s', 'w').write(sh(['python3', D + '/text.py', 'p.o'], w))
            own = ' '.join(f'X({l.split()[1]})' for l in open(I + '/image.spec') if l.startswith('entry'))
            sh(['gcc', '-O2', '-DENTRIES=' + own, '-Ih', '-I' + D, '-c', D + '/adapt.c', '-o', 'adapt.o'], w); ad, tail, asm = ['adapt.o'], [], cc
        else:
            fl = fl + DEF + ['-std=c99', '-g1' if cc == 'gcc' else '-gline-tables-only']
            sh([cc, *fl, '-S', G + '/c/prog.c', '-o', 'p.s'], w, limit=1800); sh([cc, *fl, '-c', G + '/c/prog.c', '-o', 'p.o'], w, limit=1800)
            sh(['gcc', '-O2', *E, '-I' + G + '/c', '-I' + D, '-c', D + '/adapt.c', '-o', 'adapt.o'], w); ad, tail, asm = ['adapt.o'], [], cc
        notes = [x for x in sh(['python3', D + '/rewrite.py', 'fast', 'p.s', 'fast.s', 'sites'], w).strip().split('\n') if x]
        notes = [x.split(':')[0] if x.startswith('outside') else x for x in notes]
        if 'static' in methods:
            sh([asm, '-c', 'p.s', '-o', 'again.o'], w); x, y = text('again.o', w), text('p.o', w)
            if b == 'image': x, y = ([l[:1] if '%rip' in l[-1] or 'R_X86' in ' '.join(l) else [s.replace('$0x1,', '$1,') for s in l] for l in t] for t in (x, y)); y = y[len(y) - len(x):]      # the tables come first
            same = x == y; miss = independent(w)
            out = [x for x in sh(['nm', '-u', 'p.o'], w).split() if x != 'U' and not ALLOWED.fullmatch(x)]
            put('-', 'static', (f'LEAK calls out: {out}; ' if out else '') + ('' if same else 'DIFFERENT object and assembly; ') + (f'MISSED {miss[:3]}; ' if miss else '') + ('; '.join(notes) or 'nothing to note'))
        if 'asm' in methods:
            sh(['python3', D + '/rewrite.py', 'call', 'p.s', 'call.s', 'sites'], w)
            for k in ('fast', 'call'): sh([asm, '-c', k + '.s', '-o', k + '.o'], w); link('run.' + k, k + '.o', ad, *tail)
            for s in scen:
                o = sh(['./run.fast', s, 'trace', str(a.runs)], w, (0, 1), a.limit)
                put(base(s), 'asm', report(sh(['./run.call', s, 'places', str(a.runs)], w, (0, 1), a.limit) if 'LEAK' in o else o, w))
        if 'shadow' in methods:
            sh(['python3', D + '/rewrite.py', 'taint', 'p.s', 'shadow.s', 'sites.t'], w); sh([asm, '-c', 'shadow.s', '-o', 'shadow.o'], w)
            sh(['gcc', '-O2', '-DCT_SHADOW', '-I' + os.path.abspath(a.calls), '-static', '-no-pie', D + '/runner.c', D + '/shadow.c', 'event.o', *ad, 'shadow.o', *tail, '-o', 'run.shadow'], w)
            open(w + '/cover', 'a' if a.resume else 'w').close()
            for s in scen:
                o = sh(['./run.shadow', s, 'taint'], w, None, a.limit).strip().split('\n')
                put(base(s), 'shadow', 'clean' if o == ['taint done 0'] else 'LEAK ' + ' | '.join(name(int(x[5:]), w, '/sites.t') if x.startswith('site ') else x for x in o[:4] + o[4:][-1:]))
            ran = set(open(w + '/cover').read().split()); blocks = [l.split('\t') for l in open(w + '/sites.t') if l.endswith('\tblock\n')]
            idle = [x for x in blocks if x[0] not in ran]; open(w + '/idle', 'w').write(''.join('\t'.join(x) for x in idle))
            cold = [l for l in open(w + '/sites.t') if (g := re.search(r'loaded data in block (\d+)', l)) and g.group(1) not in ran]; open(w + '/cold', 'w').write(''.join(cold))
            src = open(G + ('/rust/src/lib.rs' if cc == 'rustc' else '/c/prog.c')).read().split('\n')      # conditions in the source are public by the type check
            own = lambda l: (g := re.fullmatch(r'(?:prog\.c|lib\.rs):(\d+)', l.split('\t')[2])) and re.search(r'\b(if|for)\b', src[int(g.group(1)) - 1])
            cold = [l for l in cold if not own(l)]
            put('-', 'cover', f'{len(blocks) - len(idle)} of {len(blocks)} blocks ran; {len(cold)} branches on loaded data, at no condition of the source, in the others: ' + ', '.join(sorted({' '.join(l.split('\t')[1:3]) for l in cold})))
        if 'residue' in methods:
            link('run.plain', 'p.o', ad, *tail)
            for s in scen: o = sh(['./run.plain', s, 'residue', str(a.runs)], w, (0, 1), a.limit).strip(); put(base(s), 'residue', ('LEAK ' + ' | '.join(l for l in o.split('\n') if 'stack at' in l or 'workspace' in l or 'used' not in l)[:300]) if 'stack at' in o or 'workspace' in o or 'stack used' not in o else f'clean but for registers in {o.count("left behind")} of {o.count("stack used")} calls')
    except RuntimeError as e: put('-', 'build', 'FAILED ' + ' '.join(str(e).split())[-300:])
    return rows
want = [b for b in ALL if not a.builds or any(re.fullmatch(x, b) for x in a.builds.split(','))]
want = [b for b in want if ALL[b][0] != 'rustc' or os.path.exists(G + '/rust/src/lib.rs')]
with ThreadPoolExecutor(a.j) as ex: rows = sum(ex.map(build, want), [])
bad = [r for r in rows if re.match(r'LEAK|FAILED|DIFFERENT|MISSED', r)]
print(f'{len(rows)} results, {len(bad)} to look at'); sys.exit(bool(bad))
