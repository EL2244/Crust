#!/usr/bin/env python3
"""seeded.py N [FILE.S..] (after a build; needs the tools of regen.sh on the path): changes one instruction or constant at a time, N for each file, finds the functions and
certificates anew, runs the checks of the units concerned with compiled code in the place of the kernel, and lists the changes that pass."""
import glob, os, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
FIND = {'ifma.S': ['planes.py cut', 'planes.py loops'], 'avx2.S': ['pairs.py find']}      # what writes *.fn and the places in the code
swap = {'vpaddq': 'vpsubq', 'vpsubq': 'vpaddq', 'vpmadd52luq': 'vpmadd52huq', 'vpmadd52huq': 'vpmadd52luq', 'vpsrlq': 'vpsllq', 'vpsllq': 'vpsrlq', 'vpsraq': 'vpsrlq',
        'jae': 'jb', 'jb': 'jbe', 'jg': 'jge', 'jle': 'jl', 'je': 'jne', 'jne': 'je', 'add': 'sub', 'sub': 'add', 'orr': 'and', 'ushr': 'shl', 'shl': 'ushr', 'cbnz': 'cbz', 'cmovae': 'cmovb',
        'vpcmpltuq': 'vpcmpleuq', 'vpandq': 'vporq', 'cmtst': 'cmeq', 'eor': 'orr', 'vpxorq': 'vporq', 'dec': 'inc', 'vpmuldq': 'vpmuludq', 'vpaddd': 'vpsubd', 'vpsubd': 'vpaddd',
        'vpsrad': 'vpsrld', 'asr': 'lsr', 'smulh': 'umulh', 'adcs': 'adds', 'smlal': 'umlal', 'smull': 'umull'}
COMPILED = '''open Lean Elab Tactic Meta NistP.Kernel Isa.Kernel in
elab_rules : tactic | `(tactic| kernel_decide) => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let e ← match t.eq? with | some (_, a, .const ``true _) => pure a | _ => mkDecide t
  try unless (← M.run (unsafe do alignConsts e; pure (unsafeCast (← evalObj (mkConst ``Bool) e) : Bool))) do logError "refused"
  catch x => logError x.toMessageData
  g.assign (← mkSorry t false)
'''


def changes(l, r):
    m = l.split()[0]
    if m != '.quad': yield ''
    if m in swap: yield l.replace(m, swap[m], 1)
    for pat, f in ((r'0x[0-9a-f]+', lambda x: hex(int(x, 16) ^ 1 << r.randrange(max(int(x, 16).bit_length(), 4)))), (r'(?<=#)\d+', lambda x: str(int(x) + 1)),
                   (r'(?<=[xyz]mm)\d+|(?<=\b[vz])\d+(?=\.)', lambda x: str(int(x) ^ 1)), (r'\{%k\d\}', lambda x: ''), (r'%rsi|%rdx|%rdi', lambda x: {'%rsi': '%rdx'}.get(x, '%rsi'))):
        ms = list(re.finditer(pat, l))
        if ms:
            k = r.choice(ms)
            yield l[:k.start()] + f(k[0]) + l[k.end():]


def units(lines, i):
    """the units that run or read line i"""
    at, uses = None, {}
    for k, l in enumerate(lines):
        m = re.fullmatch(r'(Lgo_\w+?)(_\d+)?:', l)
        if m: at = m[1]
        for x in re.findall(r'Lgo_\w+', l): uses.setdefault(x, set()).add(at)
        if k == i: found = {at}
    while found != (more := found.union(*(uses.get(x, ()) for x in found))): found = more
    return {x[4:] for x in found if x and not re.search(r'_local|constant|^Lgo_vectors|f64|i64', x)}


def text(d, program, wanted):
    """the modules that check these units, in one file with those below them that read the programs"""
    src = {'NistP.GoSmall.Asm.' + f[len(d) + 1:-5].replace('/', '.'): open(f).read() for f in glob.glob(d + '/**/*.lean', recursive=True)}
    below = lambda m: re.findall(r'^import (\S+)', src[m], re.M)
    reads = lambda m: m in src and ('_program ' in src[m] and 'Code' in m or 'fn_table' in src[m] or any(map(reads, below(m))))
    names = lambda s: re.sub(r'fenced(\d+)', r'double\1 steps\1', re.sub(r'(?s)(pairs\d+)\n.*theorem ([a-z]+)run', r'\2\1', s.lower()).replace('scanner', 'scan').replace('wovenok', 'scanpairs384'))
    heads, order = ['Isa.Kernel.Eval'], []
    def take(m):
        if m not in order + heads:
            if not reads(m): heads.append(m); return
            for x in below(m): take(x)
            order.append(m)
    for m in sorted(src):
        if re.search(r'\.(Runs|Loops)\.(?!Turn|Code)|\.(Small|Neon)$|\.Pairs\d+\.\w+(run\d+|frame)$', m) and 'kernel_decide' in src[m] and re.search(r'\b%s\b|wovenOk' % program, src[m]) and not re.search(r'Woven\w*(16x)', m) and any(u in names(src[m]) for u in wanted): take(m)
    assert order, wanted
    return ''.join('import %s\n' % m for m in heads) + COMPILED + ''.join('section\n' + re.sub(r'(?m)^(import|run_meta) .*', '', src[m]).replace('from "../', 'from "') + 'end\n' for m in order)


def passes(job):
    file, lines, i, new = job
    d = tempfile.mkdtemp(dir=here + '/..', prefix='.seeded')
    run = lambda *a, cwd=d: subprocess.run(a, capture_output=True, text=True, cwd=cwd)
    try:
        shutil.copytree(here, d, dirs_exist_ok=True, ignore=shutil.ignore_patterns('*.cert'))
        open(d + '/' + file, 'w').write('\n'.join(lines[:i] + [new] * bool(new) + lines[i + 1:]))
        if any(run(sys.executable, *c.split()).returncode for c in FIND.get(file, [])): return False
        fns = lambda f: dict(re.findall(r'(?ms)^fn \d+ (\w+) (.*?)^end', open(f).read()))
        other = [k for f in glob.glob(d + '/*.fn') for k, v in fns(here + f[len(d):]).items() if fns(f).get(k) != v]
        for s in glob.glob(d + '/**/*.stages', recursive=True):
            head, *stages = open(s).read().split('\nstage ')
            stages = [x for x in stages if x.split()[1] in other]
            open(s, 'w').write('\nstage '.join([head] + stages))
            if stages and run(sys.executable, here + '/../../../tools-machine/stage.py', 'check', s, '-o', d + '/o').stdout.count(': PROVED') != len(stages): return False
        open(d + '/All.lean', 'w').write(text(d, file[:-2], units(lines, i)))
        r = run('lake', 'lean', d + '/All.lean', cwd=here + '/../../..')
        if r.returncode and new == lines[i]: print(r.stdout[:1500], r.stderr[:500])
        return r.returncode == 0
    finally:
        shutil.rmtree(d)


r, jobs, controls = random.Random(1), [], {}
for file in sys.argv[2:] or ['ifma.S', 'avx2.S']:      # neon.S has scripts of its own
    lines = open(here + '/' + file).read().split('\n')
    code = [i for i, l in enumerate(lines) if l.startswith('  ') and 'p2align' not in l and re.search(os.environ.get('ONLY', ''), ' '.join(units(lines, i)))]
    for i in code: controls.setdefault((file, *sorted(units(lines, i))), (file, lines, i, lines[i]))
    all = [(file, lines, i, c) for i in code for c in changes(lines[i], r) if c != lines[i]]
    jobs += r.sample(all, min(len(all), int(sys.argv[1])))
with ThreadPoolExecutor(int(os.environ.get('J', 8))) as pool:
    bad = [k for k, ok in zip(controls, pool.map(passes, controls.values())) if not ok]
    assert not bad, bad      # the text as it is passes
    res = list(pool.map(passes, jobs))
for j, ok in zip(jobs, res):
    if ok: print('passes: %s:%d %s -> %s' % (j[0], j[2] + 1, j[1][j[2]].strip(), j[3].strip() or '(dropped)'))
print(len(jobs), 'changes,', res.count(False), 'refused')
