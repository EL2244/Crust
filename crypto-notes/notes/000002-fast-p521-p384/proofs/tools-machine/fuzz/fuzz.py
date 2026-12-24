#!/usr/bin/env python3
"""fuzz.py WORK enum [pairs] | mutate ROUNDS [SEED] | one TEXT [DATA]: the assembly parser against assemblers (a test; not trusted).

Texts that the parser takes are assembled in seven ways, and each object is compared with the parsed program
by Isa/X86/CrossCheck.lean: gcc and clang with the C preprocessor, GNU as and LLVM without it (the .inc file first),
clang with trigraphs and the names that other targets define, gcc with the traditional preprocessor, and rustc through global_asm.
  enum     every mnemonic of the parser with up to three operands (vector instructions: four) from a list, as far as the model gives them a meaning
           (enum pairs: a sample of these with each prefix, and with masks, {z} and broadcasts at any two places)
  mutate   lines of the texts that the proofs read and the forms that the model's tests list, directives and data, changed in up to three places
WORK holds the program fuzzx (build.sh), the counts (counts.txt) and the texts that differ (found.jsonl).  JOBS: processes.
Fails if a part of the enumeration or of the reading does not end, or a way assembles nothing; a text on which an assembler does not end counts as differing.
Needs an x86-64 host."""
import concurrent.futures as cf, json, os, platform, random, re, resource, subprocess, sys, tempfile

if platform.machine() != 'x86_64' or len(sys.argv) < 3: sys.exit(__doc__)
work, mode, *rest = sys.argv[1:]
work = os.path.realpath(work)
here = os.path.dirname(os.path.realpath(__file__))
code = os.path.realpath(here + '/../../../../000015-processor-model/test')
fuzzx, JOBS = work + '/.lake/build/bin/fuzzx', int(os.environ.get('JOBS', os.cpu_count()))
HEAD = '#include "fastp_asm.h"\n'
WAYS = os.environ.get('WAYS', 'gcc clang as mc other old rust').split()
OTHER = '-trigraphs ' + ' '.join('-D%s=1' % n for n in 'sun i386 WIN32 WIN64 WINNT TARGET_OS_MAC TARGET_OS_WIN32'.split())
os.makedirs(work + '/tmp', exist_ok=True)
os.environ['TMPDIR'] = tempfile.tempdir = work + '/tmp'
run = lambda *c, **k: subprocess.run(('timeout', '300') + c, capture_output=True, text=True, errors='replace', **k)


def whole(*c):
    """the output of a command that has to end well"""
    r = run(*c)
    if r.returncode: sys.exit('%s: %s' % (' '.join(c), 'timed out' if r.returncode == 124 else r.stderr[-300:]))
    return r.stdout


def block(i, text, data):
    """a function with the text, and a block of data; T, B, D and N name a label after the text, one before it, the data and a free one"""
    names = dict(T='Lt_%d', B='Lb_%d', D='Ld_%d', N='Ln_%d')
    put = lambda s: re.sub(r'\b([a-zL]\w*_[xy1-5]\w*)\b', lambda m: '%s_%d' % (m[1], i), re.sub(r'(?<![\w%$])([TBDN])(?![\w])', lambda m: '\0' + m[1], s))
    fill = lambda s: re.sub('\0(.)', lambda m: names[m[1]] % i, put(s))
    return ('FASTP_TEXT t_%d\nFASTP_FUNC f_%d\nLb_%d:\n  nop\n%s\n  movl $%d, %%eax\nLt_%d:\n  retq\nFASTP_END f_%d\n'
            'FASTP_RODATA d_%d\n  .p2align 6, 0\nLd_%d:\n%s\n  .quad %d\n') % (i, i, i, fill(text), i, i, i, i, i, fill(data), i)


def wrapper(way, d):
    """a compiler for CrossCheck.check: without the preprocessor the first line is replaced by the .inc file"""
    if way in ('gcc', 'clang'): return way
    p = '%s/cc_%s' % (d, way)
    if way in ('other', 'old', 'rust'):
        open(p, 'w').write('#!/bin/bash\nexec %s "$@"\n' % dict(other='clang ' + OTHER, old='gcc -traditional-cpp', rust='python3 %s/rustas.py %s/include' % (here, code))[way])
        os.chmod(p, 0o755)
        return p
    tool = 'as -g -L -I %s/include -o "$o" "$t/$f"' if way == 'as' else 'clang -g -c -Wa,-L -x assembler -I %s/include -o "$o" "$t/$f"'
    if not os.path.exists(p):
        open(p, 'w').write('#!/bin/bash\nfor a; do f=$x; x=$o; o=$a; done; t=$(mktemp -d)\nsed \'1s/.*/.include "fastp_elf.inc"/\' "$f" > "$t/$f"\n'
                           + tool % code + '\nr=$?; rm -rf "$t"; exit $r\n')
        os.chmod(p, 0o755)
    return p


def encodings(d, items):
    """instructions that need more than the text says: APX, and IFMA in the VEX form"""
    out, cur, ids = [], None, {i: t for i, t, _ in items}
    for l in whole('objdump', '-d', '-w', d + '/o.o').split('\n'):
        m = re.match(r'[0-9a-f]+ <f_(\d+)>:', l)
        if m: cur = int(m[1])
        m = re.match(r'\s+[0-9a-f]+:\t((?:[0-9a-f]{2} )+)\s*\t(.*)', l)
        if m and cur in ids:
            b = re.sub(r'^((66|67|f2|f3|2e|3e|26|36|64|65) )*', '', m[1])
            mn = re.sub(r'^(\{\w+\} )*', '', m[2])
            if b[:2] == 'd5' or b[:2] == '62' and mn[0] != 'v' or b[:2] == 'c4' and mn.startswith('vpmadd52') and '{vex}' not in ids[cur]:
                out.append((cur, 'encoding %s: %s' % (m[1].strip(), m[2])))
    return out


def padding(d, text, line, label):
    """Whether the object has NOPs, and else only jumps over NOPs, from the label (or from behind the call in the line) to the next instruction
    of the text, and the parser has put the label (or a nop) there.  CrossCheck follows seven NOPs at most, and none behind a call."""
    code, at, n = [], {}, 0
    for l in whole('objdump', '-dlz', '--no-show-raw-insn', d + '/o.o').split('\n'):
        if l.startswith('Disassembly'): code.append((-1, 'end', 0))
        elif m := re.match(r'\S*m\.S:(\d+)', l): n = int(m[1])
        elif m := re.match(r' +([0-9a-f]+):\t(.*)', l): code.append((int(m[1], 16), m[2], n))
    for l in whole('objdump', '-t', d + '/o.o').split('\n'):
        if m := re.match(r'([0-9a-f]+) .{7} \.text\S*\t\w+ +(?:\.hidden )?(\S+)$', l): at[m[2]] = int(m[1], 16)
    bare = re.sub(r'(?s)/\*.*?\*/', lambda m: '\n' * m[0].count('\n'), text).split('\n')
    ins = [n + 1 for n, l in enumerate(bare) if re.match(r'(\s*[\w.]+:)*+\s*(?!FASTP_)[a-zA-Z{]', l)]
    nop = lambda k: re.match(r'nop|data16|cs nop|xchg +%ax,%ax', code[k][1])
    lines, labels = json.loads(whole(fuzzx, 'places', d + '/m.S'))      # the line of each parsed instruction, and the instruction of each label
    try:
        if label: line = next(n + 1 for n, l in enumerate(bare) if re.match(r'(\s*[\w.]+:)*\s*%s:|FASTP_\w+\s+%s\b' % (label, label), l))
        before, after = max(n for n in ins if n < line + (not label)), min(n for n in ins if n >= line + (not label))
        if not (before < lines[dict(labels)[label]] <= after if label else lines[lines.index(line) + 1] < after): return False
        k = next(k for k, c in enumerate(code) if c[2] == before and c[0] >= 0) + 1      # behind the last instruction before the place
        while label and code[k][0] not in (at[label], -1): k += 1
        first = k
        while code[k][2] != after:
            if m := re.match(r'jmp +(\w+)', code[k][1]):
                k += 1
                while nop(k) and code[k][0] != int(m[1], 16): k += 1
                if code[k][0] != int(m[1], 16): return False
            elif nop(k): k += 1
            else: return False
        return k > first
    except (LookupError, StopIteration, ValueError): return False


def compare(way, items):
    """items: (number, text, data).  Returns the numbers that assemble, those with warnings, and the differences."""
    def halves(warned):
        a, b = compare(way, items[:len(items) // 2]), compare(way, items[len(items) // 2:])
        return a[0] + b[0], warned | a[1] | b[1], a[2] + b[2]
    with tempfile.TemporaryDirectory() as d:
        warned, cc = {}, wrapper(way, d)
        while True:
            if not items: return [], warned, []
            owner, text = [None, None], HEAD
            for it in items:
                b = block(*it)
                text += b
                owner += [it[0]] * b.count('\n')
            open(d + '/m.S', 'w').write(text)
            r = run(cc, '-g', '-c', '-Wa,-L', '-x', 'assembler-with-cpp', '-I' + code + '/include', 'm.S', '-o', 'o.o', cwd=d)
            at = lambda kind: {owner[int(n)]: t for n, t in re.findall(r'm\.S:(\d+):(?:\d+:)? +(?:%s):? (.*)' % kind, r.stderr) if int(n) < len(owner)}
            warned.update(at('[Ww]arning'))
            if r.returncode == 0: break
            if r.returncode == 124: return ([items[0][0]], warned, [(items[0][0], 'timed out')]) if len(items) == 1 else halves(warned)
            bad = at('[Ee]rror|fatal error|Fatal error|note|Info')
            if not bad.keys() - {None}: return ([], warned, []) if len(items) == 1 else halves(warned)
            items = [it for it in items if it[0] not in bad]
        ids = {it[0] for it in items}
        diffs = encodings(d, items)
        r = run(fuzzx, 'check', cc, 'm.S', '-I' + code + '/include', cwd=d)
        if 'COMPARED' not in r.stdout:
            return ([items[0][0]], warned, [(items[0][0], 'no comparison: ' + (r.stdout + r.stderr)[-300:])]) if len(items) == 1 else halves(warned)
        lines, pairs = text.split('\n'), []
        r.stdout = re.sub(r'(?m)^(DIFF m\.S:\d+: )(.*pclmul.*): unknown vector instruction .*', r'\1differs from \2', r.stdout)
        for n, dis in re.findall(r'^DIFF m\.S:(\d+): differs from (.*)', r.stdout, re.M):      # other spellings of one meaning
            dis = re.sub(r'[-\w]+\(%rip\)(.*?)\s*# \w+ <(.*)>', r'\2(%rip)\1', re.sub(r'^(j\w+|call\w*) +\w+ <(\w+)>', r'\1 \2', dis))
            pairs.append([re.sub(r'^(\s*[\w.]+:)*|#.*', '', lines[int(n) - 1]), dis])
        open(d + '/pairs', 'w').write(''.join(json.dumps(p) + '\n' for p in pairs))
        same = iter(whole(fuzzx, 'same', d + '/pairs').split())
        for l in re.findall(r'^DIFF (.*)', r.stdout, re.M):
            m = re.match(r'm\.S:(\d+): (.*)', l)
            if m and m[2].startswith('differs from') and next(same) == '1': m = re.match(r'm\.S:(\d+): (.*)', l.replace('differs from', 'spelled as'))
            if len(items) == 1 and (p := re.fullmatch(r'label (\S+) is not at .*|m\.S:(\d+): is not followed .*|.*differs from ((?:j|call)\w+) +\w+ <(\w+)>', l)):
                named = not p[3] or re.search(r'(?i)\b%sq?\s+%s\s*(#|$)' % (p[3].rstrip('q'), p[4]), lines[int(m[1]) - 1])
                if named and padding(d, text, int(p[2] or 0), p[1] or p[4]): m, l = None, 'NOPs ' + ('behind a call' if p[2] else 'behind a label')
            n = re.search(r'\b[A-Za-z]\w*_(\d+)\b', l)
            if m: diffs.append((owner[int(m[1])], m[2]))
            elif len(items) == 1: diffs.append((items[0][0], l))
            elif n and int(n[1]) in ids: diffs.append((int(n[1]), l))
            else: return halves(warned)      # a difference without a place
        return sorted(ids), warned, diffs


def alone(way, i, text, data):
    """the differences of one text.  Padding of other bytes than NOPs upsets the disassembly: if the parser reads the text alike with int3
    as the padding, that text is compared in its place."""
    diffs = compare(way, [(i, text, data)])[2]
    traps = re.sub(r'(\.(skip|zero)\s[^,#\n]*+|\.p2align\s[^,#\n]*+(?=,))(?!,\s*(0x90|144)\s*(#|$))[^#\n]*', r'\1, 0xcc ', text, flags=re.M)
    if not diffs or traps == text: return diffs
    with tempfile.NamedTemporaryFile('w') as f:
        f.write(json.dumps([HEAD + block(i, t, data) for t in (text, traps)]))
        f.flush()
        if whole(fuzzx, 'alike', f.name) != 'true\n': return diffs
    ok, _, rest = compare(way, [(i, traps, data)])
    return rest + [(i, 'padding of other bytes')] if ok else diffs


def batch(cands):
    """cands: (text, data, how).  Returns counts and findings."""
    # a changed count can ask for gigabytes of padding: no file above 64 MiB, no process above 8 GiB
    for what, most in (resource.RLIMIT_FSIZE, 64 << 20), (resource.RLIMIT_AS, 8 << 30), (resource.RLIMIT_CORE, 0): resource.setrlimit(what, (most, most))
    with tempfile.NamedTemporaryFile('w') as f:
        f.write(''.join(json.dumps(HEAD + block(i, t, d)) + '\n' for i, (t, d, _) in enumerate(cands)))
        f.flush()
        verdict = whole(fuzzx, 'accept', f.name).split('\n')[:-1]
    assert len(verdict) == len(cands), (len(verdict), len(cands))
    took = [(i, t, d) for i, (t, d, _) in enumerate(cands) if verdict[i][0] != '0']
    n = dict(texts=len(cands), taken=len(took), meant=sum(v[0] == '2' for v in verdict))
    found = {}
    for way in WAYS:
        ok, warned, diffs = compare(way, took)
        n[way] = len(ok)
        for i in {i for i, _ in diffs}:      # once more, alone
            again = [x for x in diffs if x[0] == i]
            if cands[i][2] != 'enum' and not all(w.startswith('spelled') for _, w in again): again = alone(way, i, *cands[i][:2])
            if again: found.setdefault(i, {})[way] = [w for _, w in again]
        for i in set(warned) & set(ok): found.setdefault(i, {})[way + ' warns'] = [warned[i]]
    return n, [dict(text=cands[i][0], data=cands[i][1], how=cands[i][2], meaning=verdict[i][0] == '2', ways=w) for i, w in found.items()]


def campaign(name, batches):
    total, out = {}, open(work + '/found.jsonl', 'a')
    with cf.ProcessPoolExecutor(JOBS) as ex:
        for n, found in ex.map(batch, batches):
            for k, v in n.items(): total[k] = total.get(k, 0) + v
            for x in found:
                out.write(json.dumps(x) + '\n')
                k = 'differ' if any(not w.endswith('warns') and not d.startswith('spelled') for w, l in x['ways'].items() for d in l) else 'spelled or warned'
                total[k] = total.get(k, 0) + 1
            out.flush()
            open(work + '/progress.txt', 'w').write('%s %s\n' % (name, total))
    print(name, total, file=open(work + '/counts.txt', 'a'))
    print(name, total)
    if not all(total.get(w) for w in WAYS): sys.exit('a way assembles nothing')


QUAD = '  .quad 1, 2, 3, 4, 5, 6, 7, 8'
if mode == 'one':
    text = lambda s: s.encode().decode('unicode_escape')
    print(json.dumps(batch([(text(rest[0]), text(rest[1]) if rest[1:] else QUAD, 'one')]), indent=1))
elif mode == 'enum':
    if not os.path.exists(work + '/enum.txt'):
        with cf.ThreadPoolExecutor(JOBS) as ex: parts = ''.join(ex.map(lambda k: whole(fuzzx, 'enum', str(k), '256'), range(256)))
        open(work + '/enum.txt', 'w').write(parts)
    by = {}
    for l in open(work + '/enum.txt').read().split('\n')[:-1]: by.setdefault(l.split()[0], []).append(l)
    forms = [l for v in by.values() for l in (v if len(v) <= 5000 else random.Random(1).sample(v, 5000))]      # some take any operands
    if rest:      # pairs: a sample of the forms with each prefix, and with decorations at two places
        r, more = random.Random(2), []
        for v in by.values():
            for l in r.sample(v, min(len(v), 60)):
                more += [p + ' ' + l for p in '{evex} {vex} {vex3} {disp8} {disp32} {load} {store}'.split()]
            for l in r.sample(v, min(len(v), 6)) * (v[0][0] in 'vk'):
                m, *o = re.split(r' |, ', re.sub(r'\{[^}]*\}', '', l))
                deco = ['', '{%k1}', '{z}', '{%k2}{z}', '{z}{%k1}', '{1to8}', '{1to4}', '{1to8}{z}', '{z}{1to8}']
                more += [m + ' ' + ', '.join(x + a * (i == k) + b * (j == k) for k, x in enumerate(o))
                         for i in range(len(o)) for j in range(i, len(o)) for a in deco for b in deco]
        forms = list(dict.fromkeys(more))
    campaign('enum' + ' pairs' * bool(rest), [[('  ' + f, QUAD, 'enum') for f in forms[k:k + 1500]] for k in range(0, len(forms), 1500)])
else:
    import mutants
    files = [here + '/../../NistP/' + f for f in ('Small/X86/machine.S', 'GoSmall/Asm/ifma.S', 'GoSmall/Asm/avx2.S')]
    used = {}      # one line for each mnemonic, kinds of operands and immediate
    for l in [l.strip() for f in files for l in open(f) if re.match(r'  [a-z{]', l)] + open(code + '/x86/used.txt').read().split('\n')[:-1]:
        l = re.sub(r'[^\s,{}]*\(%rip\)', 'D(%rip)', re.sub(r'^(call\w*|j[a-z]+)\s+[^*].*', r'\1 T', l))
        used.setdefault(re.sub(r'%(r|e|[xyz]mm|k)\w*?([dwbl]?)\b', r'%\1\2', re.sub(r'[-+\w]*\(.*?\)', 'M', l)), l)
    if not os.path.exists(work + '/listed.txt'):
        listed = whole(sys.executable, code + '/x86/scalar_forms.py') + whole(sys.executable, code + '/x86/vector_forms.py')
        open(work + '/listed.txt', 'w').write(listed)
    used, listed = list(used.values()), open(work + '/listed.txt').read().split('\n')[:-1]
    other = sorted({re.sub(r'\b(L|fastp|p\d)\w+', 'N', l.rstrip()) for f in files for l in open(f) if re.match(r'\s*(\.(?!quad|long)|#@|/\*.*\*/$)', l) and len(l) < 120})
    seed = int(rest[1]) if rest[1:] else 1
    campaign('mutate seed %d' % seed, (mutants.make(random.Random(seed * 1000003 + k), used, listed, other, 4000, QUAD) for k in range(int(rest[0]))))
