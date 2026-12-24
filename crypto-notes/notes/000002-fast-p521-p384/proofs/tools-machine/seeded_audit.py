#!/usr/bin/env python3
"""seeded_audit.py WORK [CASE..]: controls of the audit's second reading of files, and of its independence from the modules that it reads.
After a build; untrusted.  Each case is a copy in WORK of the modules under some programs, tables and texts, with one fault put in.  It prints what
audit.py finds, and whether that is the finding that the case expects."""
import concurrent.futures, glob, os, random, re, shutil, subprocess, sys
import fresh

root = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
TOPS = 'Entries.Refused Models.P384Ifma256.TableData Routines.A64.Times521.TimesCodeData Edge.Text.Shake Inversion.Exact384.Zero0'.split()
M = 2 ** 55 - 55
LAKE = os.environ.get('LAKE', 'lake')
run = lambda *c, **k: subprocess.run(c, capture_output=True, text=True, **k)


def cone():
    seen, todo = set(), ['NistP.' + t for t in TOPS] + re.findall(r'^import (NistP\.\S+)', open(root + '/tools-machine/Audit.lean').read(), re.M)
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += re.findall(r'^(?:public )?import (NistP\.\S+)', open('%s/%s.lean' % (root, m.replace('.', '/'))).read(), re.M)
    return {m.replace('.', '/') for m in seen}


def copy(d, mods):
    """Lake's small files as copies, the rest as links, which Lean, Lake and edit replace"""
    shutil.rmtree(d, ignore_errors=True)
    p, build = d + '/proofs', '.lake/build'
    os.makedirs(p + '/.lake')
    shutil.copytree(root + '/../examples', d + '/examples', copy_function=os.link)
    for x in ('tools', 'tools-machine'): shutil.copytree('%s/%s' % (root, x), '%s/%s' % (p, x))
    for x in ('lean-toolchain', 'lake-manifest.json'): shutil.copy('%s/%s' % (root, x), p)
    os.symlink(os.path.realpath(root + '/.lake/packages'), p + '/.lake/packages')
    find = lambda x: [f for f in glob.glob(x, root_dir=root) if os.path.isfile(root + '/' + f) and not f.endswith('.setup.json')]
    files = [f for m in mods for f in [m + '.lean'] + find('%s/lib/lean/%s.*' % (build, m)) + find('%s/ir/%s.*' % (build, m)) + find(os.path.dirname(m) + '/target/*')]
    files += [os.path.relpath(f, root) for m in mods for f in fresh.reads('%s/%s.lean' % (root, m)) if f.startswith(root + '/')] + find(build + '/lib/*') + find(build + '/lib/lean/*')
    for f in set(files):
        os.makedirs(os.path.dirname('%s/%s' % (p, f)), exist_ok=True)
        small = f.startswith(build) and not re.search(r'\.(olean|ilean|c|so|o|o\.export|a)$', f) or '/target/' in f
        (shutil.copy2 if small else os.link)('%s/%s' % (root, f), '%s/%s' % (p, f))
    lakefile(p)
    return run(LAKE, 'build', '--no-build', cwd=p).returncode == 0


def lakefile(p):
    """that of the package, without the modules that the copy lacks and with those that it has more"""
    here = {f[:-5].replace('/', '.') for f in glob.glob('NistP/**/*.lean', root_dir=p, recursive=True)}
    head, *parts = open(root + '/lakefile.toml').read().split('\n[[')
    parts = [x for x in parts if not (r := re.search(r'^roots = \["(.*)"\]', x, re.M)) or r[1] in here]
    text = '\n[['.join(parts)
    text = re.sub(r'"(NistP\.[\w.]+)",?\s*', lambda m: '"%s",\n' % m[1] if m[1] in here else '', text)
    text = text.replace('globs = [', 'globs = [' + ''.join('"%s",\n' % m for m in sorted(here - set(re.findall(r'"(NistP\.[\w.]+)"', text)))), 1)
    head = re.sub(r'"(\w+)"(, )?', lambda m: m[0] if m[1] == 'nistp' or 'name = "%s"' % m[1] in text else '', head)
    open(p + '/lakefile.toml', 'w').write(head + '\n[[' + text)


def edit(f, a, b, forge=False):
    """replaces the last a by b; with forge, sixteen letters of the first comment are changed too, so that size and checksum (Isa/Source.lean) stay"""
    old = open(f, 'rb').read()
    i = old.rindex(a.encode())
    new = old[:i] + b.encode() + old[i + len(a):]
    if forge:
        assert len(a) == len(b)
        k = re.search(rb'(/[/*]| \*) [^\n]{16}', new).end()
        x = (int.from_bytes(old, 'big') - int.from_bytes(new[:k - 16] + bytes(16) + new[k:], 'big')) * pow(256, k - len(new), M)
        w, rnd = b'', random.Random(1)
        while not re.fullmatch(rb'[ \w.,;:()=+-]{16}', w):
            w = bytes(rnd.choices(b'abcdefghijklmnopqrstuvwxyz', k=9))
            w += ((x - (int.from_bytes(w, 'big') << 56)) % M).to_bytes(7, 'big')
        new = new[:k - 16] + w + new[k:]
        assert int.from_bytes(new, 'big') % M == int.from_bytes(old, 'big') % M
    os.remove(f)
    open(f, 'wb').write(new)


def blind(d):
    """a Lake that does not see the change, as with the lakefile for development: it says that all is built, and runs Lean with the set-up of the unchanged copy"""
    p = d + '/proofs'
    open(p + '/.lake/Audit.lean.json', 'w').write(run(LAKE, 'setup-file', 'tools-machine/Audit.lean', cwd=p).stdout)
    open(p + '/.lake/blind', 'w').write('#!/bin/sh\n[ "$1" = lean ] || exit 0\nf=$2; shift 2; [ $# = 0 ] && set -- $f || shift\nexec %s env lean --setup .lake/$(basename $f).json "$@"\n' % LAKE)
    os.chmod(p + '/.lake/blind', 0o755)
    return p + '/.lake/blind'


def changed(f, a, b, forge=True):
    return lambda d: (blind(d), edit(d + '/' + f, a, b, forge))[0]


def module(name, text, then=lambda d: None):
    """a further module, which no other imports"""
    def seed(d):
        os.makedirs(os.path.dirname('%s/proofs/NistP/%s' % (d, name)), exist_ok=True)
        open('%s/proofs/NistP/%s.lean' % (d, name), 'w').write(text)
        lakefile(d + '/proofs')
        r = run(LAKE, 'build', cwd=d + '/proofs')
        assert r.returncode == 0, r.stdout[-1500:]
        return then(d)
    return seed


def lengths(d):
    """one program with two lengths of SVE's vectors"""
    open(d + '/proofs/NistP/Machine/zz_vl.S', 'w').write('#include "fastp_asm_a64.h"\n' + ''.join(
        ' #@ vl %d\n  .arch_extension sve\nFASTP_TEXT t_%d\nFASTP_STATIC t_%d\n  ret\nFASTP_END t_%d\n' % ((n,) * 4) for n in (128, 256)) + 'FASTP_TEXT\n')
    return module('Machine/Lengths', 'import Isa.Include\nnamespace NistP.Lengths\na64_text prog "zz_vl.S"\nend NistP.Lengths\n')(d)


SAME = r'SAME NistP.Entries.Refused.prog true'
LINE = 'partial def NistP.«a\n%s\n» (n : Nat) : Bool := n == 0 || NistP.«a\n%s\n» (n - 1)\ntheorem NistP.forged : NistP.«a\n%s\n» 0 = true := by native_decide\n' % ((SAME,) * 3)
TRACE = 'import Isa.Instr\ndef NistP.note := r#"\nx86_text NistP.traced "../Entries/refused.S"\n"#\ndef NistP.traced : Isa.Core.Program := dbgTrace "\\n%s" fun _ => ⟨[], [], []⟩\n' % SAME
UNSEEN = 'import Isa.Include\ndef NistP.a := "/-"\nx86_text NistP.unseen "../Entries/refused.S"\ndef NistP.b := "-/"\n'
INIT = '@[init] def NistP.forged : IO Unit := IO.println "\\n%s"\n' % SAME
ASM = changed('proofs/NistP/Entries/refused.S', 'addq $1, %rax', 'subq $1, %rax')
HEADER = changed('examples/schnorr/shake256.h', '= 0x1f, s-', '= 0x06, s-')
READ = r'not the same when read again: \S+\.'
CASES = dict(
    unchanged=(lambda d: None, None),
    unchanged_blind=(blind, None),
    changed_asm=(ASM, READ + 'Refused'),
    changed_file=(changed('proofs/NistP/Entries/refused.S', 'FASTP_TEXT', '/* a comment */\nFASTP_TEXT', False), r'not the file that was read, in NistP\.Entries\.Refused'),
    changed_words=(changed('proofs/NistP/Models/P384Ifma256/tables.S', '0xafb8f2250edde24d', '0xafb8f2250edde24e'), r'not the data of its file: \S+largeWords'),
    hidden_by_instance=(module('Machine/Hide', 'import Isa.Instr\ninstance (priority := high) : BEq (List Isa.Core.Instr) := ⟨fun _ _ => true⟩\n', ASM), READ + 'Refused'),
    hidden_by_macro=(module('Machine/Hide', 'import Lean\ntheorem NistP.forged : False := sorry\nmacro_rules | `(``sorryAx) => `(``Nat.pred)\n'), r'sorry NistP\.forged'),
    hidden_by_name=(module('Machine/Hide', LINE, ASM), READ + 'Refused'),
    line_in_name=(module('Machine/Hide', LINE), r'control characters: .* in NistP\.Machine\.Hide'),
    hidden_by_trace=(module('Machine/Hide', TRACE, ASM), READ + 'Refused'),
    unseen_command=(module('Machine/Hide', UNSEEN), r'not read again: \S+refused\.S, in NistP\.Machine\.Hide'),
    hidden_by_initializer=(module('Machine/Hide', 'import Lean\n' + INIT, ASM), READ + r'Refused|an initializer in NistP\.Machine\.Hide'),
    changed_a64=(changed('proofs/NistP/Routines/A64/Times521/times.S', '  add ', '  sub '), READ + 'Times521'),
    in_parts=(ASM, READ + 'Refused'),
    notation_there=(module('Spec/Forged', 'import Standards.Basic\ndef NistP.a := 1\n'), None),      # the scoped notation of note 000014 is let pass
    notation_here=(module('Spec/Forged', 'def NistP.a := 1\nnamespace NistP\nscoped notation "one!" => NistP.a\nend NistP\n'), r'extension \S+ in NistP\.Spec\.Forged'),
    two_lengths=(lengths, r'two vector lengths: NistP\.Lengths\.prog'),
    changed_c_program=(HEADER, READ + 'shake$'),
    changed_c_texts=(changed('proofs/NistP/Edge/include/string.h', 'n++', 'n--'), READ + 'system'),
    unlisted=(module('Spec/Forged', 'theorem NistP.forged : 2 ^ 70 % 7 = 2 := by native_decide\n'), r'compiled evaluation in NistP\.Spec\.Forged'),
    unlisted_macro=(module('Spec/Forged', 'import Isa.Sym.Extract\nimport NistP.Machine.Compiled\ntheorem NistP.forged : 2 ^ 70 % 7 = 2 := by cert_decide\n'), r'compiled evaluation in NistP\.Spec\.Forged'),
    resting=(module('Spec/Forged', 'import NistP.Inversion.Exact384.Zero0\n/-- STATUS: forged -/\ntheorem NistP.forged : type_of% NistP.Inversion.Exact384.zero0 := NistP.Inversion.Exact384.zero0\n'), r'rests on a compiled evaluation: NistP\.forged'),
    forged_axiom=(module('SmallBase/Forged', 'import Lean\nopen Lean Elab Command in\nrun_cmd liftCoreM (addDecl (.axiomDecl {name := `NistP.forged._native.native_decide.ax_1, levelParams := [], type := mkConst ``False, isUnsafe := false}))\n'), r'axiom NistP\.forged'),
    replaced=(module('SmallBase/Forged', 'def NistP.a := \'"\'\ndef NistP.yes (_ : Nat) := true\n@[implemented_by NistP.yes] def NistP.no (_ : Nat) := false\ndef NistP.b := \'"\'\ntheorem NistP.forged : NistP.no 0 = true := by native_decide\n'), r'replaced definition NistP\.no'),
    export=(module('SmallBase/Forged', '@[export lean_nat_gcd] def NistP.forged (_ _ : Nat) : Nat := 0\n'), r'export or extern NistP\.forged'),
    unsafe_opaque=(module('SmallBase/Forged', 'unsafe def NistP.yes (_ : Nat) := true\n@[implemented_by NistP.yes] private opaque NistP.no (n : Nat) : Bool\ntheorem NistP.forged : NistP.no 0 = true := by native_decide\n'), r'(implemented_by|opaque|unsafe) '),
    chosen=(module('SmallBase/Forged', 'import Isa.Found\ntheorem NistP.forged : (!Isa.foundOk (fun _ => 0) (· == 1)) = true := by native_decide\n'), r'implemented_by Isa\.sought'),
    small_compiled=(module('Small/Forged', 'theorem NistP.forged : 2 ^ 70 % 7 = 2 := by native_decide\n'), r'barred word in NistP\.Small\.Forged'),
    go_export=(module('GoSmall/Forged', '@[export lean_nat_gcd] def NistP.forged (_ _ : Nat) : Nat := 0\n'), r'barred word in NistP\.GoSmall\.Forged'),
    edge_hidden_by_instance=(module('Edge/Hide', 'import NistP.Edge.Core\ninstance (priority := high) : BEq NistP.Edge.Program := ⟨fun _ _ => true⟩\n', HEADER), READ + 'shake$'))


def case(name):
    try: return attempt(name)
    except Exception as e: return '%s: NOT RUN, %r' % (name, e)


def attempt(name):
    d, (seed, want) = os.path.join(work, name), CASES[name]
    if not copy(d, cone()): return '%s: NOT RUN, the copy is not up to date' % name
    p, lake = d + '/proofs', seed(d)
    if not lake:
        run(sys.executable, 'tools-machine/fresh.py', cwd=p)
        if run(LAKE, 'build', cwd=p).returncode: return '%s: NOT RUN, the copy does not build' % name
    r = run(sys.executable, 'tools-machine/audit.py', cwd=p, env=dict(os.environ, **({'LAKE': lake} if lake else {}), **({'AUDIT_PARTS': '3'} if name == 'in_parts' else {})))
    found = re.findall(r'^FINDING (.*)', r.stdout + r.stderr, re.M)
    head = re.search(r'^\d+ of \d+ modules.*', r.stdout, re.M) or re.search('nothing is loaded', r.stderr)
    if not head: return '%s: NOT RUN, %s' % (name, (r.stdout + r.stderr)[-600:])
    good = any(re.search(want, f) for f in found) if want else not found
    shutil.rmtree(p + '/.lake/build')
    return '%s: %s; %s; %d findings%s' % (name, 'as expected' if good else 'NOT AS EXPECTED', head[0], len(found), ''.join('\n    ' + f.replace(d + '/', '')[:200] for f in found[:4]))


if len(sys.argv) < 2: sys.exit(__doc__)
work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
for n in '/000014-standards', '/000015-processor-model':
    if not os.path.exists(work + n): os.symlink(os.path.realpath(root + '/../..' + n), work + n)
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 3))) as pool:
    res = list(pool.map(case, sys.argv[2:] or CASES))
print(*res, sep='\n')
sys.exit(any(': as expected' not in r for r in res))
