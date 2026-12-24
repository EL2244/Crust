#!/usr/bin/env python3
"""audit.py [--cross]: after fresh.py and a build, audits the sources and the compiled modules (Audit.lean).  Findings are sorry, axioms, compiled evaluation outside the lists
below, replaced definitions, code that runs during elaboration outside the list below, and programs, tables and texts that differ from a new reading of their files.
--cross: also compares each program in C with what clang and gcc read (needs edgex, clang and gcc).
NistP/Small, NistP/GoSmall and what imports them are too large for one process: of these only the sources are read here, and scripts/basis.py audits the compiled modules.
The modules of notes 000014 and 000015 that are imported or loaded count as ours."""
import concurrent.futures, functools, glob, json, os, re, subprocess, sys
import fresh, stages

root, build, lake = fresh.root, fresh.build, os.environ.get('LAKE', 'lake')
PARTIAL = r'[\w.]+\.rec\._@\.Mathlib\.Util\.CompileInductive'      # Mathlib's compiled recursors
BARRED = r'\baxiom\b|axiomDecl|skipKernelTC|ofReduce|trustCompiler|WithoutChecking|_unsafe_rec|(local|scoped) csimp|\bdebug\.|runParserCategory|SourceInfo|(set|Head|Tail)Info\b'
META = (r'mkNode [`k]|Lean\.mkNode|Syntax\.node|setKind|runCmd|add(Decl\b|DeclCore|AndCompile)|(set|modify)Env|#eval|_elab\b|\[tactic|'
        r'\b(run_cmd|run_meta|run_tac|elab|elab_rules|d?simproc\w*|initialize|MetaM|CoreM|TermElabM|CommandElab\w*|TacticM|unsafe\w*)\b')
COMMANDS = '''
Arith.CertElab Arith.Chunks Arith.SlpEquivSound
Cert.Inv.ArithCert Cert.Shell.HalfMath Cert.Shell.LinTac Cert.Shell.Run Cert.Shell.Tactic
Cores.Glue.Find
Edge.Include Edge.Solve Edge.Tactic Edge.Texts
Entries.Provides Entries.Run Entries.Shape
Formulas.KRing Formulas.RunTactic
GoSmall.Asm.Eval GoSmall.Asm.EvalArm GoSmall.Asm.EvalAvx2 GoSmall.Asm.TextBase GoSmall.Check.Dump GoSmall.Check.IncludeWords GoSmall.Check.SsaFast GoSmall.Check.SsaKernel GoSmall.Check.SsaTry GoSmall.Check.Tab GoSmall.Check.TraceFind GoSmall.Check.TraceKernel GoSmall.Check.TraceWays GoSmall.Seam.Tidied GoSmall.Trace.Kernel GoSmall.Trace.Outside GoSmall.Words.Kernel GoSmall.Words.KernelRead GoSmall.Words.VectorBase
Isa.A64.AbiExtract Isa.A64.AbiPublicExtract Isa.AbiExtract Isa.AbiPublicExtract Isa.FnTerm Isa.Include Isa.Kernel.Close Isa.Kernel.Copies Isa.Kernel.Eval Isa.Kernel.Executor Isa.Kernel.Found Isa.Kernel.Quote Isa.Kernel.Rest Isa.Kernelize Isa.Names Isa.ReachTactic Isa.RelocExtract Isa.Source Isa.Sym.Extract Isa.Word.Text
Kernel.Adx Kernel.Avx Kernel.Blind Kernel.Built Kernel.Cert Kernel.FlatRun Kernel.For.ArmLanes Kernel.For.ArmLift Kernel.For.Chain Kernel.For.Flow Kernel.For.Key Kernel.For.Paths Kernel.For.Plan Kernel.For.Seam Kernel.For.Small Kernel.For.Stub Kernel.For.Uses Kernel.Generalise Kernel.Ifma Kernel.LateStrict Kernel.Made Kernel.More Kernel.Opened Kernel.Orders Kernel.Ours Kernel.Parts Kernel.Points Kernel.Programs Kernel.Replay Kernel.Runs Kernel.Tables Kernel.Twins Kernel.Written
Machine.X86.Twins
Models.Common.Words Models.Link.Fast Models.Link.Kernel Models.Link.NetFile Models.Link.Write
OverScript.Kernel
Small.A64.Seeded Small.A64.SeededEnds Small.Aeneas.Audit.Tool Small.Aeneas.Writers.Tactic Small.Check.Net Small.Check.Reading Small.Clang.AnyAll Small.Dump.Faults Small.Dump.WrittenFaults Small.Extra.ArmFaults Small.Methods.A64Faults Small.Read.Basic Small.Read.Deep Small.Read.ForIr Small.Read.Ir Small.Read.Out Small.Read.Said Small.Read.Stage Small.Reading.Sound Small.Reading.Words Small.Routine.StrictSound Small.Steady.Cases Small.Across.Crossed Small.Choice.Cases Small.Clang.Places Small.Extra.EndsFaults Small.Extra.LongEnd Small.Listed.Cases Small.Methods.AnyAll Small.Methods.CallsAll Small.Methods.EndsFaults Small.Methods.QuietCases Small.Methods.WritersAll Small.Rust.AnyNew Small.Whole.Spare.Cases Small.Step.Start Small.Text.AnyAll Small.Text.Time Small.Whole.Cases Small.Whole.Detected.Over Small.Whole.End Small.Whole.Joined
Vartime.Lattice.Table Vartime.Recode.Table
'''.split()      # the modules with programs that run during elaboration; these have to be read
QUOTED = {'Kernel.Cert': r'forRunning\.set .*',      # terms that are only run, never kept
          'Isa.Kernel.Eval': r'addDecl <\| \.axiomDecl \{ name := name \+\+ `draft,', 'Small.Aeneas.Audit.Tool': r'\baxiom\b',      # drafts, whose axioms both audits refuse; the audit of the crate's theorems
          'Small.Listed.Cases': r'runParserCategory env .term list', 'Small.Rust.Faults': r'(?m)^/-- \w+\.rs, .* -/$'}      # a list that is compared only; Rust, quoted
APART = r'native_decide|bv_decide|(@|attribute )\[[^\]]*\b(export|extern)\b'      # barred where basis.py audits
CHOSEN = ['replaced definition Isa.sought in Isa.Found', *('replaced definition NistP.Link.%s.passes in NistP.Models.Link.ReplaySound' % x for x in ('Job', 'Spec'))]      # for proofs in the kernel; under a compiled evaluation these are findings (implemented_by)
STEP = 'NistP.Routines.Adx521.Mul.group'      # in the table under coreMul, a step to layer; basis.py refuses such values under what NistP/Small states of the routines
ATTRIBUTES = ['Cert.Shell.Attr', 'Edge.Attr', 'GoSmall.Trace.Attr']      # the modules that register attributes; like those above, they have initializers
COMPILED = '''
Inversion.Exact384.Unit0 Inversion.Exact384.Unit1 Inversion.Exact384.Unit2 Inversion.Exact384.Unit3 Inversion.Exact384.Unit4 Inversion.Exact384.Unit5 Inversion.Exact384.Unit6
Inversion.Exact384.Zero0 Inversion.Exact384.Zero1 Inversion.Exact384.Zero2
Edge.Time.Leaks Models.P521Avx2.VtModel Models.P521Avx2.VtRuns Models.Vartime.P384Witnesses Models.Vartime.P521Ifma256Net Models.Vartime.P521Ifma512HalfNet Models.Vartime.P521Ifma512Net
Models.Vartime.P521Witnesses
'''.split()      # the modules with compiled evaluations: one long search, and runs on sample inputs
RESTING = '''
Inversion.halfDelta_384_zero_exact Inversion.halfDelta_384_unit_exact Inversion.halfDelta_384_least Models.Vartime.Witnesses384.decided Edge.Time.Leaks.all
'''.split()      # the headline theorems that rest on them
# what compiled modules may register; not among it: export, extern, compiler passes, printers of terms (but see NOTATION)
EXTENSIONS = set('''
Lean.aliasExtension Lean.auxRecExt Lean.backwardDefeqAttr Lean.classExtension Lean.Compiler.CSimp.ext Lean.Compiler.implementedByAttr
Lean.Compiler.inlineAttrs Lean.Compiler.specializeAttr Lean.Compiler.LCNF.baseExt Lean.Compiler.LCNF.ctorLayoutExt Lean.Compiler.LCNF.impureSigExt
Lean.Compiler.LCNF.impureTrivialStructureInfoExt Lean.Compiler.LCNF.impureTypeExt Lean.Compiler.LCNF.monoExt
Lean.Compiler.LCNF.monoTypeExt Lean.Compiler.LCNF.specExtension Lean.Compiler.LCNF.Specialize.specCacheExt
Lean.Compiler.LCNF.trivialStructureInfoExt Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt Lean.declRangeExt
Lean.defeqAttr Lean.deprecatedModuleExt Lean.docStringExt Lean.Elab.Command.commandElabAttribute Lean.Elab.macroAttribute
Lean.Elab.PartialFixpoint.eqnInfoExt Lean.Elab.Structural.eqnInfoExt Lean.Elab.Tactic.noFallbackAttr Lean.Elab.Tactic.tacticElabAttribute Lean.Elab.Term.elabAsElim Lean.Elab.Term.termElabAttribute
Lean.Elab.WF.eqnInfoExt Lean.exportedAxiomsExt Lean.extraModUses Lean.IR.declMapExt Lean.Linter.lintLogExt
Lean.Meta.completionBlackListExt Lean.Meta.congrKindsExt Lean.metaExt Lean.Meta.Ext.extExtension Lean.Meta.funIndInfoExt Lean.Meta.Grind.grindExt
Lean.Meta.instanceExtension Lean.Meta.matcherLikeExt Lean.Meta.Match.Extension.extension Lean.Meta.Monotonicity.monotoneExt Lean.Meta.simpExtension
Lean.Meta.Simp.simprocDeclExt Lean.Meta.sparseCasesOnInfoExt Lean.modPkgExt Lean.moduleDocExt Lean.namespacesExt
Lean.neverExtractAttr Lean.noConfusionExt Lean.noncomputableExt Lean.Parser.parserExtension Lean.projectionFnInfoExt
Lean.protectedExt Lean.regularInitAttr Lean.sparseCasesOnExt Lean.structureExt NistP.Kernel.dataExt Isa.Kernel.ruleExt NistP.Kernel.writings NistP.Small.Stage.kept NistP.Kernel.putAside Isa.sourceExt recExt
Lean.indirectModUseExt Lean.matchPatternAttr Lean.inheritDocStringExt Lean.methodSpecsAttr ext._@.NistP.Edge.Attr
reducibilityCore shell_const shell_fact shell_sel sineQueNon symbolFrequency
'''.split())
NOTATION = ['Standards.Basic', 'Standards.Fips197', 'Standards.Rfc8017']      # their scoped notation prints terms where it is opened
findings = []
home = lambda m, d=root: os.path.join(d, fresh.home(m))
path = lambda m: os.path.join(home(m), m.replace('.', '/') + '.lean')
short, full = lambda m: m.removeprefix('NistP.'), lambda m: 'NistP.' * (not fresh.home(m)) + m
mods = sorted(os.path.relpath(f, root)[:-5].replace('/', '.') for f in glob.glob(root + '/NistP/**/*.lean', recursive=True) if '/test/' not in os.path.relpath(f, root))
mods += re.findall(r'"(Isa\.[\w.]+)"', open(home('Isa') + 'lakefile.toml').read().split('name = "IsaBytes"')[0])      # its shared libraries hold these
imports = {}
for m in mods:      # the list grows by the modules of other notes
    imports[m] = re.findall(r'^(?:public )?import ((?:NistP|Isa|Standards|Forms|Theorems)\.\S+)', open(path(m)).read(), re.M)
    mods += [i for i in imports[m] if fresh.home(i) and i not in mods[-400:] and i not in imports and os.path.exists(path(i))]
sys.setrecursionlimit(100000)
apart = functools.cache(lambda m: m.startswith(('NistP.Small.', 'NistP.GoSmall.')) or any(map(apart, imports.get(m, []))))
every, mods = mods, [m for m in mods if not apart(m)]
away = stages.away() if root == build else set()
r = subprocess.run([lake, 'build', '--no-build'] + [m for m in every if away and m not in away], cwd=build, capture_output=True, text=True)
stale = set(re.findall(r'^- ((?:NistP|Isa|Standards|Forms|Theorems)\.\S+)$', r.stdout + r.stderr, re.M))


@functools.cache
def built(m):
    return m in away or m in imports and m not in stale and os.path.exists(os.path.join(home(m, build), '.lake/build/lib/lean', m.replace('.', '/') + '.olean')) and all(map(built, imports[m]))


def namespace(text):
    stack = []
    for kind, name in re.findall(r'^(?:noncomputable |public )?(namespace|section|end|mutual)\b[ \t]*(\S*)',
                                 re.sub(r'/-.*?-/', '', text, flags=re.S), re.M):
        if kind == 'end': stack = stack[:-1]
        else: stack.append(name if kind == 'namespace' else '')
    return ''.join(n + '.' for n in stack if n)


sources, words, texts = {}, {}, {}      # programs in assembly, the tables of asm_words, the readings of C
for m in mods:
    text, near = re.sub(r'/-.*?-/|--[^\n]*', '', open(path(m)).read(), flags=re.S), lambda f: os.path.realpath(os.path.join(os.path.dirname(path(m)), f))
    for x in re.finditer(r'^(x86_program|x86_text|a64_program|a64_text) (\S+)((?:\s+"[^"]*")+)', text, re.M):
        sources[namespace(text[:x.start()]) + x[2]] = (x[1], list(map(near, re.findall('"(.*?)"', x[3]))), m)
    for x in re.finditer(r'^asm_words (\S+) "(.*?)" "(.*?)"', text, re.M):
        words[namespace(text[:x.start()]) + x[1]] = (near(x[2]), x[3], m)
    for x in re.finditer(r'^(c_program|c_texts) (\S+)(?: like \[.*?\])?((?:\s+"(?:\\.|[^"\\])*")+)', text, re.M):
        s = [json.loads(y) for y in re.findall(r'"(?:\\.|[^"\\])*"', x[3])]
        texts[namespace(text[:x.start()]) + x[2]] = (s.pop(0) if x[1] == 'c_program' else None, list(map(near, s)), m)

PARTS = int(os.environ.get('AUDIT_PARTS', 1))      # processes that share the work; each takes about 8 GiB of its own


def lean(ms):
    if 'AUDIT_OUTPUT' in os.environ: return open(os.environ['AUDIT_OUTPUT']).read()      # .lake/audit.out of an earlier run
    json.dump([ms, [list(map(full, COMMANDS + ATTRIBUTES)), [[[p, [f, l]] for p, (f, l, m) in words.items() if m in set(ms)],
                    [[[p, [kind.startswith('a64'), fs]] for p, (kind, fs, m) in sources.items() if m in set(ms)], [[p, [sw, fs]] for p, (sw, fs, m) in texts.items() if m in set(ms)]]]]],
              open(os.path.join(build, '.lake', 'audit.json'), 'w'))
    f = os.path.join(root, 'tools-machine', 'Audit.lean')
    part = lambda i: subprocess.run([lake, 'lean', f, '--', '--run', f, '.lake/audit.json', str(i), str(PARTS)], cwd=build, capture_output=True, text=True,
                                    env=dict(os.environ, LEAN_NUM_THREADS='2'))      # more threads in one process are slower
    with concurrent.futures.ThreadPoolExecutor(PARTS) as pool: rs = list(pool.map(part, range(PARTS)))
    out = ''.join(r.stdout + re.sub('^', '| ', r.stderr, flags=re.M) + '\n' for r in rs)      # compiled code of the modules can write to the second stream (dbgTrace)
    if any(not r.stdout.endswith('\nDONE %d\n' % i) for i, r in enumerate(rs)): out = re.sub('^COUNT .*', '', out, flags=re.M)
    open(os.path.join(build, '.lake', 'audit.out'), 'w').write(out)
    return out


ok = [m for m in mods if built(m)]
findings += ['barred word in ' + m for m in every if re.search(BARRED + ('|' + META) * (short(m) not in COMMANDS) + ('|' + APART) * apart(m), re.sub(QUOTED.get(short(m).rstrip('0123456789'), '\0'), '', open(path(m)).read()))]
findings += ['a trigraph, a predefined name or a prefix after {evex} in ' + f for f in {f for k, fs, _ in sources.values() if k.startswith('x86') for f in fs if os.path.exists(f)}      # the parser refuses these too
             if re.search(r'\?\?|\{evex\}\s*\{|\b(WIN(32|64|NT)|TARGET_\w+|sun|i386|linux|unix)\b', re.sub(r'^/\*[\w .;]*\*/$', '', open(f).read(), flags=re.M))]      # a line of plain words that is all comment is passed over
findings += ['notation that is not scoped in ' + m for m in NOTATION if m in imports and re.search(r'unexpander|delab|(?<!scoped )\b(notation|infix[lr]?|prefix|postfix)\b', re.sub(r'(?s)/-.*?-/|--[^\n]*', '', open(path(m)).read()))]
findings += ['not built: ' + m for m in every if not built(m) and all(map(built, imports[m]))]
findings += ['missing: %s, imported by %s' % (i, m) for m in every for i in imports[m] if i not in imports]
while True:
    out = lean(ok)
    twice = re.search(r"import (\S+) failed, environment already contains '(\S+)' from (\S+)", out)
    if not twice: break
    findings.append('defined twice: %s, in %s and %s' % (twice[2], twice[1], twice[3]))
    gone = min((twice[1], twice[3]), key=lambda x: sum(x in v for v in imports.values()))
    above = functools.cache(lambda m: m == gone or any(map(above, imports[m])))
    ok = [m for m in ok if not above(m)]
count = re.search(r'^COUNT (.*)', out, re.M)
if not count: sys.exit(''.join('FINDING %s\n' % l for l in re.findall(r'^AUDIT (.*)', out, re.M)) or out[-3000:])
findings += [l for l in re.findall(r'^AUDIT (.*)', out, re.M) if l not in CHOSEN and not re.match(r'opaque \S+\.wrapped\._@\.Mathlib\.', l) and not re.match(r'(opaque|unsafe|implemented_by) (_private\.\S+\.)?(%s)' % PARTIAL, l)]
findings += ['a statement rests on the written value ' + c for c in set(re.findall(r'^UNDER (\S+)', out, re.M)) - {STEP}]      # valued, def_value: proofs check what they use of these
for m, exts in re.findall(r'^EXT (\S+) \[(.*)\]', out, re.M):
    findings += ['extension %s in %s' % (e, m) for e in exts.split(', ') if e and re.sub(r'^_private.*\.0\.|(?<=^ext\._@\.NistP\.Edge\.Attr)\..*', '', e) not in EXTENSIONS and not (m in NOTATION and e.endswith('.appUnexpanderAttribute'))]
compiled = set(re.findall(r'^COMPILED (?:NistP\.)?(\S+)', out, re.M))
findings += ['compiled evaluation in ' + full(m) for m in compiled - set(COMPILED)] + ['listed without a compiled evaluation: NistP.' + m for m in set(COMPILED) - compiled if 'NistP.' + m in imports]
findings += ['rests on a compiled evaluation: ' + n for n, l in re.findall(r'^STATUS (\S+) \d+ \[(.*)\]$', out, re.M) if '._native.' in l and short(n) not in RESTING]
same = set(re.findall(r'^SAME (\S+) true$', out, re.M))
findings += ['not the same when read again: ' + p for p, (_, _, m) in (sources | texts).items() if m in set(ok) and p not in same]
findings += ['not the data of its file: ' + p for p, (_, _, m) in words.items() if m in set(ok) and not re.search(r'^WORDS %s true$' % re.escape(p), out, re.M)]
again = {(m, f) for _, fs, m in (sources | texts).values() for f in fs} | {(m, f) for f, _, m in words.values()}
for m, f, size, total in re.findall(r'^SOURCE (\S+) (\S+) (\d+) (\d+)', out, re.M):      # what the parsers recorded when the modules were built (Isa/Source.lean) against the files now
    if '/target/' in f: continue      # written during the build from the job file, which is recorded too
    data = open(os.path.join(root, f), 'rb').read() if os.path.exists(os.path.join(root, f)) else b''
    if (len(data), int.from_bytes(data, 'big') % (2 ** 55 - 55)) != (int(size), int(total)): findings.append('not the file that was read, in ' + m)
    if f.endswith(('.S', '.c', '.h')) and (m, os.path.realpath(os.path.join(root, f))) not in again: findings.append('not read again: %s, in %s' % (f, m))
lengths = lambda files: {v for f in files for v in re.findall(r'^\s*#\s*@\s*vl\s+(\w+)', open(f).read(), re.M)}      # of SVE's vectors
findings += ['two vector lengths: %s in %s' % (p, m) for p, (k, fs, m) in sources.items() if k.startswith('a64') and m in set(ok) and len(lengths(fs)) > 1]
if '--cross' in sys.argv:      # the programs in C against the trees of clang and gcc
    jobs = [[p, sw, fs] for p, (sw, fs, m) in texts.items() if sw is not None and m in set(ok)]
    json.dump(jobs, open(os.path.join(build, '.lake', 'cross.json'), 'w'))
    said = subprocess.run([sys.executable, root + '/tools-machine/edge_cross.py', '--jobs', os.path.join(build, '.lake', 'cross.json')], capture_output=True, text=True).stdout
    findings += ['the compiler reads otherwise, or was not run: ' + p for p, _, _ in jobs if not re.search(r'^%s agrees' % re.escape(p), said, re.M)]
print('%d of %d modules; %s' % (len(ok), len(mods), count[1]))
print('partial definitions under compiled evaluations:', *sorted(re.findall(r'^PARTIAL (\S+)', out, re.M)))
print(''.join('FINDING %s\n' % f for f in sorted(set(findings))), end='')
sys.exit(bool(findings))
