"""Writes the Lean files of a stage file (see stage.py)."""
import json, hashlib, os, re, textwrap


def camel(s):
    return ''.join(w[:1].upper() + w[1:] for w in re.split('[-_]', s))


def module(path):
    p = os.path.abspath(path).split(os.sep)
    return '.'.join(p[len(p) - 1 - p[::-1].index('NistP'):])


def wrap(s, ind='    '):
    return ('\n' + ind).join(textwrap.wrap(s.replace(' ^ ', '^').replace(', ⟨', ',~⟨').replace(' - 1', '~-~1'), 108,
                                           break_long_words=False, break_on_hyphens=False)).replace('~', ' ').replace('^', ' ^ ')


def side(S, name, s, inferred, what):
    n = lambda c: S.lnum(c, 'pow2 %d').replace(' ', '~')
    rg = lambda r: '⟨%s, %s⟩' % (n(r[0]), n(r[1]))
    fe = lambda e: '[%s]' % ', '.join('(%d,~%s)' % (i, n(w)) for i, w in e)
    rs = dict(inferred)
    rs.update(s.range)
    doc = ''.join('\n* %s: %s' % (a, wrap(' '.join(s.places[i % 2**24] if s.places else str(i) for i, _ in e), '  ')) for a, e, _ in s.elems)
    ws = [(i, r) for i, r in sorted(rs.items()) if r != S.FULL or name == 'out']
    words, t = '[%s]' % ', '.join('(%d, %s)' % (i, rg(r)) for i, r in ws), ''
    if len(s.elems) > 24:       # long sides: formats and ranges get names
        shape = lambda e: tuple((i - e[0][0], w) for i, w in e)
        shapes = list(dict.fromkeys(shape(e) for e in [e for e, _ in s.sums] + [e for _, e, _ in s.elems] if min(shape(e))[0] == 0))
        rngs = list(dict.fromkeys([r for _, r in ws] + [r for _, r in s.sums]))
        for k, x in enumerate(shapes):
            t += 'def %sFe%d (i : Nat) : Fe := [%s]\n' % (name, k, wrap(', '.join('(i + %d,~%s)' % (i, n(w)) for i, w in x)))
        t += ''.join('def %sRng%d : Rng := %s\n' % (name, k, wrap(rg(r))) for k, r in enumerate(rngs)) + '\n'
        plain, rg = fe, lambda r: '%sRng%d' % (name, rngs.index(r))
        fe = lambda e: '%sFe%d~%d' % (name, shapes.index(shape(e)), e[0][0]) if shape(e) in shapes else plain(e)
        runs = []
        for i, r in ws:
            if runs and runs[-1][0] + runs[-1][1] == i and runs[-1][2] == r:
                runs[-1][1] += 1
            else:
                runs.append([i, 1, r])
        words = ' ++ '.join("(List.range'~%d~%d).map~(·,~%s)" % (i, k, rg(r)) for i, k, r in runs) or '[]'
    t += '/-- %s%s -/\ndef %s : Side where\n' % (what, doc.replace('[', '\\['), name)
    t += '  words := %s\n' % wrap(words)
    t += '  sums := [%s]\n' % ',\n    '.join(wrap('(%s, %s)' % (fe(e), rg(r))) for e, r in s.sums)
    t += '  elems := [%s]\n' % ',\n    '.join(wrap(fe(e)) for _, e, _ in s.elems)
    if s.rels:
        t += '  rels := [%s]\n' % ',\n    '.join(wrap('(%s, %s)' % (S.lean(e, 'pow2 %d'), rg(r))) for e, r in s.rels)
    if s.dvds:
        t += '  dvds := [%s]\n' % wrap(', '.join('(%s, %s)' % (S.lean(e, 'pow2 %d'), n(d)) for e, d in s.dvds))
    return t + '\n'


def ring(S, e, names):
    t = e[0]
    r = lambda x: ring(S, x, names)
    if t == 'c':
        return '((%s : ℤ) : R)' % S.lnum(e[1])
    if t == 'v':
        return names[e[1]]
    if t == 'neg':
        return '(-%s)' % r(e[1])
    if t == 'sq':
        return '(%s * %s)' % (r(e[1]), r(e[1]))
    return '(%s %s %s)' % (r(e[1]), t, r(e[2]))


def written(cert, inc, m):
    """the program of a certificate, written out, and the certificate and the statement over it"""
    def e(x):
        (k, a), = x.items()
        return '.%s %s' % (k, ' '.join('(%s)' % (e(a[y]) if isinstance(a[y], dict) else a[y]) if isinstance(a[y], dict) or a[y] < 0 else str(a[y]) for y in 'icab' if y in a))
    p = json.load(open(cert))['prog']
    return ('/-- The program that the code follows. -/\ndef prog : Slp where\n  nIn := %d\n  lines := [%s]\n  outs := [%s]\n\n'
            'def cert : Cert := { Cert.ofText (include_str "%s") with prog := prog }\n\ndef spec : Spec := ⟨%s, inp, out, prog⟩\n\n') % (
        p['nIn'], ','.join('\n    ' + wrap(e(x), '      ') for x in p['lines']), wrap(', '.join(map(str, p['outs']))), inc, m)


def chain(S, st):
    apps, res = st.chain()
    rows = []
    for fid, (n, lines, outs), args, lhs in apps:
        f = S.formula(fid)[4] + '.prog' if fid else '⟨%d, [%s], [%d]⟩' % (n, S.lean(lines[0]), n)
        rows.append('    -- %s\n    (%s, [%s])' % (' '.join(lhs), f, wrap(', '.join(S.lean(a) for a in args), '      ')))
    t = 'def chain : Chain where\n  nIn := %d\n  apps := [\n%s]\n  outs := [%s]\n\n' % (
        len(st.i.elems), ',\n'.join(rows), wrap(', '.join(S.lean(e) for e in res)))
    # the chain as a list of equations
    names, seen = [], {}
    for x in [a for a, _, _ in st.i.elems] + [x for a in apps for x in a[3]]:
        seen[x] = seen.get(x, 0) + 1
        names.append('«%s»' % (x if seen[x] == 1 else '%s_%d' % (x, seen[x])))
    k = len(st.i.elems)
    ins, eqs, proof = names[:k], [], []
    for j, (fid, (n, lines, outs), args, lhs) in enumerate(apps):
        new = names[k:k + len(lhs)]
        if fid:
            a = [ring(S, x, names) for x in args]
            eqs.append('%s.prog.eval [%s] = [%s]' % (S.formula(fid)[4], ', '.join(a), ', '.join(new)))
            proof.append('  obtain ⟨%s, e%d⟩ := %s.shape (𝔽 := R) %s' % (', '.join(new), j, S.formula(fid)[4], ' '.join(a)))
        else:
            e = ring(S, lines[0], [names[x[1]] for x in args])
            eqs.append('%s = %s' % (new[0], e))
            proof.append('  obtain ⟨%s, e%d⟩ : ∃ x! : R, x! = %s := ⟨_, rfl⟩' % (new[0], j, e))
        k += len(lhs)
    new = names[len(ins):]
    t += '/-- The chain as equations. -/\ntheorem steps {R : Type} [CommRing R] (%s : R) :\n    ∃ %s : R,\n    %s ∧\n    chain.eval [%s] = [%s] := by\n' % (
        wrap(' '.join(ins)), wrap(' '.join(new)), ' ∧\n    '.join(wrap(e, '      ') for e in eqs), wrap(', '.join(ins)),
        wrap(', '.join(names[e[1]] for e in res)))
    t += '\n'.join(wrap(p, '    ') for p in proof)
    t += '\n  refine ⟨%s, %s, Chain.eval_of_run ?_⟩\n  unfold chain\n' % (wrap(', '.join(new)), wrap(', '.join('e%d' % j for j in range(len(apps)))))
    for j, a in enumerate(apps):
        t += '  refine .%s e%d (by kernel_rfl) ?_\n' % ('step' if a[0] else 'line', j)
    return t + '  show _ = _\n  kernel_rfl\n\n'


def digest(paths):
    """a line that changes with the files that the module reads, so that it is built again"""
    h = hashlib.sha256(b''.join(open(p, 'rb').read() for p in paths if os.path.exists(p)))
    return '-- Digest of the files that are read: %s\n' % h.hexdigest()[:16]


def secret(con, name):
    """no input of the contract is declared public"""
    here = False
    for w in map(str.split, open(con)):
        if w[:1] == ['contract']:
            here = w[1] == name
        elif here and w[:1] == ['pub']:
            return len(w) == 1
    return False


def mxcsr(con, name):
    """the value of MXCSR that the contract asks at its entry, if any"""
    here = False
    for w in map(str.split, open(con)):
        if w[:1] == ['contract']:
            here = w[1] == name
        elif here and w[:1] == ['pre']:
            return next((x[6:] for x in w if re.fullmatch('mxcsr=0x[0-9a-f]+', x)), None)


def put(path, text):
    if not os.path.exists(path) or open(path).read() != text:
        open(path, 'w').write(text)


def checked(S, s, base, m, fn, name, value, some):
    """in the kernel, on a function that is made from fn and written out"""
    t = 'written compiled %s : Fn := %s\n\ntheorem %s_eq : %s := by kernel_decide\n\n' % (name, value, name, some)
    t += 'cert_kernel cert "%s/%s.cert" %s inp out [] %s\n\n' % (base, s.name, m, name) + chain(S, s)
    return t + 'theorem ok : cert.check %s inp out [] %s chain = true :=\n  Cert.check_of_words cert.words (by decide +kernel)\n\n' % (m, name)


def unsaturated(S, s, base, m, fn):
    """a function of a table whose instructions may saturate (Arith/Whole)"""
    return checked(S, s, base, m, fn, 'plain', 'Whole.norm ' + fn, 'Whole.normal %s plain = true' % fn) + \
        'theorem refines (F : Calls) : Refines %s inp out (%s.eval F) (%s.Pre F) chain.eval :=\n  Whole.refines plain_eq ok F\n\nend %s\n\n' % (m, fn, fn, s.name)


def lanes(S, s, base, m, dec, ns, names, fn=None):
    """a stage on halves of words (Arith/Lanes.lean): a whole function without calls"""
    ps = lambda d: wrap(', '.join('(%d,~.%s)' % (i, ('word', 'lo', 'hi')[k]) for i, k in d.parts()[1]))
    t = '/-- The parts of the words of the contract that the sides number. -/\ndef ins : List (Nat × Lanes.Part) := [%s]\n\n' % ps(s.i)
    if fn and dec != 'native_decide':
        t += 'def outs : List (Nat × Lanes.Part) := [%s]\n\n' % ps(s.o)
        t += checked(S, s, base, m, fn, 'lifted', '(Lanes.lift %s ins outs).getD default' % fn, 'Lanes.Tab.lifts %s ins outs lifted = true' % fn)
        return t + 'theorem refines (F : Calls) : Lanes.Refines %s ins outs inp out (%s.eval F) chain.eval :=\n  Lanes.Tab.refines lifted_eq ok F\n\nend %s\n\n' % (m, fn, s.name)
    t += 'def outs : List (Nat × Lanes.Part) := [%s]\n\ndef lifted : Fn := (Lanes.lift code.%s.fn ins outs).getD default\n\n' % (ps(s.o), s.name)
    t += 'def cert : Cert := Cert.ofText (include_str "%s/%s.cert")\n\n' % (base, s.name) + chain(S, s)
    t += 'theorem ok : ((Lanes.lift code.%s.fn ins outs).isSome && cert.check %s inp out [] lifted chain) = true :=\n  by %s\n\n' % (s.name, m, dec)
    t += 'theorem refines (F : Calls) : Lanes.Refines %s ins outs inp out (code.%s.fn.eval F) chain.eval :=\n  Lanes.Refines.of ok F\n\n' % (m, s.name)
    if fn:      # a function of a table
        return t.replace('code.%s.fn' % s.name, fn) + 'end %s\n\n' % s.name
    doc = wrap(' '.join(s.doc) or 'the code at %s computes the stated program on residues, within the stated ranges.' % s.label, '')
    t += '/-- %s -/\ntheorem routine {env : Env} (hl : Loaded env %s.prog) :\n    Lanes.Routine env %s.prog "%s" code.%s.c %s ins outs inp out chain.eval :=\n' % (
        doc, ns, ns, s.label, s.name, m)
    t += '  .of (by %s) (code.%s.valid hl) (pre %d _ rfl) (refines calls)\n\n' % (dec, s.name, names.index(s.name))
    return t + 'end %s\n\n' % s.name


def write(S, f, out, base):
    head = '-- Generated by tools-machine/stage.py from %s. Do not edit.\n' % os.path.basename(f.path)
    name = camel(base)
    ns = f.namespace or module(os.path.join(out, name))
    rel = lambda p: os.path.relpath(os.path.realpath(p), os.path.realpath(out))
    names = [s.name + x for s in f.stages if s.fn == s.name
             for x in (['_1', '_2'] if s.entry else ['_1', '_0', '_t', '_f'] * s.merge + [''])]
    data = lambda x: os.path.join(out, base, x)
    ker = ' kernel' * f.kernel
    dec = 'decide +kernel' if f.kernel else 'native_decide'
    if f.code:          # module and namespace of functions defined elsewhere
        cmod, fn, idt = f.code[0], lambda s: '%s.%s' % (f.code[1], s.label), lambda s: '%s.%s.id' % (f.code[1], s.label)
    else:
        cmod, fn, idt = module(os.path.join(out, name + 'Code')), lambda s: 'code.%s.fn' % s.fn, lambda s: 'code.%s.id' % s.fn
        abi = any(s.entry for s in f.stages)
        a64 = any(open(p).read().startswith('#include "fastp_asm_a64.h"') for p in f.files)     # AArch64 files: a64_program, abi_extract64
        t = head + digest(f.files + [data('code.con'), data('code.fn')] + [data('code.abi64')] * (abi and a64)) + \
            ('import Isa.A64.AbiExtract\nimport Isa.A64.AbiJobsSound\nimport Isa.A64.LayerSound\n' if a64 else 'import Mathlib.Data.Nat.ModEq\nimport Isa.AbiExtract\n') * abi
        t += 'import Isa.Sym.KernelCheck\n' * f.kernel
        t += 'import Isa.Sym.Extract\nimport NistP.Machine.Compiled\nimport NistP.Word.Table\n\n%snamespace %s\nopen Isa Isa.Core Isa.X86 Isa.Sym\n\n' % (
            'set_option maxRecDepth 1000000\n\n' * f.kernel, ns)
        t += '%s prog %s\n\n%ssym_extract code prog "%s/code"%s\n\n' % ('a64_program' if a64 else 'x86_program',
            ' '.join('"%s"' % rel(p) for p in f.files), 'x86_trie prog\n\n' * f.kernel, base, ker)
        t += ('abi_extract64 code prog "%s/code"\n\n' % base if a64 else 'abi_extract code prog "%s/code"%s\n\n' % (base, ker)) * abi
        t += 'def table : Word.Table := [%s]\n\n' % wrap(', '.join('some code.%s.fn' % n for n in names))
        t += '/-- The meaning of the functions. -/\ndef calls : Calls := Word.close ⟨fun _ _ => [], fun _ _ => True⟩ 0 table\n\n'
        t += 'theorem implements : Word.Implements calls table := Word.close_implements _ _ (by %s)\n\n' % dec
        total = not any(l.startswith('assert') for l in open(data('code.fn')))
        if total:
            t += 'theorem pre (i : Nat) (f : Fn) (h : table[i]? = some (some f)) (x : List W) : f.Pre calls x :=\n' \
                 '  (implements i f h x).2.1 (implements.pre_all (by %s) (by %s)\n' \
                 '    (fun j hj y => by unfold calls; rw [(Word.close_open _ _ j hj).2]; trivial) i x)\n\n' % (dec, dec)
        t += 'end %s\n' % ns
        put(os.path.join(out, name + 'Code.lean'), t)
    by = {s.name: s for s in f.stages}
    by.update({n: S.Stage(n, n) for n in names if n not in by})

    def deps(s, arith):
        r = []
        arith = arith and not s.by
        us = f.calls(s) if arith else s.uses or [w for l in s.job if l.startswith('use ') for w in l.split()[1:]]
        for u in us:
            r += [x for x in deps(by[u], arith) + [u] if x not in r]
        return r + [s.name + '_t', s.name + '_f'] * s.merge
    mods = sorted({S.formula(a[0])[3] for s in f.stages if s.body for a in s.chain()[0] if a[0]})
    big = any(os.path.getsize(c) > 200000 for c in (data(s.name + '.cert') for s in f.stages) if os.path.exists(c))
    made = f.kernel and f.code and any(s.halves() or s.whole for s in f.stages)
    big = big or made
    mods += ['NistP.Kernel.Written'] * bool(made) + ['NistP.Kernel.For.ArmLift'] * bool(made and any(s.halves() for s in f.stages)) + ['NistP.Arith.Whole.Link'] * any(s.whole and not s.lanes for s in f.stages)
    t = head + digest([data(s.name + '.cert') for s in f.stages])
    t += ''.join('import %s\n' % m for m in ['NistP.Arith.Chunks' if big else 'NistP.Arith.CertElab'] * f.kernel + [cmod, 'NistP.Arith.CertSound', 'NistP.Spec.Params'] + ['NistP.Arith.LanesLink'] * any(s.halves() for s in f.stages) + mods + sorted({s.by[0] for s in f.stages if s.by}))
    t += '\nset_option maxRecDepth %d\nset_option maxHeartbeats 4000000\nset_option exponentiation.threshold 600\nset_option linter.unusedVariables false\n\nnamespace %s\nopen Isa Isa.Core Isa.X86 NistP.Arith\n\n' % (
        1000000 if f.kernel else 8000, ns)
    for s in f.stages:
        cert = os.path.join(out, base, s.name + '.cert')
        if s.by:
            t += 'namespace %s\n\ndef spec : Spec := %s\n\ntheorem holds (F : Calls)%s :\n    spec.Holds (%s.eval F) (%s.Pre F) :=\n  %s\n\nend %s\n\n' % (
                s.name, s.by[1], ''.join('\n    (h_%s : Exact F %s %s)' % (u, idt(by[u]), fn(by[u])) for u in deps(s, True)),
                fn(s), fn(s), wrap(s.by[2]), s.name)
            continue
        if s.m is None or not os.path.exists(cert):
            continue
        inferred = {}
        for l in open(os.path.join(out, base, s.name + '.spec')):
            w = l.split()
            if w[:2] == ['out', 'range']:
                inferred[int(w[5])] = (S.num(w[2]), S.num(w[3]))
        m = S.LEANMOD[s.mod]
        t += 'namespace %s\n\n' % s.name + side(S, 'inp', s.i, {}, 'The input words.') + side(S, 'out', s.o, inferred, 'The result words.')
        if s.halves():
            t += lanes(S, s, base, m, dec, ns, names, fn(s) if f.code else None)
            continue
        if s.whole:
            t += unsaturated(S, s, base, m, fn(s))
            continue
        cs = f.calls(s)
        cl = '[%s]' % ', '.join('(%s, %s.spec)' % (idt(by[u]), u) for u in cs)
        if f.kernel or s.body:
            t += 'cert_kernel cert "%s/%s.cert" %s inp out %s %s' % (base, s.name, m, cl, fn(s)) if f.kernel and big else \
                'cert_literal cert "%s/%s.cert"' % (base, s.name) if f.kernel else \
                'def cert : Cert := Cert.ofText (include_str "%s/%s.cert")' % (base, s.name)
            t += '\n\ndef spec : Spec := ⟨%s, inp, out, cert.prog⟩\n\n' % m
            t += chain(S, s) if s.body else '/-- The program that the code follows. -/\ndef prog : Slp := cert.prog\n\n'
        else:
            t += written(cert, '%s/%s.cert' % (base, s.name), m)
        g = 'chain' if s.body else 'prog'
        cs = f.calls(s)
        t += 'theorem ok : cert.check%s %s inp out %s %s%s = true :=\n  %s\n\n' % (
            'Words' * (not s.body), m, cl, fn(s), ' chain' * bool(s.body), 'by ' + dec if not (f.kernel and big) else
            'Cert.check_of_words cert.words (by decide +kernel)' if s.body else 'cert.words')
        hyp = ''.join('\n    (h_%s : Exact F %s %s)' % (u, idt(by[u]), fn(by[u])) for u in deps(s, True))
        hc = 'calls_nil'
        for u in reversed(cs):
            hc = '(calls_cons ((%s.holds F%s).exact h_%s) %s)' % (u, ''.join(' h_' + x for x in deps(by[u], True)), u, hc)
        t += 'theorem holds (F : Calls)%s :\n    spec.Holds (%s.eval F) (%s.Pre F) :=\n  Cert.holds%s ok F %s\n\n' % (
            hyp, fn(s), fn(s), '_words' * (not s.body), hc)
        t += 'theorem refines (F : Calls)%s :\n    Refines %s inp out (%s.eval F) (%s.Pre F) %s.eval :=\n  %s\n\n' % (
            hyp, m, fn(s), fn(s), g, 'Cert.refines ok F ' + hc if s.body else '(Cert.holds_words ok F %s).refines' % hc)
        if not f.code and s.fn == s.name:
            imp = lambda u: '(implements %d _ rfl)' % names.index(u)
            valid = '(code.%s.valid hl%s)' % (s.name, ''.join(
                ' ⟨fun x => (%s x).1, fun x => (%s x).2.1⟩' % (imp(u), imp(u)) for u in deps(s, False)))
            ref = '(refines calls%s)' % ''.join(' ' + imp(u) for u in deps(s, True))
            doc = wrap(' '.join(s.doc) or 'the code at %s computes the stated program on residues, within the stated ranges.' % s.label, '')
            if not s.o.elems:
                doc = doc.rstrip('.') + '.\nStated: under its contract, the result words lie in the listed ranges for input words in the listed ranges; nothing is stated of their values.'
            elif s.doc:      # the words of the stage file name the purpose
                doc = doc.rstrip('.') + '.\nStated: under its contract, the code computes the listed program on residues, for inputs in the listed ranges and congruences.'
            else:
                doc += '\nIt is stated under its contract.'
            if mxcsr(data('code.con'), s.name):
                doc += '\nMXCSR is %s at the entry.' % mxcsr(data('code.con'), s.name)
            whole = total and re.fullmatch(r'\w+', s.label) and not any(l.startswith('stop') and l != 'stop ret' for l in s.job)
            t += '%stheorem computes {env : Env} (hl : Loaded env %s.prog) :\n    Arith.Computes env %s.prog code.%s.c %s inp out %s.eval :=\n  .of %s %s\n\n' % (
                '' if whole else '/-- STATUS: %s -/\n' % doc, ns, ns, s.name, m, g, valid, ref)
            if whole:
                t += '-- CERT %s %s correct,%ssafe %s.%s.routine\n' % (
                    s.label, 'formula' if any(r.startswith('call') for _, r in s.body) else 'kernel',
                    'constant-time,' * secret(data('code.con'), s.name), ns, s.name)
                t += '/-- STATUS: %s -/\ntheorem routine {env : Env} (hl : Loaded env %s.prog) :\n    Routine env %s.prog "%s" code.%s.c %s inp out %s.eval :=\n' % (
                    doc, ns, ns, s.label, s.name, m, g)
                t += '  .of (by %s) %s (pre %d _ rfl) %s\n\n' % (dec, valid, names.index(s.name), ref)
        t += 'end %s\n\n' % s.name
    put(os.path.join(out, name + '.lean'), t + 'end %s\n' % ns)
    for x in ('jobs', 'specs', 'chains', 'parts', 'code.probes'):
        if os.path.exists(os.path.join(out, base, x)):
            os.remove(os.path.join(out, base, x))
