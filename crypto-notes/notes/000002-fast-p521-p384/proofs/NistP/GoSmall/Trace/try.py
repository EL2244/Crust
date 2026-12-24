#!/usr/bin/env python3
"""try.py PACKAGE FORM[:FILE,..].. (in the Lean package, after a build): states the theorems of Files/FORM on another text of the package, with the constants as they are,
and lets compiled code do what the kernel does in the build.  A test of the interpreter and the checks, no proof.  Prints the blocks that no run enters in functions that are entered; fails at the first refusal."""
import os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__))
HEAD = '''import NistP.GoSmall.Trace.Signer
import NistP.GoSmall.Trace.Link.Forms
import NistP.GoSmall.Seam.Tidied
import NistP.GoSmall.Check.SsaTry
import NistP.GoSmall.Check.TraceFind
open NistP.GoSmall NistP.GoSmall.Trace
instance : Inhabited Book := ⟨⟨.const (.const default 5) 14, 0, .const 0 9, .const (.const [] 5) 15⟩⟩
unsafe def bookImpl (L : Ways) (keep : List Src) (inputs : List Nat) (t : Tree) (E : Sig (Option Poly) DT → RTree DT) : Book := ((unsafeIO (findBook L keep inputs t E)).toOption).getD default
@[implemented_by bookImpl] opaque book (L : Ways) (keep : List Src) (inputs : List Nat) (t : Tree) (E : Sig (Option Poly) DT → RTree DT) : Book
theorem bookFits {L keep out inputs t E} (h : check L (book L keep inputs t E) keep out inputs t E = true) : ∃ T, check L T keep out inputs t E = true := ⟨_, h⟩
macro "try_decide" : tactic => `(tactic| first | exact ⟨by first | exact ⟨_, .inl rfl⟩ | exact ⟨_, .inr rfl⟩, bookFits (by native_decide)⟩ | native_decide)
axiom trusted {P d s t} : Ssa.Follows P d s t
macro "trial " x:ident " : " P:term ", " s:term ", " d:num : command =>
  `(def $x : Tree := ((Ssa.tryRun $P $s $d).toOption.map (·.1)).getD .more
    theorem $(Lean.mkIdent (x.getId ++ `follows)) : Ssa.Follows $P (if $d = 0 then none else some $d) $s $x := trusted
    #eval show IO Unit from do IO.println s!"traced {" ".intercalate (← IO.ofExcept (Ssa.tryRun $P $s $d)).2}")
'''
with tempfile.TemporaryDirectory(dir='.lake') as t:
    shutil.copytree(here, t + '/T', ignore=shutil.ignore_patterns('Files', 'Forms', 'Runs', 'Good', 'Ssa', 'Ends'))
    for form, _, files in (a.partition(':') for a in sys.argv[2:]):
        r = subprocess.run([sys.executable, t + '/T/gen.py', os.path.realpath(sys.argv[1]), form], capture_output=True, text=True)
        if r.returncode: sys.exit('refused by the dumper: ' + ' '.join(r.stderr.split())[:300])
        seen, text = set(), HEAD
        def take(m):      # a generated module after those that it imports
            global text
            if m in seen or not re.match(r'(Files|Forms|Runs|Good|Ssa)/', m): return
            seen.add(m)
            src = open(f'{t}/T/{m}.lean').read()
            for i in re.findall(r'^import NistP\.GoSmall\.Trace\.(\S+)', src, re.M): take(i.replace('.', '/'))
            src = re.sub(r'^(import|set_option kernel|follow_).*\n', '', src, flags=re.M)
            text += src.replace('outside_value; ', '').replace('tree_decide', 'try_decide').replace('tidy_decide', 'native_decide').replace('kernel_decide', 'rfl').replace('\ndef_value ', '\ndef ').replace('\nfollow ', '\ntrial ')
        for f in files.split(',') if files else sorted((f[:-5] for f in os.listdir(f'{t}/T/Files/{form}')), key=lambda f: (f == 'WholeVerify', f == 'PublicComb', f not in ('EcdhOnce', 'Nonce', 'PeerComb', 'Sign', 'VerifyOnce'), 'Whole' in f or 'Comb' in f or f in ('Spared', 'Stays'), f)):
            text += f'#eval IO.println "file {f}"\n'; take(f'Files/{form}/{f}')
        text += f'#eval IO.println s!"blocks {{" ".intercalate ((Ssa.blocks {form}.linked).map (·.1))}}"\n'
        open(t + '/try.lean', 'w').write(text)
        entered = set()
        p = subprocess.Popen(['timeout', '3600', 'lake', 'lean', t + '/try.lean'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', start_new_session=True)
        for l in p.stdout:
            if l.startswith('traced '): entered |= set(l.split())
            elif l.startswith('blocks '): print('dead', *(b for b in l.split()[1:] if b not in entered and b.split('#')[0] + '#0' in entered))
            elif l.startswith('file '): f = l.split()[1]
            elif 'unknownIdentifier' in l or 'error' in l and int(re.search(r'try.lean:(\d+)|$', l)[1] or 99) <= HEAD.count('\n'): os.killpg(p.pid, 9); sys.exit('failed: ' + l)      # the tool itself is broken
            elif 'error' in l and 'try.lean:' in l: os.killpg(p.pid, 9); sys.exit('refused, %s:%s: %s' % (form, f, l.split('error', 1)[1].strip(': \n') + ' ' + p.stdout.read(200).replace('\n', ' ')))
        if p.wait() == 124: sys.exit(f'refused, {form}: no end after {f}')
        if p.wait(): sys.exit(f'failed: {form}:{f}, status {p.returncode} after {l[:200]}')
