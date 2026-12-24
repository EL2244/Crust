#!/usr/bin/env python3
"""Seeds faults into the routines for the challenge; the search or the check (run compiled) must refuse each. Run in lean/."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TEST = '''import TCB.Observer
import Proof.Sample.Ball.Command
open Isa Isa.Core Isa.X86 Isa.Sym PQ.Sample PQ.Sample.Ball
%s_program prog "%s" seen_by PQ.observer
#eval show IO Unit from do
  let (a, s) := (%s, "%s")
  let e := (prog.labels.lookup s).get!
  let .ok F := find a prog e (prog.labels.lookup s!"L{s}_next").get! | IO.println "refused"
  let go := ways a (cfgOf prog (Trie.ofList prog.code)) (SMem.init prog.data)
  let all := F.r.all a
  let ok := go F.last all F.plan (lastOk F.r F.offs F.shared) && go F.last all F.plan (entriesOk F.r F.offs F.shared F.cones 0) &&
    (F.loops.zip [39, 49, 60]).all fun (l, tau) => go l.cut all l.plan (endOk l.ends) &&
      go l.cut all l.plan (turns tau F.r l.cut F.last l.conds l.shared l.cones (256 - tau) tau) &&
      (l.calls.zip [136, 272]).all fun (c, len) =>
        go (callCut ⟨a, len, tau⟩ e) (callIns ⟨a, len, tau⟩) c.1 (callOk ⟨a, len, tau⟩ F.r l.cut)
  IO.println (if ok then "ACCEPTED" else "refused")
'''
X = [('none', '', ''), ('first byte', r'leaq 8\(', 'leaq 7('), ('end test', r'jae (\S+_done)', r'ja \1'), ('greatest', 'vpminub', 'vpmaxub'),
     ('last step', r'cmpq \$256', 'cmpq $255'), ('step', r'sbbq \$-1', 'sbbq $-2'), ('signs', r'vpbroadcastw 2\(', 'vpbroadcastw 4('),
     ('shift', r'vpsllw \$8', 'vpsllw $7'), ('store', r' 96\(%rdi', ' 104(%rdi'), ('value', r'movl \$1, %eax', 'movl $2, %eax')]
A = [('none', '', ''), ('first byte', r'(add x1, x1, )#8', r'\1#7'), ('end test', r'b\.hs', 'b.hi'), ('greatest', 'umin', 'umax'),
     ('last step', r'(cmp x\d+, )#256', r'\1#255'), ('step', r'(cinc .*), ls', r'\1, lo'), ('pointer', r'\], #1\n', '], #2\n'),
     ('halves', r'zip2', 'zip1'), ('store', r', #96\]', ', #112]'), ('start', r'#255', '#254')]

def run(job):
    path, arch, name, (what, old, new), k = job
    text = Path(path).read_text()
    a = text.index('FASTP_LOCAL ' + name); b = text.index('FASTP_END ' + name)
    body, n = re.subn(old, new, text[a:b], count=1) if old else (text[a:b], 1)
    assert n == 1, (name, what)
    bad, test = Path(path).with_name(f'fault{k}.S'), Path(f'Fault{k}.lean')
    bad.write_text(text[:a] + body + text[b:])
    test.write_text(TEST % (arch, bad, 'true' if arch == 'a64' else 'false', name))
    out = subprocess.run(['lake', 'lean', str(test)], capture_output=True, text=True).stdout
    bad.unlink(); test.unlink()
    return name, what, out.strip() if out.strip() in ('ACCEPTED', 'refused') else 'ERROR ' + out[:200]

jobs = [(f'../code/asm/x86_64/dsa_{t}.S', 'x86', f'fastpq_dsa_challenge_{t}', f) for t in ('avx2', 'avx512y') for f in X]
jobs += [('../code/asm/aarch64/dsa_sample_neon.S', 'a64', 'fastpq_dsa_challenge_neon', f) for f in A]
with ThreadPoolExecutor(6) as pool:
    res = list(pool.map(run, [j + (k,) for k, j in enumerate(jobs)]))
for r in res:
    print(*r)
faults, controls = [said == 'refused' for _, what, said in res if what != 'none'], [said == 'ACCEPTED' for _, what, said in res if what == 'none']
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
