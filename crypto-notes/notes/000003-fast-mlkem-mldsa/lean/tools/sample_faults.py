#!/usr/bin/env python3
"""Seeds faults in the samplers. Each must be refused twice: with the certificate of the sound routine, and with the one that the
search finds for the faulty routine. Run in lean/ after building Proof.Sample.Command and Proof.Sample.Shapes."""
import concurrent.futures, glob, os, re, subprocess, sys

# name, routine, pattern, replacement; the first match in the routine, or after a data label (label:)
FAULTS = [
    ('q too large', 'dsa_sample_avx2', r'35993616950222849', '35993616950222850'),
    ('q too large in the fast path', 'dsa_sample_avx2', r'35993612655255552', '35993612655255553'),
    ('24 bits kept', 'dsa_sample_avx2', r'36028792732385279', '36028792740773887'),
    ('table entry', 'dsa_sample_avx2', r'Ldsa_avx2_gather:0x1, 0x3,', '0x1, 0x2,'),
    ('fast count', 'dsa_sample_avx2', r'addq \$32,', 'addq $31,'),
    ('fast path too late', 'dsa_sample_avx2', r'cmpq \$224,', 'cmpq $250,'),
    ('store misplaced', 'dsa_sample_avx2', r' 32\(%rdi', r' 64(%rdi'),
    ('end of input', 'dsa_sample_avx2', r'imulq \$168', 'imulq $192'),
    ('input skipped', 'dsa_sample_avx2', r'addq \$24,', 'addq $27,'),
    ('no clamp', 'dsa_sample_avx2', r'cmovbq', 'movq'),
    ('saved register', 'dsa_sample_avx2', r'movl \$4, %r8d', 'movl $4, %r8d\n  movl $4, %ebx'),
    ('one mask left out', 'dsa_sample_avx512', r'kandw %k\d, (%k\d), ', r'kandw \1, \1, '),
    ('merging compress count', 'dsa_sample_avx512', r'popcntq', 'lzcntq'),
    ('maximum of fewer', 'dsa_sample_neon', r'umax (v\d+\.4s), (v\d+\.4s), v\d+\.4s', r'umax \1, \2, \2'),
    ('scalar bound', 'dsa_sample_neon', r'#57345', '#57346'),
    ('scalar step', 'dsa_sample_neon', r'(add x\d+, x\d+), #4\b', r'\1, #8'),
    ('value of eta', 'dsa_eta2_avx2', r'file:0x2, 0x1, 0x0, 0xff, 0xfe, 0x2', '0x2, 0x1, 0x0, 0xff, 0xfe, 0x1'),
    ('load too far', 'dsa_eta2_avx2', r'leaq 136\(', 'leaq 208('),
    ('secret address', 'dsa_eta2_avx2', r'(  vpmovzxbw \(%rsi\), %xmm\d+\n)', r'\1  vmovd (%rsi), %xmm15\n  vmovd %xmm15, %r10d\n'
     r'  movzbl %r10b, %r10d\n  vmovq (%rax,%r10,8), %xmm15\n'),
    ('secret in a plain load', 'dsa_eta2_avx2', r'(  vpmovzxbw \(%rsi\), %xmm\d+\n)', r'\1  movzbl (%rsi), %r10d\n'),
    ('x18 written', 'dsa_eta4_neon', r'(  ldp (q\d+), q\d+, \[x1\], #32\n)', r'\1  ldur x18, [x1, #-32]\n'),
    ('secret tested', 'dsa_eta4_neon', r'(  ldr d\d+, \[x1\]\n)', r'\1  ldr x9, [x1]\n  tbnz x9, #0, Lfastpq_dsa_eta4_neon_skip\n'
     r'  nop\nLfastpq_dsa_eta4_neon_skip:\n'),
    ('bound of eta', 'dsa_eta4_neon', r'#144', '#160'),
    ('table entry', 'dsa_eta4_neon', r'Ldsa_sample_neon_places:0x10, 0x11,', '0x10, 0x1,'),
    ('clamp left out', 'dsa_eta2_avx512', r'  cmovaq [^\n]*\n', '  nop\n'),
    ('clamp left out', 'kem_sample_avx512', r'  cmova\w* [^\n]*\n', '  nop\n'),
    ('bound not strict', 'kem_sample_avx512', r'vpcmpuw \$1,', 'vpcmpuw $2,'),
    ('load too far', 'kem_sample_avx512', r'144\(%rsi\), %ymm(\d+)', r'144(%rsi), %zmm\1'),
    ('entries of bytes', 'kem_sample_avx2', r'\(%rdi,%rax,2\)', '(%rdi,%rax,1)'),
    ('table entry', 'kem_sample_avx2', r'Lkem_avx2_gather:0x4, 0x5,', '0x4, 0x4,'),
    ('q', 'kem_sample_neon', r'Lkem_neon_sample:0x1, 0xd', '0x2, 0xd'),
    ('clamp too high', 'kem_sample_neon', r'#512', '#576'),
    ('step of the input', 'kem_sample_neon', r'#84', '#96'),
    ('byte behind the input shown', 'kem_sample_avx2', r'(  addq \$168, %rsi\n)', r'\1  movzbl 8(%rsi), %r8d\n'),
    ('old register shown', 'dsa_sample_avx2', r'(  imulq \$168)', r'  testq %rax, %rax\n  je Lfastpq_dsa_sample_avx2_skip\n  nop\n'
     r'Lfastpq_dsa_sample_avx2_skip:\n\1'),
]

TEST = '''import TCB.Observer
import Proof.Sample.Command
import Proof.Sample.Shapes
open Isa Isa.Core Isa.X86 PQ.Sample Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
{kind}_program good "../{good}" seen_by PQ.observer
{kind}_program bad "../{bad}" seen_by PQ.observer
elab "#try " own:num s:str g:term:max cuts:term:max : command => liftTermElabM do
  let (Y, e', _) ← setting `bad s.getString g cuts
  let (X, e, _) ← if own.getNat == 1 then pure (Y, e', default) else setting `good s.getString g cuts
  match Find.search X e with
  | .error _ => logInfo "refused (search)"
  | .ok (heads, res) =>
    let ok := (heads.zip res).all (fun (h, r) => headOk Y.g Y.c Y.m heads.toList h r.plan r.leaves) && startsOk Y.g e' heads.toList
    logInfo (if ok then "ACCEPTED" else "refused (check)")
#try {own} {rest}
'''

lines = {m[1]: m for f in glob.glob('Proof/Sample/Code/**/*.lean', recursive=True) for m in re.finditer(r'^sampler(?:_find)? (\S+) (\S+) (.*)$', open(f).read(), re.M)}


def seed(text, routine, pattern, new):
    where, colon, rest = pattern.partition(':')
    if colon and where == 'file':
        start, end, pattern = 0, len(text), rest
    elif colon and where.startswith('L'):
        start, end, pattern = text.index('\n' + where + ':'), len(text), rest
    else:
        start = text.index(f'FASTP_LOCAL fastpq_{routine}\n')
        end = text.index(f'FASTP_END fastpq_{routine}\n')
    part, n = re.subn(pattern, new, text[start:end], count=1)
    return text[:start] + part + text[end:] if n else None


def run(job):
    i, (name, routine, pattern, new) = job
    m = lines[routine]
    good = glob.glob(f'../code/asm/*/{m[2]}.S')[0]
    text = open(good).read()
    bad = text if pattern is None else seed(text, routine, pattern, new)
    if bad is None:
        return f'{routine}, {name}: NOT SEEDED'
    path, test = good[:-2] + f'_fault{i}.S', f'.lake/fault{i}.lean'
    open(path, 'w').write(bad.replace('\n', '\n#@ x18\n', 1) if 'x18' in bad else bad)
    said = []
    for own in (0, 1):
        open(test, 'w').write(TEST.format(kind='a64' if 'aarch64' in good else 'x86', good=good, bad=path, rest=m[3], own=own))
        r = subprocess.run(['timeout', '1800', 'lake', 'lean', test], capture_output=True, text=True)
        found = re.findall(r'^(ACCEPTED|refused.*)', r.stdout + r.stderr, re.M)
        said.append(found[0] if found else 'no answer in 30 minutes' if r.returncode == 124 else 'ERROR ' + (r.stdout + r.stderr)[-300:])
    os.remove(path), os.remove(test)
    return f'{routine}, {name}: ' + '; '.join(said)


jobs = [('control', r, None, None) for r in sorted({f[1] for f in FAULTS})] + FAULTS
with concurrent.futures.ThreadPoolExecutor(10) as pool:
    out = list(pool.map(run, enumerate(jobs)))
print('\n'.join(out))
faults, controls = [o.count('refused (') == 2 for o in out if ', control:' not in o], [o.count('ACCEPTED') == 2 for o in out if ', control:' in o]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
