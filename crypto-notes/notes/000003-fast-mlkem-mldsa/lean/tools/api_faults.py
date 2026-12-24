#!/usr/bin/env python3
"""Plants faults in api.c and sha3.c as preprocessed in Gen/Text and expects the kernel to prove the checks on which the proofs rest false, so that
a timeout or a crash is no refusal; the first case of each file has no fault. Run after lake build Proof.Api.Table Proof.Api.Init."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BOTH = [  # what, pattern, replacement; the first match is replaced
    ('no clearing of a rejected key', r'else\s+fastpq_edge_wipe_portable\(p, bytes\);', ''),
    ('part of a rejected key cleared', r'memset\(p, 0, bytes\)', 'memset(p, 0, bytes - 64)'),
    ('another bit as tag', r'cpu \|= 0x80000000u', 'cpu |= 0x40000000u'),
    ('no check of the tag', r'if \(!\(cpu & 0x80000000u\)\) return 0;', ''),
    ('no tag', r'seal\(p, sizeof \*p, [^;]*;', ''),
    ('a tag after a failure', r'(seal\(p, sizeof \*p, [^,]*), result\);', r'\1, 1);'),
    ('a key of an absent target accepted', r'if \(FASTPQ_PORTABLE == FASTPQ_PORTABLE && \(cpu & 255\)\) return 0;', ''),
    ('an unknown value kept in the tag', r'FASTPQ_PORTABLE == FASTPQ_PORTABLE \? cpu & ~255u : cpu', 'cpu'),
    ('swapped arguments', r'\(ct, key, ek, m\)', '(ct, key, m, ek)'),
    ('message and context swapped', r'\(n \? m : sig\), n, \(cn \? c : sig\), cn', '(cn ? c : sig), cn, (n ? m : sig), n'),
    ('a null pointer passed on', r'\(cn \? c : rnd\)', 'c'),
    ('the status dropped', r'int result = (fastpq_mldsa65_verify_portable \([^;]*);', r'int result = (\1, 1);'),
    ('fewer bits select the target', r'cpu & 255', 'cpu & 7'),
    ('a branch on a key without tag', r'(if \(!\(cpu & 0x80000000u\)\)) return 0;', r'\1 return cpu & 1 ? 0 : 0;'),
    ('less stack cleared', r'(PORTABLE == FASTPQ_PORTABLE\) fastpq_edge_clear_portable)\(\(74\)\)', r'\1((73))'),
    ('half of the object cleared', r'memset\(frames, 0, 1024 \* kib\)', 'memset(frames, 0, 512 * kib)'),
    ('a larger object, cleared in part', r'alloca\(1024 \* kib\)', 'alloca(2048 * kib)'),
    ('the stack cleared before the call', r'(int result = [^;]*_portable \([^;]*;)([^}]*?)(fastpq_edge_clear_portable\([^;]*;)', r'\3 \1\2;'),
    ('more of the key read before the entry', r'unsigned cpu = cpu_in\(p\);', 'unsigned cpu = cpu_in((in)p + 4); cpu = cpu_in(p);'),
]
CASES = {
    'api_x86': ('checked t false = true', BOTH + [
        ('no entry code', r'fastpq_edge_enter_x86\(\);', '0;'),
        ('no exit code', r'return fastpq_edge_leave_avx2\(saved, result\)', 'return result'),
        ('the exit code of another target', r'(_zen \([^}]*)leave_avx512', r'\1leave_avx2'),
        ('another target', r'= (fastpq_mlkem768_decaps)_avx2 ', r'= \1_avx512 '),
        ('another mode restored', r'leave_sse2\(saved,', 'leave_sse2(0x1f80,'),
        ('exit before the call', r'(int result = \(fastpq_mlkem512_keygen_avx2 [^;]*;)([^}]*?)(\(void\)\(fastpq_edge_leave_avx2\(saved, )result\)\);', r'\g<3>1)); \1\2'),
        ('entry after the call', r'(uint64_t saved = [^;]*;) (int result = [^;]*;)', r'\2 \1')]),
    'api_a64': ('checked t true = true', BOTH + [
        ('no entry code', r'arm_enter\(cpu\);', '0;'),
        ('DIT not set', r'!\(cpu & FASTPQ_DIT\) \? 0', '(cpu & FASTPQ_DIT) ? 0'),
        ('the barrier without its flag', r'cpu & FASTPQ_SB \?', 'cpu & FASTPQ_DIT ?'),
        ('DIT not restored', r'\? fastpq_edge_leave_dit', '? fastpq_edge_leave_neon'),
        ('another target', r'= (fastpq_mldsa44_sign_mu)_neon ', r'= \1_sha3 '),
        ('the tag after the exit', r'(seal\(p, sizeof \*p, [^;]*;)([^}]*?)(\(void\)\(arm_leave\(cpu, saved, result\)\);)', r'\2\3 \1')]),
    'init': ('InitText t', [
        ('another rate', r'h, 104,', 'h, 112,'),
        ('another suffix', r'168, 0x1f', '168, 0x06'),
        ('the state not cleared', r'memset\(h, 0, sizeof \*h\);', ''),
        ('cpu not stored', r'h->cpu = cpu, ', '')]),
}


def run(case):
    name, (what, pattern, new) = case
    claim = CASES[name][0] if what == 'control' else f'¬ {CASES[name][0]}'
    text, n = re.subn(pattern, new, open(f'{top}/Gen/Text/{name}.c').read(), count=1)
    with tempfile.TemporaryDirectory(dir=f'{top}/.lake') as d:
        open(f'{d}/x.c', 'w').write(text)
        open(f'{d}/X.lean', 'w').write('import Proof.Api.Table\nimport Proof.Api.Init\nnamespace PQ.Api\n'
            f'c_program t "narrow:domain narrow:cpu narrow:calls" "x.c"\n#eval "read"\nexample : {claim} := by decide +kernel\n')
        r = subprocess.run(['lake', 'env', 'lean', f'{d}/X.lean'], cwd=top, capture_output=True, text=True)
    said = 'not parsed' if not r.stdout.startswith('"read"') else 'UNEXPECTED' if r.returncode else 'proved' if what == 'control' else 'refused'
    print(f'{name}: {what}:', said, flush=True)
    return n == 1 and r.returncode == 0


cases = [(n, f) for n, c in CASES.items() for f in [('control', '^', '')] + c[1]]
good = list(ThreadPoolExecutor(int(os.environ.get('JOBS', 8))).map(run, cases))
print(f'{sum(good)} of {len(cases)} as expected, {len(CASES)} of them without fault')
sys.exit(not all(good))
