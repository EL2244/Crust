#!/usr/bin/env python3
"""Changes a copy of the C of ML-KEM, one fault at a time; the checker must refuse each and accept the unchanged text. Run after lake build kemtop."""
import os, re, subprocess, sys, tempfile
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
FAULTS = [  # what, pattern, replacement
    ('control', r'^', ''),
    ('the domain bits of H', r'0x06\)', '0x07)'),
    ('a nonce of noise', r'0x1f01\b', '0x1f02'),
    ('row and column of an entry', r'0x1f0100\b', '0x1f0001'),
    ('the key before the rejection value', r'w->g, w->reject', 'w->reject, w->g'),
    ('the modulus check', r'return !above', 'return 1'),
    ('the check of the hash', r'!memcmp\(made->h, ek \+ \(384 \* (\d) \+ 32\), 32\)', r'!memcmp(made->h, ek + (384 * \1 + 32), 16)'),
    ('more blocks', r'while \(count < 256\)', 'while (count < 255)'),
    ('a block twice', r'keccak_one\(lone\);', ''),
    ('the place of z', r'seed \+ 32, 32', 'seed, 32'),
    ('a branch on the message', r'(\(w->mh, m, 32\);)', r'\1 if (m[0] & 1) w->g[0] = 0;'),
    ('a hash that encapsulation does not list', r'(memcpy\(w->mh \+ 32, \(P->out[^;]*;)', r'\1 memcmp(w->mh + 32, ek, 32);'),
]
faults, controls = [], []
for target in sys.argv[1:] or ['avx2', 'avx512', 'neon', 'apple']:
    text = open(f'Gen/Text/{target}.c').read()
    for what, pattern, new in FAULTS:
        changed, n = re.subn(pattern, new, text)
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(f'{d}/Gen/Text')
            open(f'{d}/Gen/Text/{target}.c', 'w').write(changed)
            r = subprocess.run([os.path.abspath('.lake/build/bin/kemtop'), target], cwd=d, capture_output=True, text=True)
        refused = r.stdout.count(': false')
        whole = r.returncode == 0 and refused + r.stdout.count(': true') == 24  # a verdict on each function
        controls.append(whole and not refused) if what == 'control' else faults.append(whole and refused > 0)
        print(f'{target}: {what}: {n} places, {refused} functions refused' + ', STOPPED' * (not whole))
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
