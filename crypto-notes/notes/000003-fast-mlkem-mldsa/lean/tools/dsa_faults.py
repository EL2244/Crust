#!/usr/bin/env python3
"""Seeds faults in the C of ML-DSA; the check of the tree must refuse each. Run in lean/ after lake build dsatop."""
import concurrent.futures, os, subprocess, sys, tempfile

# name, function, text after which to look, old, new
FAULTS = [
    ('step of the counter', 'sign_mu', 'finish44(uint8_t', 'w->kappa += 4', 'w->kappa += 3'),
    ('one more hint', 'sign_mu', 'attempt44(signing44', '80 < w->ones', '81 < w->ones'),
    ('hints not counted', 'sign_mu', 'attempt44(signing44', 'ones += verdict', 'ones = verdict'),
    ('gives up early', 'sign_mu', 'finish44(uint8_t', 'n < 1024', 'n < 1023'),
    ('z not tested', 'sign_mu', '= fastpq_dsa_z_44', 'if (verdict)', 'if (verdict && j)'),
    ('r0 not tested', 'sign_prepared_mu', '= fastpq_dsa_r0_44', 'if (verdict)', 'if (verdict && i < 3)'),
    ('window of s1 for s2', 'sign_mu', '= fastpq_dsa_r0_44', '(4 + i) * sizeof', '(3 + i) * sizeof'),
    ('mask of another row', 'sign_mu', '= fastpq_dsa_z_44', 'w->mask[j]', 'w->mask[0]'),
    ('suffix of the mask seed', 'sign_mu', 'w->kappa + ', '0x1f << 16', '0x06 << 16'),
    ('range of s ignored', 'sign_mu', 'open44(dsa_window', 'bad |= verdict', 'bad = verdict'),
    ('short matrix ignored', 'sign_mu', 'finish44(uint8_t', 'if (whole)', 'if (whole | 1)'),
    ('long context', 'sign', 'int fastpq_mldsa44_sign_', 'context_length < 256', 'context_length < 257'),
    ('long context', 'sign_prepared', 'int fastpq_mldsa_mu_', 'context_length > 255', 'context_length > 256'),
    ('domain', 'sign_prepared', 'int fastpq_mldsa44_sign_prepared_', '->tr, 0, context', '->tr, 1, context'),
    ('key for tr', 'sign', 'sign44(uint8_t', 'tr = sk + 64', 'tr = sk + 32'),
    ('too few entries of A', 'keygen', ' entry(', 'count == 256', 'count >= 255'),
    ('too few entries of s', 'keygen', 'small44(making44', 'count == 256', 'count >= 255'),
    ('dimensions in the seed', 'keygen', 'generate44(uint8_t', '0x1f0404', '0x1f0405'),
    ('transposed matrix', 'prepare_pk', 'expand44(row44', '0x1f0001', '0x1f0100'),
    ('place of s', 'keygen', 'small44(making44', 'sk + 128', 'sk + 127'),
    ('t0 of another row', 'prepare_sk', 'keep44(signer44', '416 * i', '416 * (i & 2)'),
    ('large z accepted', 'verify_mu', '|= fastpq_dsa_z_ntt44', 'return !large', 'return 1'),
    ('last z not tested', 'verify_mu', 'read44(verifying44', 'large |=', 'large ='),
    ('bad hints accepted', 'verify_mu', 'read44(verifying44', 'if (!unpack_hints', 'if (0 * !unpack_hints'),
    ('short comparison', 'verify_mu', 'verify44(const', ', sig, 32)', ', sig, 31)'),
    ('t1 of another row', 'verify_mu', 'read44(verifying44', 't1 + 320 * i', 't1 + 320 * (i & 2)'),
    ('t1 of another row', 'verify_prepared', 'read44(verifying44', 'i * sizeof w->t1', '(i & 2) * sizeof w->t1'),
    ('comparison on the seed', 'keygen', 'generate44(uint8_t', 'if (!whole)', 'memcmp(seed, seed + 8, 8); if (!whole)'),
    ('comparison on tr', 'keygen', 'generate44(uint8_t', 'if (!whole)', 'memcmp(tr, tr + 8, 8); if (!whole)'),
    ('comparison on K', 'sign_mu', 'sign44(uint8_t', 'start44(w,', 'memcmp(sk + 32, sk + 40, 8); start44(w,'),
    ('comparison on s1', 'sign_mu', 'sign44(uint8_t', 'start44(w,', 'memcmp(sk + 128, sk + 136, 8); start44(w,'),
    ('comparison on a rejected z', 'sign_prepared_mu', '= fastpq_dsa_r0_44', 'if (verdict)', 'memcmp(w->z, w->z + 8, 8); if (verdict)'),
]


def run(job):
    target, (name, function, after, old, new) = job
    text = open(f'Gen/Text/{target}.c').read()
    if old:
        start = text.find(after, text.index(' entry('))
        at = text.find(old, start) if start >= 0 else -1
        if at < 0:
            return f'{target} {function}, {name}: NOT SEEDED'
        text = text[:at] + new + text[at + len(old):]
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(f'{d}/Gen/Text')
        open(f'{d}/Gen/Text/{target}.c', 'w').write(text)
        out = subprocess.run([os.path.abspath('.lake/build/bin/dsatop'), target, function], cwd=d, capture_output=True, text=True).stdout
    line = [l for l in out.split('\n') if l.startswith(f'fastpq_mldsa44_{function}_{target}:')]
    said = 'ERROR ' + out[:80] if not line else 'ACCEPTED' if ': true' in line[0] else 'refused'
    return f'{target} {function}, {name}: {said}'


jobs = [(t, f) for t in ('avx2', 'neon') for f in [('control', g, None, None, None) for g in sorted({f[1] for f in FAULTS})] + FAULTS]
with concurrent.futures.ThreadPoolExecutor(14) as pool:
    out = list(pool.map(run, jobs))
print('\n'.join(out))
faults, controls = [o.endswith(': refused') for o in out if ', control:' not in o], [o.endswith(': ACCEPTED') for o in out if ', control:' in o]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
