#!/usr/bin/env python3
"""loops_seeded.py (tools built): controls.  After a fault in a product or a straight loop on signed limbs, a certificate is missing or the links compute something else."""
import concurrent.futures, os, re, shutil, subprocess, tempfile
os.chdir(os.path.dirname(os.path.abspath(__file__)))
src = open('machine.S').read().split('\n')
links = lambda path, f: re.search(r'\| "%s" => (.*?)\n  \| ' % f, open(path).read(), re.S)[1]
sve = [('sqrdmlah', 'sqrdmulh'), (r'mla (z\d+\.d), p0/m,', r'mul \1,'), ('smulh', 'umulh'), (r'(ssra .*), #(\d+)', r'\1, #1'), (r'sub (v\d+\.2d)', r'add \1')]
neon = [('smlal2 ', 'smlsl2 '), (r'(shrn .*), #24', r'\1, #23'), (r'(usra .*), #16', r'\1, #15'), ('smaddl ', 'smsubl '), (r'asr #16', 'asr #15')]
def run(job):
    f, dump, label, a, b, k = job
    t, d = list(src), tempfile.mkdtemp()
    if label:
        i = [j for j in range(t.index('Lm_%s:' % label), len(t)) if re.search(a, t[j])][k]
        t[i] = re.sub(a, b, t[i])
    open(d + '/machine.S', 'w').write('\n'.join(t)); os.mkdir(d + '/t')
    assert 'no such file' in subprocess.run(['smallx64', d + '/machine.S', '384', d + '/none', '/dev/null', '/dev/null', '1'], capture_output=True, text=True).stderr, job      # the text is read
    call = lambda *x, **e: subprocess.run(x, capture_output=True, text=True, env=dict(os.environ, **e))
    call('smallx64', d + '/machine.S', f, '../Dump/%s.txt' % dump, '/dev/null', '/dev/null', '1', '10', TURNS=d + '/t')
    failed = call('python3', 'turns.py', d + '/t', OUT=d).returncode != 0 or links(d + '/A64Turns.lean', f) != links('../Check/A64Turns.lean', f)
    if not failed and f != '384w':
        call('smallx64', d + '/machine.S', f, '../Dump/%s.txt' % dump, '/dev/null', '%s/g%s.fn' % (d, f), '1', '9', '10'); shutil.copy('signed%s.stages' % f, d)
        failed = call('python3', '../../../tools-machine/stage.py', 'check', '%s/signed%s.stages' % (d, f), '-o', d + '/s').stdout.count(': PROVED') != 4
    shutil.rmtree(d)
    return job, failed
jobs = [(f, dump, None, '', '', 0) for f, dump in (('384', 'neon384'), ('384s', 'sve384'), ('384w', 'words384'), ('521s', 'sve521'))]
jobs += [(c + 's', 'sve' + c, l + c + 's', a, b, k) for c in ('384', '521') for l in ('products', 'squares', 'twice', 'step') for (a, b), k in zip(sve, (3, 3, 3, 3, 3))]
jobs += [(c + 's', 'sve' + c, 'step%ss' % c, a, b, 40) for c in ('384', '521') for a, b in sve] + [(c + 's', 'sve' + c, 'step%ss_last' % c, r'(ssra .*), #(\d+)', r'\1, #1', 1) for c in ('384', '521')]
jobs += [('384', 'neon384', l, a, b, 2) for l in ('products384', 'squares384', 'twice384') for a, b in neon] + [('384', 'neon384', 'step384', r'sub (v\d+\.2d)', r'add \1', k) for k in (0, 9, 20)]
jobs += [('384w', 'words384', 'twice384p', a, b, 2) for a, b in neon[:3] + [sve[2]]]
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 8))) as pool:
    for job, failed in pool.map(run, jobs):
        print(*job[:4], job[5], 'refused' if failed else 'passes', flush=True)
        assert failed == bool(job[2])
