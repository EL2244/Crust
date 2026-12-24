#!/usr/bin/env python3
"""neon_seeded.py (tools built): controls.  Each fault in machine.S has to fail a stage of its field or of lag521.stages, the cut, or the judge of a unit."""
import concurrent.futures, os, re, shutil, subprocess, tempfile
os.chdir(os.path.dirname(os.path.abspath(__file__)))
src = open('machine.S').read().split('\n')
neon = [('single521', r'ssra (.*), #29', r'ssra \1, #28'), ('square521', r'smlal2 ', 'smlsl2 '), ('pair521_mul', r'extr (.*), #58', r'extr \1, #57'), ('pair521_square', r'smulh', 'umulh'),
        ('carry521', r'#0xe0', '#0xc0'), ('scan521_negate', r'sub (v0.*)', r'add \1'), ('GET521', r'lsl #29', 'lsl #30'), ('SET521', r'#29$', '#28'),
        ('INVERT_steps', r'v8.s\[3\]', 'v8.s[2]'), ('INVERT_group', r'#0xc0', '#0xe0'), ('INVERT_split', r'add x11, x11, x11', 'add x11, x11, xzr'), ('INVERT_words', r'#30', '#29'),
        ('TWICE521', r'asr (.*), #58', r'asr \1, #57'), ('twice521', r'smulh', 'umulh'), ('twice521', r'lsl #60', 'lsl #59'), ('twice521', r'#29, #28', '#29, #29'), ('twice521', r'sub (v\d+\.2d)', r'add \1'),
        ('twice521_end', r'asr #57', 'asr #58'), ('twice521_end', 'smulh', 'umulh'), ('twice521_end', 'smlal2 ', 'smlsl2 '),
        ('three521', 'smaddl', 'smsubl'), ('three521_pairs', 'smulh', 'umulh'), ('three521_square', 'smaddl', 'smsubl'), ('double521', r'sub (v\d+\.2d)', r'add \1'), ('double521', 'smaddl', 'smsubl'),
        ('step521', 'ssubw ', 'saddw '), ('step521', r'neg (v\d+\.2d), ', r'abs \1, '), ('step521', 'smlal2 ', 'smlsl2 '), ('STEP521', 'saddw2 ', 'ssubw2 '), ('plus521', 'add v0', 'sub v0')]
sve = [('scan%s_negate', r'sub (v0.*)', r'add \1'), ('SET', r'(extr .*), #\d+', r'\1, #7'), ('ADD', r'sshr (.*), #\d+', r'sshr \1, #47')]
def run(job):
    (f, dump, programs, stages), (label, a, b) = job
    t, d = list(src), tempfile.mkdtemp()
    if label:
        i = t.index('Lm_%s:' % label)
        while not re.search(a, t[i]): i += -1 if label.endswith('_end') and a[0] != 'a' else 1      # the last products of a turn
        t[i] = re.sub(a, b, t[i])
    open(d + '/machine.S', 'w').write('\n'.join(t))
    assert 'no such file' in subprocess.run(['smallx64', d + '/machine.S', '384', d + '/none', '/dev/null', '/dev/null', '1'], capture_output=True, text=True).stderr, job      # the text is read
    subprocess.run(['smallx64', d + '/machine.S', f, '../Dump/%s.txt' % dump, d + '/f521.fn', '%s/g%s.fn' % (d, f)] + programs.split(), capture_output=True)
    failed = []
    for s in stages:
        shutil.copy(s + '.stages', d)
        o = subprocess.run(['python3', '../../../tools-machine/stage.py', 'check', '%s/%s.stages' % (d, s), '-o', d + '/' + s], capture_output=True, text=True).stdout
        failed += sorted(set(re.findall(r'^stage (\w+)', open(s + '.stages').read(), re.M)) - set(re.findall(r'^(\w+): PROVED', o, re.M)))
    if f == '521': failed += re.findall(r'unit at .*\((Lm_\S+)', subprocess.run(['smallx64', d + '/machine.S', f, '../Dump/%s.txt' % dump, d + '/f521.fn', d + '/g521.fn'] + programs.split(), capture_output=True, text=True, env=dict(os.environ, JUDGE='1')).stdout)
    shutil.rmtree(d)
    return f, label, a, failed
jobs = [(('521', 'neon521', '0 2 9 10', ['neon', 'lag521']), x) for x in [(None, '', '')] + neon]
jobs += [((c + 's', 'sve' + c, '1 9 10', ['lines' + c + 's']), x) for c in ('384', '521') for x in [(None, '', '')] + [(l % (c + 's') if '%' in l else l + c + 's', a, b) for l, a, b in sve]]
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 8))) as pool:
    for f, label, a, failed in pool.map(run, jobs):
        print(f, label, a, 'fails', *failed[:4])
        assert bool(failed) == bool(label)
