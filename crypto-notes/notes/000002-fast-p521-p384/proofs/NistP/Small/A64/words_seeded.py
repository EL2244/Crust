#!/usr/bin/env python3
"""words_seeded.py (tools built): controls.  Each fault in machine.S has to fail a stage of words384.stages, or the judge of a unit."""
import concurrent.futures, os, re, shutil, subprocess, tempfile
os.chdir(os.path.dirname(os.path.abspath(__file__)))
src = open('machine.S').read().split('\n')
faults = [('single384w', 'umulh', 'smulh'), ('reduce384w', r'#32$', '#31'), ('reduce384w', r'mov (x\d+), #1$', r'mov \1, #0'), ('products384w', 'umulh', 'smulh'), ('products384w', 'smlal2 ', 'smlsl2 '),
          ('products384w', r'sli (.*), #16', r'sli \1, #17'), ('products384w', r'sbc (x\d+), xzr, xzr', r'mov \1, xzr'), ('squares384w', r'sshr (.*), #48', r'sshr \1, #47'),
          ('step384w_double', r'x10, x11, .x0, #-96', 'x10, x11, [x0, #-80'), ('twice384w_cut', r'#48$', '#47'), ('join384', '#-4', '#-3'), ('twice384w_join', 'mov x25, x11', 'mov x25, xzr'),
          ('square384w', r'adcs (x\d+), (x\d+), \2', r'adcs \1, \2, xzr'), ('plus384w', '#-2', '#-1'), ('plus384w', r'adc (x\d+), xzr, xzr', r'mov \1, xzr'), ('minus384w', r'lsl (.*), #1$', r'lsl \1, #0'),
          ('scan384w_negate', r'sbcs', 'adcs'), ('SET384w', r'#32\]', '#40]')]
def run(job):
    label, a, b = job
    t, d = list(src), tempfile.mkdtemp()
    if label:
        i = t.index('Lm_%s:' % label)
        while not re.search(a, t[i]): i += 1
        t[i] = re.sub(a, b, t[i])
    open(d + '/machine.S', 'w').write('\n'.join(t))
    assert 'no such file' in subprocess.run(['smallx64', d + '/machine.S', '384', d + '/none', '/dev/null', '/dev/null', '1'], capture_output=True, text=True).stderr, job      # the text is read
    subprocess.run(['smallx64', d + '/machine.S', '384w', '../Dump/words384.txt', '/dev/null', d + '/g384w.fn', '9', '5', '0'], capture_output=True, env=dict(os.environ, EARLY='1'))
    judged = subprocess.run(['smallx64', d + '/machine.S', '384w', '../Dump/words384.txt', 'f384.fn', d + '/g384w.fn', '9', '5'], capture_output=True, text=True, env=dict(os.environ, JUDGE='1')).stdout
    shutil.copy('words384.stages', d)
    o = subprocess.run(['python3', '../../../tools-machine/stage.py', 'check', d + '/words384.stages', '-o', d + '/w'], capture_output=True, text=True).stdout
    failed = sorted(set(re.findall(r'^stage (\w+)', open('words384.stages').read(), re.M)) - set(re.findall(r'^(\w+): PROVED', o, re.M)))
    failed += re.findall(r'Lm_(\w+).* fails', judged)
    shutil.rmtree(d)
    return label, failed
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 8))) as pool:
    for label, failed in pool.map(run, [(None, '', '')] + faults):
        print(label, 'fails', *failed[:4])
        assert bool(failed) == bool(label)
