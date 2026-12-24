# Times the prover and the verifier for each line of shapes.txt, warm and in new processes. Run after build.sh; prints times.out.
import os, re, subprocess, time
from statistics import median

here = os.path.dirname(os.path.abspath(__file__))
print(re.search(r'model name\s*: (.*)', open('/proc/cpuinfo').read())[1] + ', one core')


def run(a, reps):
    start = time.monotonic()
    p = subprocess.Popen([os.path.join(here, 'prove'), *a[:13], str(reps), '0', *a[13:]],
                         stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    text = p.stderr.read()
    _, status, usage = os.wait4(p.pid, 0)
    assert status == 0
    return [float(x) for x in re.findall(r'\d+\.\d+', text.splitlines()[0])], 1e3 * (time.monotonic() - start), usage.ru_maxrss / 1024


def spread(xs, digits=2):
    xs = sorted(xs)
    return 'min %.*f median %.*f 90%% %.*f max %.*f' % (digits, xs[0], digits, median(xs), digits, xs[len(xs) * 9 // 10], digits, xs[-1])


for line in open(os.path.join(here, 'shapes.txt')):
    name, *a = line.split()
    warm = [run(a, 1000)[0] for _ in range(5)]
    best, mid, vbest, vmid = zip(*warm)
    print(name)
    print('  warm, 5 runs of 1,000 proofs: prove ms best %.2f, median %.2f; verify ms best %.1f, median %.1f'
          % (min(best), median(mid), min(vbest), median(vmid)))
    cold = [run(a, 0) for _ in range(200)]
    print('  200 new processes, ms: whole process', spread([c[1] for c in cold], 1))
    print('    setup', spread([c[0][0] for c in cold], 1))
    print('    first proof', spread([c[0][1] for c in cold], 1))
    print('    peak memory MB', spread([c[2] for c in cold], 0))
