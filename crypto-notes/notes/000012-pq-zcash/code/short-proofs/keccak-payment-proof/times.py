# Times the prover and the verifier, warm, with flushed caches and in new processes. Run after build.sh; prints times.out.
import os, re, subprocess
from statistics import median

here = os.path.dirname(os.path.abspath(__file__))
sets = {'main set': {}, 'faster set': dict(XC='0', TH='51', HB='80', ARS='42', TO='232', GB='5')}
print(re.search(r'model name\s*: (.*)', open('/proc/cpuinfo').read())[1] + ', one core')


def run(env, *args):
    p = subprocess.Popen([os.path.join(here, 'bin/proof'), *args], env=dict(os.environ, BENCH='1', **env), stdout=subprocess.PIPE, text=True)
    last = p.stdout.read().splitlines()[-1]
    _, status, usage = os.wait4(p.pid, 0)
    assert status == 0
    return [float(x) for x in re.findall(r'\d+\.\d+', last)] + [usage.ru_maxrss / 1024]


def spread(xs):
    xs = sorted(xs)
    return 'min %.2f median %.2f 90%% %.2f' % (xs[0], median(xs), xs[len(xs) * 9 // 10])


for name, env in sets.items():
    print(name)
    best, mid, ver, _ = zip(*(run(env) for _ in range(9)))
    print('  warm, 9 runs of 301 proofs: prove ms best %.3f, median %.3f; verify ms median %.1f' % (min(best), median(mid), median(ver)))
    print('  caches flushed: prove ms median %.3f' % median(run(env, '0', 'flush')[1] for _ in range(9)))
    for label, extra in (('200 new processes', {}), ('200 new processes, pages touched during setup', {'ML': '1'})):
        setup, table, first, memory = zip(*(run(dict(env, COLD='1', **extra)) for _ in range(200)))
        print('  %s, ms' % label)
        print('    setup', spread(setup))
        print('    first proof', spread(first))
        print('    setup and first proof', spread([a + b for a, b in zip(setup, first)]))
        print('    verifying and tagging the table', spread(table))
        print('    peak memory MB %.0f' % median(memory))
