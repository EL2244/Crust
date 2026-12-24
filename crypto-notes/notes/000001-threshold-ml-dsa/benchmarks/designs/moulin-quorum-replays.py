#!/usr/bin/env python3
"""moulin-quorum-replays.py WORK CPU,CPU,..: prints moulin-quorum-replays.txt. It builds the printed C and the binaries of ../../machine in WORK,
records one run for each setting on all processors, and replays the records one at a time on each CPU named. Give CPUs whose twin threads are idle or held in a loop of TPAUSE.
With MHZ set, a replay is made again until its core has run at this clock nine tenths of the time. Finished steps are kept in WORK. Needs what moulin-quorum.py needs, 7 GB of disk, and 27 GB of memory when all records run at once."""
import os, pickle, queue, re, resource, statistics, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
M = os.environ.get('MACHINE', os.path.dirname(os.path.abspath(__file__)) + '/../../machine')
QUORUM = dict(zip('3of5 17of25 17of17 67of100 85of128'.split(), ('3 1 5 3 5 2', '17 8 25 17 25 5', '17 8 25 17 17 1', '67 33 100 67 100 16', '85 42 128 85 128 22')))
CHAINED = {'3of5': '3 1 5 32 2 3', '17of25': '17 8 25 32 5 17', '67of100': '67 33 100 32 16 67'}
PLAN = {'quorum-65': dict(list(QUORUM.items())[:4]), 'quorum-87': QUORUM, 'chained-65': CHAINED, 'chained-44': CHAINED}
work, cpus = os.path.abspath(sys.argv[1]), queue.Queue()
MHZ = float(os.environ.get('MHZ', 0))
for c in sys.argv[2].split(','): cpus.put(c)
resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, resource.getrlimit(resource.RLIMIT_STACK)[1]))
env = dict(os.environ, OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', SECS='600')

def kept(name, make):
    if not os.path.exists(f'{work}/{name}'): x = make(); open(f'{work}/{name}', 'w').write(x)
    return open(f'{work}/{name}').read()
def build(p):
    subprocess.run(f'bash {M}/{p}/moulin/tests/build.sh {work}/{p}/gcc && make -s -C {M}/{p}/moulin/binary OUT={work}/{p}/binary', shell=True, check=True); return ''
def record(p, size):
    short = {'SHORT': '1'} if p == 'quorum-65' else {}
    return subprocess.run([sys.executable, f'{M}/{p}/moulin/tests/record.py', f'{work}/{p}/gcc', f'{work}/{p}/{size}', *PLAN[p][size].split()],
                          env=dict(env, THREADS='4', **short), check=True, stdout=subprocess.PIPE, text=True).stdout
def clock(c): return float(re.findall(r'cpu MHz\s*: (\S+)', open('/proc/cpuinfo').read())[int(c)])
def bench(p, build, size, *coord):
    c = cpus.get()
    try:
        while True:
            x = subprocess.Popen(['taskset', '-c', c, sys.executable, f'{M}/{p}/moulin/tests/bench.py', f'{work}/{p}/{build}', f'{work}/{p}/{size}', *coord], env=env, stdout=subprocess.PIPE, text=True)
            seen = []
            while not (end := os.wait4(x.pid, os.WNOHANG))[0]: time.sleep(0.2); seen.append(abs(clock(c) - MHZ) < 100 or not MHZ)
            assert end[1] == 0, x.args
            if sum(seen) >= 0.9 * len(seen): return x.stdout.read().split(' ', 2)[2] + 'peak %d\n' % end[2].ru_maxrss * bool(coord)
            cpus.put(c); c = cpus.get()
    finally: cpus.put(c)
def party(p, build, size):
    t = kept(f'{p}.{build}.{size}', lambda: bench(p, build, size))
    if p[0] == 'q': return re.sub(r' \| \n', '\n', t[2:])
    sent = pickle.load(open(f'{work}/{p}/{size}', 'rb'))['sent']
    a, k, b, s, ph, up, down, n, m, old, new, runs = re.search(r'asm (\S+) .*keygen (\S+) .*batch (\S+) .*store (\S+) .*phase (\S+) ms (\d+) B, in (\d+) .* (\d+) of (\d+) sign.*old (\S+) new (\S+) .* (\d+) runs', t).groups()
    return (f"keygen {k} s, sent {sent['keygen']} | batch {b} s, sent most {sent['batch']}, store {float(s) * 1e6:.0f} | resharing old {old} ms, new {new} ms, "
            f"sent most {sent['reshare']} | Assemble {a} ms | {runs} runs\n  clean (0): phase {ph} ms, sent most {up}, received {down}; {n} of {m} sign\n")
def coordinator(p, build, size):
    runs = [kept(f'{p}.{build}.{size}.coord{i}', lambda: bench(p, build, size, 'coord')) for i in range(5)]
    all = lambda k: [float(re.search(k + r' ([0-9.]+)', t)[1]) for t in runs]; mid = lambda k: statistics.median(all(k))
    kinds = re.findall(r'([a-z][a-z ]*) [0-9.]+', runs[0].split('ms: ')[1].split('\n')[0]) if p[0] == 'q' else ['1000 phases']
    return ('keygen %.2f s | batch %.2f s | resharing %.*f s | phase ms: ' % (mid('keygen'), mid('batch'), 2 + (p[0] == 'q'), mid('reshar[a-z]*'))
            + ', '.join('%s %.1f' % (k.replace('1000 phases', 'clean'), mid(k)) for k in kinds)
            + ' | 5 runs, batch %.2f to %.2f, peak %d kB\n' % (min(all('batch')), max(all('batch')), max(all('peak'))))

os.makedirs(work, exist_ok=True)
with ThreadPoolExecutor(max(1, len(os.sched_getaffinity(0)) // 4)) as pool:
    list(pool.map(lambda p: kept(p + '.built', lambda: build(p)), PLAN))
    list(pool.map(lambda x: kept('%s.%s.recorded' % x, lambda: record(*x)), [(p, s) for p in PLAN for s in reversed(PLAN[p])]))
rows = [(p, who, b, s) for p in PLAN for who in (party, coordinator) for b in ('binary', 'gcc') for s in PLAN[p]]
with ThreadPoolExecutor(cpus.qsize()) as pool: texts = list(pool.map(lambda x: x[1](x[0], *x[2:]), rows))
model = re.search(r'model name\s*: (.*)', open('/proc/cpuinfo').read())[1].replace('(R)', '')
print(f'''# Replays of recorded runs, by record.py and bench.py in machine/PROGRAM/moulin/tests. One core of an {model}{f' at {MHZ / 1000} GHz' * bool(MHZ)}, its twin thread paused.
# A party is party 0, a dealer and holder or signer: for each call the median time of nine replays.
# The coordinator, on one thread: the median of five replays.
# binary: the proved x86-64 binary; gcc: the printed C under gcc 13 -O2. 17of17 is 17 of 25 with 17 parties in the batch. Packing 2, 5, 1, 16, 22 at 5, 25, 17, 100, 128.
# Words of the code: wave, a round; free, reclaim. Received in a batch is party 0's.
# In brackets after a kind of fault: the number of faulty holders. The records of quorum-65 hold eight phases.
# In chained Moulin bytes of phases are those of party 0.''')
for (p, who, b, s), t in zip(rows, texts): print('##', p, who.__name__, b, s); print(t, end='')
