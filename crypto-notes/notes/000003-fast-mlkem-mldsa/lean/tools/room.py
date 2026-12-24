#!/usr/bin/env python3
"""Stands in for lean while build.sh runs Lake: a module starts when a core and its memory are free. ROOM is a folder for the queue,
LEAN_ITSELF the compiler, CORES the number of modules at one time and GB the memory for all of them."""
import fcntl, fnmatch, os, subprocess, sys, time

# Modules and the GB that each takes, in the order in which they start. Others take 3 GB and start first: most modules wait for them.
SIZES = '''
Proof.Sha3.Loops 12
Proof.Code.* 8
Proof.Kem.Packer 9
Proof.Dsa.C.Message 9
Proof.Read.* 7
Proof.Top.Frames.* 8
Proof.Top.[LW]*[gs] 11
Proof.Stack.* 14
Witness.Claims.DsaRun 17
Witness.Claims.Alone 10
Proof.Port.Run.*_terms 6
Proof.Sample.*.Part* 9
Proof.Sample.Code.* 7
Proof.Dsa.Ran.*.Found 5
Proof.Dsa.Ran.* 9
Proof.Left.Ran.*.Sign* 17
Proof.Left.Ran.* 9
Proof.Port.Run.*Lanes 11
Proof.Port.Run.*Top* 9
Proof.Port.Run.* 5
Proof.Port.KemGives 8
Witness.Claims.Covered 24
Witness.Claims.Omitted 20
Witness.*Kem*[es]s 10
Witness.Claims.KemInputs 9
Witness.Claims.Outer 8
Witness.Isolated.* 6
Proof.Dsa.*_0.Lanes* 11
Proof.Dsa.*_row[0-9]* 9
Proof.Dsa.[anwB]*.* 5
Proof.Kem.Run.*Lanes 9
Proof.Bytes.* 8
Proof.Ke[cm]*.R* 5
Solution 16
'''.split()

lean, room = os.environ['LEAN_ITSELF'], os.environ['ROOM']
if '-o' not in sys.argv:
    os.execv(lean, [lean, *sys.argv[1:]])
module = os.path.relpath(next(a for a in sys.argv if a.endswith('.lean')))[:-5].replace('/', '.')
total = float(os.environ['GB'])
turn, need = next(((k, min(float(gb), total)) for k, (pattern, gb) in enumerate(zip(SIZES[::2], SIZES[1::2]))
                   if fnmatch.fnmatchcase(module, pattern)), (-1, 3))
me = (turn, os.getpid(), need)
name = lambda state: f'{room}/{state} {turn} {me[1]} {need}'


def queue(state):
    rows = [f.split() for f in os.listdir(room) if f.startswith(state)]
    return sorted((int(t), int(p), float(n)) for _, t, p, n in rows if os.path.exists(f'/proc/{p}'))


def fits():
    """The first module ahead that does not fit keeps its memory free, so that large modules get their turn."""
    running = queue('runs')
    free, cores, kept = total - sum(r[2] for r in running), int(os.environ['CORES']) - len(running), False
    for other in queue('waits'):
        if other == me:
            return need <= free and cores > 0 or not running and not kept
        if other[2] <= free or not kept:
            kept |= other[2] > free
            free, cores = free - other[2], cores - 1


open(name('waits'), 'w').close()
while True:
    with open(room + '/lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if fits():
            os.rename(name('waits'), name('runs'))
            break
    time.sleep(1)
code = subprocess.run([lean, *sys.argv[1:]], env={**os.environ, 'LEAN_NUM_THREADS': '2'}).returncode
os.remove(name('runs'))
sys.exit(code if code >= 0 else 128 - code)
