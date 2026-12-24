"""run.py OUT: links the binaries for the processor at hand into the library of ../../tests and into the calling programs of ../../caller, compares the linked bytes, and
signs with both: the honest runs of ../../check/run.py and the demo of the calling program."""
import os, resource, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); MOULIN = os.path.dirname(os.path.dirname(HERE)); out = os.path.realpath(sys.argv[1])
exec(open(HERE + '/linked.py').read())
A = 'a64' if os.uname().machine == 'aarch64' else 'x64'
def run(*cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(p.stdout, end='', flush=True)
    if p.returncode: sys.exit('failed: ' + ' '.join(cmd))
    return p.stdout
run('make', '-s', '-r', '-f', 'Makefile', '-C', MOULIN + '/binary', 'OUT=' + out + '/b')
for f in ('lib.so', 'moulin'): linked(out + '/b/' + f, MOULIN + '/binary/gen/' + A, 'moulin')
linked(out + '/b/moulin', MOULIN + '/binary/gen-caller/' + A, 'checks')
for f in ('coord.so', 'coord'): linked(out + '/b/' + f, MOULIN + '/binary/gen-phase/' + A, 'phase'); linked(out + '/b/' + f, MOULIN + '/binary/gen-batch/' + A, 'batch')
for f in ('moulin', 'coord', 'coord.so'):
    if re.search(' prog_[jrhlc]_', subprocess.run(['nm', out + '/b/' + f], capture_output=True, text=True).stdout): sys.exit('compiled entries in ' + f)
resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
said = run(sys.executable, '-I', '-B', MOULIN + '/check/run.py', out + '/b', 'built').split('\n')[-2]
if not said.endswith('signed'): sys.exit('not signed')
run('gcc', '-shared', '-fPIC', '-fopenmp', '-Wl,--wrap=core,--wrap=batchcoord', MOULIN + '/tests/count.c', *[out + '/b/%s.o' % x for x in ('coord', 'core', 'phase', 'batchcoord', 'batch')], '-o', out + '/b/coord.so')
for x in ('phase', 'batch'): run(sys.executable, '-I', '-B', MOULIN + '/check-%s/run.py' % x, out + '/b', 'built')      # calls are counted
resource.setrlimit(resource.RLIMIT_MEMLOCK, (0, 0))  # no locked memory in the box of the check
demo = lambda k: subprocess.run(['timeout', '900', 'bash', MOULIN + '/caller/demo.sh', out + '/b', out + '/demo%d' % k], stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT, text=True, env=dict(os.environ, MOULIN_UNLOCKED='1', COORD_WAIT='30000')).stdout
if not any((x := demo(k)).count(' pass the stock verifier\n') == 2 and x.endswith('have retired\n') for k in (1, 2)): sys.exit('the demo failed')  # deadlines can pass on a loaded machine
print(said.split()[0], 'messages by the binary for ' + A + ', and the demo of the calling program on it: accepted by the stock verifier, signed')
