"""run.py OUT: links the binary for this processor into the library of ../../tests and into the calling programs of ../../caller, compares the linked bytes, and
signs with both: the honest runs of ../../check/run.py and the demo of the calling program."""
import os, resource, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); MOULIN = os.path.dirname(os.path.dirname(HERE)); out = os.path.realpath(sys.argv[1])
arch, name = ('a64', 'AArch64') if os.uname().machine == 'aarch64' else ('x64', 'x86-64')
exec(open(HERE + '/linked.py').read())
def run(*cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(p.stdout, end='', flush=True)
    if p.returncode: sys.exit('failed: ' + ' '.join(cmd))
    return p.stdout
run('make', '-s', '-r', '-f', 'Makefile', '-C', MOULIN + '/binary', 'OUT=' + out + '/b')
for f in ('lib.so', 'moulin', 'coord', 'coord.so'): linked(out + '/b/' + f, MOULIN + '/binary/gen/' + arch, 'moulin')
linked(out + '/b/moulin', MOULIN + '/binary/gen-caller/' + arch, 'checks')
for f in ('moulin', 'coord', 'coord.so'):
    if re.search(' prog_[jc]_', subprocess.run(['nm', out + '/b/' + f], capture_output=True, text=True).stdout): sys.exit('compiled entries in ' + f)
resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
said = run(sys.executable, '-I', '-B', MOULIN + '/check/run.py', out + '/b', 'built').split('\n')[-2]
if not said.endswith('signed'): sys.exit('not signed')
resource.setrlimit(resource.RLIMIT_MEMLOCK, (0, 0))  # the check runs without locked memory
demo = lambda k: subprocess.run(['timeout', '900', 'bash', MOULIN + '/caller/demo.sh', out + '/b', out + '/demo%d' % k, '3', '1', '5', '32'], stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT, text=True, env=dict(os.environ, MOULIN_UNLOCKED='1'))
if not any((p := demo(k)).returncode == 0 and p.stdout.count(' pass the stock verifier\n') == 2 for k in (1, 2)): sys.exit('the demo failed')  # a batch may yield too few signatures, about once in a hundred
print(said.split()[0], 'messages by the binary for ' + name + ', and the demo of the calling program on it: accepted by the stock verifier, signed')
