"""run.py OUT: the default cases of ../tests."""
import os, subprocess, sys
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
x = subprocess.run(['bash', H + '/tests/run.sh', H + '/../moulin', sys.argv[1] + '/b'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(x.stdout, end='')
if x.returncode or not x.stdout.endswith('PASSED\n'): sys.exit('a case failed')
print('scan of both binaries, controls, runs on the binary for this processor over two permutations: as expected, signed')
