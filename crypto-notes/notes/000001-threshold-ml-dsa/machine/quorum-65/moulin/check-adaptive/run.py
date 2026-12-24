"""run.py OUT: the plays with adaptive corruption of ../tests/adaptive on the printed C."""
import os, subprocess, sys
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
x = subprocess.run(['bash', H + '/tests/adaptive/run.sh', H, sys.argv[1] + '/b'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(x.stdout, end='')
if x.returncode or not x.stdout.endswith('PASSED\n'): sys.exit('the plays differ from expected.txt')
print('plays with corruptions on the printed C: as expected, signed')
