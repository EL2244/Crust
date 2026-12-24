# Prints the lines of several runs of one program, with each decimal number replaced by its median over the runs.
import sys
for lines in zip(*(open(f).read().splitlines() for f in sys.argv[1:]), strict=True):
    print(' '.join(sorted(w, key=float)[len(w) // 2] if '.' in w[0] else w[0] for w in zip(*(l.split() for l in lines), strict=True)))
