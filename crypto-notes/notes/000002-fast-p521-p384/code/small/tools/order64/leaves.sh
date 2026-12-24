#!/bin/bash
# leaves.sh DIR BITS PIECE... : writes to DIR the assembly and pieces.h for leaves.c; the first piece gets most of the time
d=$1; bits=$2; shift 2; mkdir -p $d/pieces; cp asm/* $d; PIECES=$d/pieces ${GEN:-go run ./gen} $d
python3 - $d $bits "$@" > $d/pieces.h <<'E'
import sys, re
d, bits, names = sys.argv[1], sys.argv[2], sys.argv[3:]
print('enum { BITS = %s, CALLS = 8 };' % bits)
for k, n in enumerate(names):
    rows = re.findall(r'\[([\d ]*)\]', open(d + '/pieces/' + n).read())
    print('extern uint32_t p%d[] __asm__("%s");\nstatic const short n%d[] = {%s-1};' % (k, n, k, ''.join('%d,%s,' % (i, x) for i, r in enumerate(rows) for x in set(r.split()))))
    names[k] = '{p%d, n%d, %d}' % (k, k, len(rows))
print('static const struct { uint32_t *at; const short *needs; int n; } pieces[] = {%s};' % ', '.join(names))
E
