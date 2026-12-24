# formats.py : writes the table of formats as C, for test_open.c
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../recursion/masked-wallet-aggregation'))
from formats import *
print('enum { MARGIN = %d, POSITIONS = %d, NF = %d };' % (X, Z, len(FORMATS)))
print('static const struct { int n, hb, nlv; u32 lv[4][7]; u64 ad[4][3]; } TABLE[] = {')
for n, hb, lv in FORMATS:
    row = lambda x: '{' + ','.join(map(str, x)) + '}'
    print(' {%d,%d,%d,{%s},{%s}},' % (n, hb, len(lv), ','.join(row(l[:7]) for l in lv), ','.join(row(l[7:]) for l in lv)))
print('};')
