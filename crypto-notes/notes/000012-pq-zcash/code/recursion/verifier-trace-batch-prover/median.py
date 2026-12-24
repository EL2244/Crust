#!/usr/bin/env python3
# Reads several passes of a timing program and keeps, for each kind of line, the pass with the median first time.
import re,sys
o={}
for l in sys.stdin:
    m=re.search(r'(prove|tuned|total|trial) ([0-9.]+)',l); k=re.match(r'.*?(shape \d+|tier \d|:|trial)',l)[0]
    o.setdefault(re.match(r'.*?shape \d+',l)[0] if 'shape' in l else k,[]).append((float(m[2]),l))
for v in o.values(): sys.stdout.write(sorted(v)[len(v)//2][1])
