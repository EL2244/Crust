"""rows.py FILE ..: one row for each formula or layout from the timings of several processes: the second lowest by
backend, with its width, and the largest spread among the backends (second highest less second lowest, over the latter)."""
import csv, sys
files = [list(csv.reader(open(f))) for f in sys.argv[1:]]
head, found, backends = files[0][0], {}, {}
for row in (r for f in files for r in f[1:]):
    *key, backend, width, time = row
    found.setdefault(tuple(key), {}).setdefault(backend, []).append((float(time), width))
    backends[backend] = 1
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(head[:-3] + ['%s %s' % (b, x) for b in backends for x in (head[-1], 'width')] + ['spread'])
for key, by in found.items():
    low = {b: sorted(v)[1] for b, v in by.items()}
    spread = max((sorted(v)[-2][0] - low[b][0]) / max(low[b][0], 1) for b, v in by.items())
    out.writerow(list(key) + [x for b in backends for x in low.get(b, ('', ''))] + ['%.2f' % spread])
