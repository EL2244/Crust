#!/usr/bin/env python3
"""aggregate.py PROCESSOR FILE...: joins the CSV lines of several processes of reload or mxcsr.
One line per cell: the mean over processes of each difference, and its standard error between processes.
Lines of the frame's price and of latencies: the median over processes."""
import collections, statistics, sys

cells, small = collections.OrderedDict(), collections.OrderedDict()
for name in sys.argv[2:]:
    for line in open(name):
        p = line.strip().split(",")
        if p[0] in ("frame", "latency"):
            small.setdefault(tuple(p[:3]), []).append([float(x) for x in p[3:]])
        elif len(p) >= 9 and p[-6] != "random":  # label..., state, class, calls, base, median, mean, late
            cells.setdefault(tuple(p[:-5]), []).append([float(x) for x in p[-5:]])
err = lambda v: statistics.stdev(v) / len(v) ** 0.5 if len(v) > 1 else float("nan")
if cells:
    print("processor,%s,core,class,processes,calls,base_cycles,d_median,err_median,d_mean,err_mean,d_late_share,err_late_share"
          % ("kernel,mxcsr" if len(next(iter(cells))) == 4 else "form,ssbd,distance,call_before"))
else:
    print("# frame: body, caller's MXCSR, processes, cycles of the body, cycles added by the frame\n"
          "# latency: form, ssbd, processes, cycles of store+load+add: changing word rolled, unrolled; zero rolled, unrolled")
for key, rows in cells.items():
    calls, base, median, mean, late = zip(*rows)
    print(",".join([sys.argv[1], *key, str(len(rows)), "%d" % sum(calls), "%.0f" % statistics.median(base)] +
                   ["%.2f,%.2f" % (statistics.mean(v), err(v)) for v in (median, mean)] +
                   ["%.4f,%.4f" % (statistics.mean(late), err(late))]))
for key, rows in small.items():
    print(",".join([sys.argv[1], *key, str(len(rows))] + ["%.1f" % statistics.median(c) for c in zip(*rows)]))
