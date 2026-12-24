"""The divergence of one coefficient of Sample at each variance of suites 6 to 10, of the one-round form with no stamp and of the rows for renewal and for one matrix.

Run: python3 variant_sampler.py   (about five minutes on one core; it uses all cores)
sampler.py covers suites 1 to 5 up to five parties, and larger_groups.py the larger rows. Suites 11 and 12 have the rows of suites 2 and 4.
"""
import sys

from _divergence import report
from _options import ROWS
from _variant_rows import lines, rows

# The form with no stamp: V, the variances of a free part, and those of a column. Its pieces are among those of suite 6.
PLAIN = """\
127079525 965922633 26831194 17589 484
145547650 1120572410 17508954 23480 380
131618574 978667521 27185219 17602 484
148281719 1164528110 18195762 23843 385
133605194 1022313081 28397595 17900 492
141548374 894938943 24859425 18215 501
134328032 1083045298 30084601 18298 504
81248826 1598398870 24974992 25636 413
82168445 1762729829 27542663 26556 428
81845302 1968199337 30753124 27839 448
71668357 567681091 15768929 19884 548
79631170 910538360 14227172 28312 455
"""

if __name__ == "__main__":
    found = {(2**32 - 16, 1), (2**28, 1)}  # the blur of the open form
    for suite in (6, 7, 8, 10):
        for r in rows(suite):
            noise = r["more"][1:5] if suite == 10 else r["more"][:2] + r["more"][4:6]
            found |= {(32 * r["V"], 1), (r["V"], 1), (r["vp1"], 256), (r["vp2"], 256)} | {(x, 1) for x in noise if x}
    for head, *ranks in lines(9):
        found |= {(f * rank[0], 1) for rank in ranks for f in (1, 32)} | {(head[2], 256), (head[3], 256)}
    for line in PLAIN.splitlines():
        v = [int(x) for x in line.split()]
        found |= {(32 * v[0], 1)} | {(x, 1) for x in v}
    for v in ([int(x) for x in line.split()] for name, _, _, line in ROWS if name != "suite 7"):
        found |= {(32 * v[5], 1), (v[5], 1), (v[2], 256), (v[3], 256), (v[12], 1), (v[13], 1)}
    sys.exit(report(found))
