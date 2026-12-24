"""The rows and accept tables of code/all-live, read from its source, and the counts of 4,000 sums that fit, from its vectors."""
import os
import re

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "all-live", "src")
RESERVE = 2 * 1183**2


def rows():
    params, tables = (open(os.path.join(SRC, f)).read() for f in ("params.rs", "tables.rs"))
    fits, out = dict(re.findall(r"^(.*) = (\d+)$", open(os.path.join(SRC, "..", "vectors", "fit.txt")).read(), re.M)), []
    for kind in ("NARROW", "STOCK"):
        body = re.search(r"const %s: .*?= \[(.*?)\n\];" % kind, params, re.S).group(1)
        for line in re.findall(r"\[(.*?)\]", body):
            t, n, v, b, bits, hidden, attempts, cells, *rest = (int(x.replace("_", "")) for x in line.split(","))
            words = re.search(r"const %s_%d_%d: .*?= \[(.*?)\];" % (kind, t, n), tables, re.S).group(1)
            table = [int(w, 16) for w in re.findall(r"0x([0-9a-f]+)", words)]
            assert len(table) == 20 * cells + 2
            out.append(dict(kind=kind.lower(), t=t, n=n, h=n - t + 1, V=v, B=b / 10000, b=b, bits=bits, hidden=hidden,
                            K=attempts, cells=cells, weights=rest[:5], dense=rest[5], table=table,
                            gamma=1 - RESERVE / v, fit=int(fits["%s %d of %d" % (kind.lower(), t, n)])))
    return out
