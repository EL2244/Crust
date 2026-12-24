"""Matched tables of 202 cells from code/calc/all-live/solve.py. A head line gives name; B; least and largest count of honest signers;
order; log2 of the releases; and the solver's slope, gamma, kappa and cap. Then follow 2^63 times the chances, in hexadecimal."""
from pathlib import Path

TABLES = {}
for block in (Path(__file__).resolve().parent / "_local_tables.txt").read_text().split("\n\n"):
    head, *body = block.strip().splitlines()
    name, B, h, n, order, releases, slope = head.split("; ")[:7]
    TABLES[name] = dict(B=float(B), h=int(h), n=int(n), order=float(order), releases=int(releases), slope=float(slope), table=[int(w, 16) for w in " ".join(body).split()])
