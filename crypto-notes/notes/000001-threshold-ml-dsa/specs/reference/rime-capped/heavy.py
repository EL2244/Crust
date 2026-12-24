"""Inputs for the vectors of Reset, on which each row in turn decides the answers of Under."""
from capped import Record, np


def heavy(Counts, terms, r):
    """The bound of Reset on matrices where row r has the largest eigenvalue and the next row the largest diagonal entry."""
    n = Counts(Record(P=Record(Qa=0, Q=0, B1=0, B2=0, bA=8560, bB=38657), way=0), 1)
    j, at, rows = np.arange(128), np.arange(256), len(n.Hs)
    a, b = np.maximum(at[:, None], at), np.minimum(at[:, None], at)
    n.Gs = np.where(j == 0, terms, (j**3 + 5 * j) % 251 % 5 - 2)
    for rho in range(rows):
        n.Hs[rho] = (131 * a * a + b**3 + 17 * a * b + 7 * rho) % 65521 % 5 - 2 + ((a - b) % 16 == 0) * (20 + r if rho == r else 10)
    n.Hs[(r + 1) % rows][0, 0] = 48
    n.top = 490 * n.P.bB
    n.Reset()
    return str(n.top)
