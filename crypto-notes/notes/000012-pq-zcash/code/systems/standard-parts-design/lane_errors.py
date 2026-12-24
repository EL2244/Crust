"""E.5: the largest round error that the lanes add to A, at two list parameters."""
import contextlib
import io
from math import log2

with contextlib.redirect_stdout(io.StringIO()):
    from shapes import Q, shapes


def level_zero_error(s, M):
    """The worse of the query round and the fold rounds of the first commitment."""
    A, L, B = s.level(0, M)
    return max(2.0 ** -s.g[0] * ((A - 1) / s.n[0]) ** s.t[0], (B + 2 * L) / Q)


print("shape     M of Appendix G: L0, bits    least M with 132 bits: L0, bits")
for name, s in shapes:
    if s.e:
        least = next(M for M in range(4, 1025) if level_zero_error(s, M) <= 2.0**-132)
        row = [(M, s.level(0, M)[1]) for M in (s.best_M(0), least)]
        print(f"{name:8}", "    ".join(f"{M:5}: {L:7.0f}, {-log2(2**s.e * L / Q):5.1f}" for M, L in row))
