"""Union bounds for the statistical binding of lattice commitments over Z_q[X]/(X^256+1), q = 8380417, which splits into 256 slots.
Run: python3 ladder-machinery-binding.py
A nonzero element with coefficients in [-D, D] vanishes at s slots only if q^s <= (16 D)^256.
Bound: sum over s of C(256, s) (w^cols / q^rows)^(256 - s), times a factor for split blocks.
"""
import math
q = 8380417
def lb(n, s): return (math.lgamma(n+1) - math.lgamma(s+1) - math.lgamma(n-s+1))/math.log(2)
def bound(w, cols, rows, D, extra=0.0, n=256, q=q, only0=False):
    smax = int(n*math.log(math.sqrt(n)*D)/math.log(q)); r = cols*math.log2(w) - rows*math.log2(q)
    ts = [lb(n, s) + (n - s)*r + s*extra for s in range(0, 1 if only0 else smax + 1)]
    m = max(ts); return m + math.log2(sum(2**(t - m) for t in ts)), smax, r
rows = [
 ('binary form: 14 binary columns, 1 row, second opening of a drawn one', 2, 14, 1, 1, 0),
 ('binary form: 14 binary columns, 1 row, any two openings (crude count fails)', 3, 14, 1, 1, 0),
 ('13 binary columns, 1 row, any two openings', 3, 13, 1, 1, 0),
 ('ML-DSA-87 instance, 7 rows (2 binding), 14 columns, second opening', 5, 14, 2, 4, 0),
 ('ML-DSA-87 instance, 7 rows (2 binding), any two openings', 9, 14, 2, 4, 0),
 ('ML-DSA-87 instance, 8 rows (3 binding), 15 columns, any two openings', 9, 15, 3, 4, 0),
 ('two ML-DSA-65 instances, 8 rows (3 binding), 18 columns, second opening', 9, 18, 3, 8, 1),
 ('two ML-DSA-65 instances, 9 rows (4 binding), 19 columns, any two openings', 17, 19, 4, 8, 1),
 ('one ML-DSA-65 instance, 4 message rows, 2 binding, second opening', 9, 11, 2, 8, 0),
 ('control: one ML-DSA-65 instance, 5 message rows, 1 binding, second opening', 9, 11, 1, 8, 0),
 ('control: two ML-DSA-65 instances, 3 binding rows, any two openings', 17, 18, 3, 8, 1)]
for name, w, c, k, D, ex in rows:
    b, s, r = bound(w, c, k, D, ex); print('%-80s log2 bound %9.1f  slots <= %d  bits a coefficient %.2f' % (name, b, s, r))
