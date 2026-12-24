"""The envelopes of Tables 1 and 3 of specs/glaze-pooled-pick.md under the certificate of pooled_pick_integers.py.

Run: python3 pooled_pick_certified.py   (under a minute)
For each row the script forms A0, A1 and A2 as Follow does, takes v = T tau mean / 2^27, and rounds the end of the cover in pooled_pick_rows.py up to a multiple of 2^-12. certify then shows
P >= 1.016 exp(xi - v'/2) + 4.1 units for all real xi up to this end and all v' in v (1 +- 0.42), and P >= 4.1 units for all xi. Control: A0 lowered by 0.004 of a weight fails at a named point.
This end is the score at which the excess of the weights of K challenges over their value there has a mean of 2^-74 R for normal scores with 1% more variance than v_k. Table 2a of proofs/glaze-pooled-pick.md sets it on the shorter line of spread in _pooled_pick.py, and the last columns show that end with its verdict.
The floors in the caption of Table 3 take the same certificate with the weight set to zero: P >= 23 units, and P >= (3,001 - T - 2) / K units, which gives S_K = T + 2 + P_1 + ... + P_K over 3,000. Control: a floor of 24.5 units fails on row 17."""
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path
import pooled_pick_integers as I
exec((Path(__file__).resolve().parent / "pooled_pick_rows.py").read_text().split("ok, SPEC = True")[0])


def floor_of(n, v, R, top, units):
    """The boxes of a certificate that P is this many units or more for all xi and all v', or a point at which it is less."""
    kept, I.OVER, I.eps = (I.OVER, I.eps), Fr(0), lambda R: units * R / 2 ** 15
    found = I.certify(n, v, R, top)
    I.OVER, I.eps = kept
    return found


ok, SPEC, floors = True, printed(), []
print("number | v, K, R, end of xi times 2^12 | boxes | control | the end on the shorter line, boxes there")
said = lambda c: c if isinstance(c, int) or len(c) < 3 else "fails at xi %.2f" % c[0]
for number, fmt, _, t, *_, K in ROWS + tuple((r[0] + 10,) + r[1:] for r in ROWS):
    (R, a0, a1, a2, alpha, A4), v = SPEC[number][-6:], Fr(t * fmt.tau * SPEC[number % 10][1], 2 ** 27)
    top = Fr(ceil(end(float(v), K, R) * 2 ** 12), 2 ** 12)
    n = [(a * (P - 1) // (4 * R)) >> bits for a, bits in ((a0, 20), (a1, 32), (a2, 47))] + [alpha, A4]
    boxes, less = I.certify(n, v, R, top), I.certify([n[0] - ceil(I.scale(R) / 250)] + n[1:], v, R, top)
    ok = ok and isinstance(boxes, int) and not isinstance(less, int) and len(less) == 3 and SPEC[number % 10][2] == K
    far = ceil((np.log(pp.spread(float(v), K, 4)[2]) + float(v) / 2) * 2 ** 12)
    print("%d | %.4f, %d, %d, %d | %s | %s | %d, %s" % (number, v, K, R, top * 2 ** 12, boxes, said(less), far, said(I.certify(n, v, R, Fr(far, 2 ** 12)))))
    if number > 10:
        each, share, control = (floor_of(n, v, R, top, u) for u in (Fr(23), Fr(3001 - t - 2, K), Fr(49, 2)))
        ok = ok and isinstance(each, int) and isinstance(share, int) and (number != 17 or not isinstance(control, int) and len(control) == 3)
        floors.append("%d | %s | %.1f, %s | %s" % (number, said(each), (3001 - t - 2) / K, said(share), said(control)))
print("number | boxes for 23 units | units that put S_K over 3,000, boxes | control: 24.5 units", *floors, sep="\n")
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
