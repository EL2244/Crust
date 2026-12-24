# The multiplication modulo t^9 - 2 as a Toeplitz matrix in 3 x 3 blocks: six block products, and the multiple of p that makes the differences positive.
import random
from fractions import Fraction
from kit import *
# the formula drawn, checked on random limbs
for _ in range(50):
    a, b = ([random.getrandbits(58) for _ in range(9)] for _ in range(2))
    d = lambda m: a[m] if m >= 0 else 2 * a[m + 9]
    T = lambda ss, x: [sum(d(i - j + 3 * s) * x[j] for j in range(3) for s in ss) for i in range(3)]
    x = [b[0:3], b[3:6], b[6:9]]; sub = lambda u, v: [p - q for p, q in zip(u, v)]
    A, B, C_ = T([-1], sub(x[1], x[2])), T([0], sub(x[0], x[2])), T([1], sub(x[0], x[1]))
    rows = [[p + q + r for p, q, r in zip(T([-2, -1, 0], x[2]), A, B)], [p - q + r for p, q, r in zip(T([-1, 0, 1], x[1]), A, C_)],
            [p - q - r for p, q, r in zip(T([0, 1, 2], x[0]), B, C_)]]
    assert sum(rows, []) == [sum(d(k - j) * b[j] for j in range(9)) for k in range(9)]
s = SVG(540, 766, aria="A nine by nine Toeplitz matrix in three by three blocks, evaluated with six block products, and the biased limbs obtained by adding p")
s.title("Toeplitz matrix-vector product for P-521\nin six block products instead of nine", "Each square is a word product. Dashed blocks reuse a product.")
H = {'A': (P['blue'], '#9cc9e8'), 'B': (P['vermil'], '#e29a9d'), 'C': (P['orange'], '#f7d68a'), 'S': (P['ink'], P['g5'])}
kind = {(0, 0): 'B', (2, 2): 'B', (0, 1): 'A', (1, 2): 'A', (1, 0): 'C', (2, 1): 'C', (0, 2): 'S', (1, 1): 'S', (2, 0): 'S'}
for (i, j), k in kind.items(): assert kind[2 - j, 2 - i] == k and i - j == (2 - j) - (2 - i)
c, g, y0 = 22, 6, 176; w = 3 * c + g
mn = lambda n: str(n).replace('-', '−')
def tile(x, y, fill):
    for u in range(3):
        for v in range(3): s.rect(x + c * u, y + c * v, c - 1.5, c - 1.5, fill=fill)
for x0, folded in ((24, False), (306, True)):
    s.text(x0, 134, "54 word products" if folded else "81 word products", bold=True)
    for (i, j), k in kind.items():
        x, y = x0 + w * j, y0 + w * i; col, wash = H[k]
        if folded and i + j > 2: s.rect(x, y, 3 * c - 1.5, 3 * c - 1.5, stroke=col, sw=1.2, dash="4 3")
        else: tile(x, y, wash)
        lab = f"T_{{{mn(i - j)}}}" if not folded else (f"S_{i}" if k == 'S' else ('−' if i + j > 2 else '+') + k)
        s.math(x + 1.5 * c - 1, y + 1.5 * c + 7, lab, size=24, color=P["ink"], anchor="middle", bold=True, halo=True)
    if not folded:
        for j in range(3): s.math(x0 + w * j + 1.5 * c, y0 - 10, f"x_{j}", size=20, anchor="middle")
for i in range(3): s.math(272, y0 + w * i + 1.5 * c + 6, "=", size=22, color=P['sub'], anchor="middle")
y = 428
for k, (l, r) in enumerate((("A = T_{−1}(x_1 − x_2)", "S_0 = (T_{−2} + T_{−1} + T_0) x_2"), ("B = T_0(x_0 − x_2)", "S_1 = (T_{−1} + T_0 + T_1) x_1"),
                            ("C = T_1(x_0 − x_1)", "S_2 = (T_0 + T_1 + T_2) x_0"))):
    s.math(24, y + 28 * k, l, size=19, color=H['ABC'[k]][0], bold=True); s.math(262, y + 28 * k, r, size=19)
s.rule(512)
s.rich(24, 544, "Biased limbs: adding $p$ keeps differences non-negative", bold=True)
cs = [3, 3, 3, 2, 2, 2, 1, 1, Fraction(1, 2)]
W = [int(cs[i] * 2**58 - (cs[i - 1] if i else 2 * cs[8])) for i in range(9)]; top = [2**58 - 1] * 8 + [2**57 - 1]
assert sum(v << 58 * i for i, v in enumerate(W)) == 2**521 - 1 and all(W[i] >= W[j] + top[j] for i in range(6) for j in range(i + 3, 9, 3))
u, base, bw, x0 = 34, 712, 34, 84
for lev in range(5):
    s.line(x0 - 10, base - u * lev, 516, base - u * lev, color=P['rule'] if lev else P['outline'], w=1)
    s.text(x0 - 18, base - u * lev + 5, lev, size=15.5, color=P['faint'], anchor="end")
s.math(24, base - 2.5 * u + 6, "×2^{58}", size=17, color=P['faint'])
for i in range(9):
    x = x0 + i * (bw + 8) + (i // 3) * 24
    s.rect(x, base - u * W[i] / 2**58, bw, u * W[i] / 2**58, fill=P['g5'])
    s.rect(x, base - u * (W[i] + top[i]) / 2**58, bw, u * top[i] / 2**58, fill=P['g1'])
for j in range(3):
    x = x0 + 3 * j * (bw + 8) + j * 24; s.bracket(x, x + 3 * bw + 16, base + 6, f"x_{j}", math=True, size=20, color=P['ink'])
s.text(516, base - 3 * u - 12, "range of a limb", size=15.5, color=P['g1'], bold=True, anchor="end")
s.line(436, base - 3 * u - 6, 436, base - 2 * u - 3, color=P['g1'], w=.8)
s.text(x0 + 59, base - u - 12, "limbs of p", size=15.5, color=P['sub'], anchor="middle", halo=True)
s.save("09-toeplitz")
