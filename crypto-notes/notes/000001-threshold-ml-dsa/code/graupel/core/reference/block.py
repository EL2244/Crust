"""Section 5 (the block in the clear) and section 6 (the test)."""
import numpy as np
from params import P, P4, TUNED
from hashes import Xof
from ring import xi_table, rot

def step_table(widths, values):
    t = np.zeros(385, dtype=np.int64); x = 17
    for w, v in zip(widths, values):
        t[x:x + w] = v; x += w
    assert x == 385, 'runs must tile 17..384'
    return t

STEP0 = step_table(TUNED['step0_widths'], TUNED['step0_values'])
STEP1 = step_table(TUNED['step1_widths'], TUNED['step1_values'])

def step(tab, phi):
    return np.sign(phi) * tab[np.abs(phi)]

_V = None
def vandermonde():
    global _V
    if _V is None:
        xi = xi_table()
        Ve = np.zeros((256, 256), dtype=np.int64); Vo = np.zeros((256, 256), dtype=np.int64)
        for a in range(256):
            for n in range(256):
                v = pow(xi[a], n, P) * pow(7, n // 2, P) % P
                (Ve if n % 2 == 0 else Vo)[a, n] = v
        _V = (Ve, Vo)
    return _V

def residues(bid, i, g, r):
    s = Xof(b'graupel/generator' + bytes(bid) + bytes([i, g, r]))
    out = []; run = 0
    while len(out) < 512:
        buf = s.read(2 * (512 - len(out)))
        for t in range(0, len(buf), 2):
            w = buf[t] | (buf[t + 1] << 8)
            if w < 85 * P: out.append(w % P); run = 0
            else:
                run += 1
                if run == 256: out.append(0); run = 0
    return np.array(out, dtype=np.int64)

def nu_all(bid):
    """nu[i, g, r, a] as (re, im) with value re + im sqrt7 in G1."""
    Ve, Vo = vandermonde()
    al = np.zeros((8, 8, 48, 256), dtype=np.int64); alp = np.zeros_like(al)
    for i in range(8):
        for g in range(8):
            for r in range(48):
                x = residues(bid, i, g, r)
                al[i, g, r] = x[:256]; alp[i, g, r] = x[256:]
    # alpha(xi sqrt7) = Ve al + sqrt7 Vo al ; 707 sqrt7 (p + q sqrt7) = 707*7 q + 707 p sqrt7
    pe = al @ Ve.T % P; po = al @ Vo.T % P
    qe = alp @ Ve.T % P; qo = alp @ Vo.T % P
    re = (pe + 707 * 7 * qo) % P
    im = (po + 707 * qe) % P
    return re, im

def centre(x, m):
    x = x % m
    return np.where(x > m // 2, x - m, x)

ROT = np.array([[rot(a, s) for a in range(256)] for s in range(128)])   # ROT[s, a] = rot(a, s)

def phis(bid, seed):
    """seed = (re, im) arrays (3, 3, 20, 256): k_b[z, m, a]. Returns phi (8, 3, 20, 256) centred."""
    nre, nim = nu_all(bid)
    kre, kim = seed
    phi = np.zeros((8, 3, 20, 256), dtype=np.int64)
    for g in range(8):
        Ag = ROT[16 * g]
        for d in range(16):
            Agd = ROT[16 * g + d]
            Nre = nre[:, g, d::16][:, :3][..., Ag]   # (8, b=3, a): nu_{i,g,16b+d}[rot(a,16g)]
            Nim = nim[:, g, d::16][:, :3][..., Ag]
            Kre = kre[..., Agd]; Kim = kim[..., Agd]  # (b, z, m, a)
            phi += np.einsum('iba,bzma->izma', Nre, Kre) + 7 * np.einsum('iba,bzma->izma', Nim, Kim)
            phi %= P
    return centre(2 * phi, P)

def quarter_signs(phi):
    h = np.maximum(np.abs(phi) - 1, 0) // 96
    return (-1) ** (h // 2), (-1) ** h

G0 = np.array([1, 1, -1, 1, -1, 1, -1, -1, 1, 1]); G1 = np.array([1, 1, -1, 1, 1, 1, 1, 1, -1, -1])
def sh(m, i): return 10 * (m // 10) + (m + i) % 10
SH = np.array([[sh(m, i) for i in range(10)] for m in range(20)])
XOR128 = np.array([a ^ 128 for a in range(256)])

def mix(t0, t1):
    n0 = np.zeros_like(t0); n1 = np.zeros_like(t0)
    for i in range(10):
        n0 += G0[i] * t0[SH[:, i]] + G1[i] * t1[SH[:, i]]
        n1 += G0[(-i) % 10] * t1[SH[:, i]] - G1[(-i) % 10] * t0[SH[:, i]]
    for k in range(9):
        if k < 7: r = n1[:, ROT[2**k]]
        elif k == 7: r = n1[:, XOR128]
        else: r = n1[(np.arange(20) + 10) % 20]
        n0, n1 = n0 + r, n0 - r
    return n0, n1

def place(k, j):
    if k < 6: return (2 * (k // 3) + j % 2, 6 * (k % 3) + j // 2)
    return [(1, 5), (1, 11), (1, 17), (0, 18), (1, 18), (0, 19), (1, 19), (2, 18), (3, 18), (2, 19), (3, 19)][j]

AT = [31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202]
MASKW = [(P4 + 2**i) // 2**(i + 1) for i in range(12)]

def attempt(k, wire, sign, W8):
    x = np.array([wire[place(k, j)[0], place(k, j)[1]] for j in range(11)])
    m = [5, 11, 17][k % 3]; d = 2 * (k // 3)
    bit = [(1 - sign[3, m, rot(AT[i], d)] * sign[3, m, rot(AT[i], d + 1)]) // 2 for i in range(12)]
    r = sum(int(b) * w for b, w in zip(bit, MASKW))
    cell = 16 * bit[0] + 8 * bit[1] + 4 * bit[2] + 2 * bit[3] + bit[4]
    base = [0, 2, 3, 4, 6, 8, 9][k]
    s = lambda i: int(W8[base + 10 * (i // 256), i % 256])
    (n1, w1), (n2, w2) = TUNED['squares']
    U1 = sum(s(i) for i in range(n2, n2 + n1)); U2 = sum(s(i) for i in range(n2))
    rows = [5, 11, 17, 15, 1, 7]
    t = lambda i: int(W8[rows[(219 * k + i) // 256], (219 * k + i) % 256])
    sm = []
    for cnt, w in TUNED['smoothing']: sm += [w] * cnt
    U3 = sum(sm[i] * t(i) for i in range(len(sm)))
    E = w1 * U1**2 + w2 * U2**2 + U3 + TUNED['E0']
    return dict(x=x.astype(np.int64), Er=(E + r) % P4, cell=int(cell), E=E, r=r, bits=bit)

def block_clear(bid, seed):
    phi = phis(bid, seed)
    W = np.zeros((9, 20, 256), dtype=np.int64)
    for i in range(3):
        for z in range(3):
            W[3 * i + z] = step(STEP0, phi[i, z]) + step(STEP1, phi[3 + i, z])
    sg = [quarter_signs(phi[6]), quarter_signs(phi[7])]
    sign = np.zeros((4, 20, 256), dtype=np.int64)
    for w in range(4):
        s = sg[w // 2][w % 2]
        sign[w] = s[0] * s[1] * s[2]
    n0, n1 = mix(W[0] + W[1], W[2] + W[3]); n2, n3 = mix(W[4] + W[5], W[6] + W[7])
    wire = np.stack([n0 + n2, n1 + n3, n0 - n2, n1 - n3]) * sign
    atts = [attempt(k, wire, sign, W[8]) for k in range(7)]
    return dict(phi=phi, W=W, sign=sign, wire=wire, attempts=atts)

# ---------------- section 6 ----------------
def negmul(a, b):
    a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64)
    full = np.convolve(a, b); out = full[:256].copy(); out[:len(full) - 256] -= full[256:]
    return out

def star(a):
    a = np.asarray(a); out = np.zeros_like(a); out[0] = a[0]; out[1:] = -a[:0:-1]
    return out

def u_of(x, s):
    rho = TUNED['rho']
    u = np.zeros(256, dtype=np.int64)
    for j in range(11):
        u += (1 if j < 5 else rho) * negmul(x[j], star(s[j]))
    return u

def ccstar(c): return negmul(c, star(c))

def e_of(c):
    cc = ccstar(c); e = cc[:128].copy(); e[0] = 1
    return e

def key_a(s):
    rho = TUNED['rho']
    a = np.zeros(256, dtype=np.int64)
    for j in range(11):
        a += (1 if j < 5 else rho * rho) * negmul(s[j], star(s[j]))
    return a

def key_test(s):
    a = key_a(s)
    lhs_sq = 1250 * int(np.sum(a[1:128].astype(object)**2))
    # 49 a0 + 2 sqrt(X) <= B^2  <=>  2 sqrt(X) <= B^2 - 49 a0 (exact in integers)
    rhs = TUNED['key_test_bound']**2 - 49 * int(a[0])
    return rhs >= 0 and 4 * lhs_sq <= rhs * rhs

def v_of(Er, c, u, e, Gam):
    return (int(Er) - TUNED['u_weight'] * int(np.dot(c, u)) - int(np.dot(e.astype(object), np.asarray(Gam, dtype=object)))) % P4

def range_of(vp): return (32 * (vp // P**3)) // P

def accepts(vp, cell):
    lo, hi = TUNED['window']
    return lo <= (range_of(vp) - cell) % 32 <= hi

def refused(vp):
    return np.array([0 if accepts(vp, c) else 1 for c in range(32)], dtype=np.int64)
