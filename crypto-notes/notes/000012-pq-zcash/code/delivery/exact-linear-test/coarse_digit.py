# Full-size toy (n = 8 x 256): h + p passes the least cube, so h needs its range; and a coarse digit shown in the
# address, redrawn until mid-cell, under extreme coins.
import random, math

R = random.Random(5)
q = 2**27
nu = 256
ka = 8
k = 32
t = 8
p = 101
n = 2048


def pk(a):
    return int.from_bytes(b''.join((x % q).to_bytes(9, 'little') for x in a), 'little')


def pm(a, b):
    c = (pk(a) * pk(b)).to_bytes(18 * nu, 'little')
    c = [int.from_bytes(c[9 * i : 9 * i + 9], 'little') for i in range(2 * nu)]
    return [(c[i] - c[i + nu]) % q for i in range(nu)]


add = lambda *v: [sum(x) % q for x in zip(*v)]
dot = lambda a, b: add(*[pm(x, y) for x, y in zip(a, b)])
U = lambda: [R.randrange(q) for _ in range(nu)]
G = lambda: [round(R.gauss(0, 3.19)) for _ in range(nu)]
T3 = lambda: [R.randrange(3) - 1 for _ in range(nu)]
cen = lambda x: (x + q // 2) % q - q // 2
RL = lambda y, D, tau: (D * (((y + tau) % q) // D) + D // 2 - tau) % q


def solve(M, y):
    M = [r + [v] for r, v in zip(M, y)]
    for c in range(k):
        pv = next((r for r in range(c, k) if M[r][c] % p), None)
        if pv is None:
            return None
        M[c], M[pv] = M[pv], M[c]
        iv = pow(M[c][c], -1, p)
        M[c] = [a * iv % p for a in M[c]]
        for r in range(k):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[c])]
    return [r[k] for r in M]


sh = lambda v, j: [(-v[i - j + k] if i < j else v[i - j]) for i in range(k)]
Bv = 262188
th = 801
hw = q / (2 * p) + Bv + th
R1 = 1066556
dist = lambda x: math.sqrt(sum(max(0, abs(cen(v)) - hw) ** 2 for v in x))
shift = []
tt = []
draws = 0
for it in range(6):
    s = [T3() for _ in range(ka)]
    A = [[U() for _ in range(ka)] for _ in range(ka)]
    a1 = [U() for _ in range(ka)]
    Lb = [[RL(v, 128, R.randrange(128)) for v in add(dot(A[i], s), G())] for i in range(ka)]
    r = [T3() for _ in range(ka)]
    rA = [dot(r, [A[i][j] for i in range(ka)]) for j in range(ka)]
    rb = dot(r, Lb)[::t]
    top = lambda w, P: ((2 * P * w + q) // (2 * q)) % P
    up = lambda y, P: (2 * q * y + P) // (2 * P)
    w1 = add(dot(a1, s), G())
    g = [[top(v, p) for v in w1[j::t]] for j in (0, t - 1)]
    be = [[cen(v - up(top(v, p), p)) for v in w1[j::t]] for j in (0, t - 1)]
    a0 = [U() for _ in range(ka)]
    w2 = add(dot(a0, s), G())[::t]
    z = [top(v, p) for v in w2]
    cols = [sh(g[0], j) for j in range(k // 2)] + [sh(g[1], j + 1) for j in range(k // 2)]
    h = solve([[cols[c][i] % p for c in range(k)] for i in range(k)], [-v % p for v in z])
    if h:
        h = [(v + 50) % p - 50 for v in h]
        for d in (0, p, 1):
            hh = h[:]
            hh[0] += d
            H = [0] * nu
            for j in range(k // 2):
                H[t * j] = hh[j]
                H[t * j + 1] = hh[k // 2 + j]
            bc = [sh(be[0], j) for j in range(k // 2)] + [sh(be[1], j + 1) for j in range(k // 2)]
            hb = [sum(hh[c] * bc[c][i] for c in range(k)) for i in range(k)]
            u = [[RL(v, 512, 7) for v in add(a0[j], pm(H, a1[j]), rA[j], G())] for j in range(ka)]
            v = [RL(a + b, 2**19, 9) for a, b in zip(rb, hb)]
            x = [a - b for a, b in zip(v, dot(u, s)[::t])]
            shift.append((d, dist(x) <= R1))
    m = 0.0063 * q
    while True:
        draws += 1
        a0 = [U() for _ in range(ka)]
        w2 = add(dot(a0, s), G())[::t]
        if all(abs(cen(v - up(top(v, 4), 4))) <= q / 8 - m for v in w2):
            break
    z = [top(v, 4) for v in w2]
    ns = math.sqrt(sum(c * c for b in s for c in b))
    c0 = int(11761 / ns)
    for sg in (1, -1):
        # worst f_u for coordinate 0 (knows s)
        fu = [[sg * c0 * (b[0] if i == 0 else -b[nu - i]) for i in range(nu)] for b in s]
        us = dot([add(a0[j], rA[j], fu[j]) for j in range(ka)], s)[::t]
        for d in (0, 1, 3):
            zz = z[:]
            zz[0] = (zz[0] + d) % 4
            x = [cen(a + up(b, 4) - sg * Bv - c) for a, b, c in zip(rb, zz, us)]
            tt.append((max(map(abs, x)) < q / 8) == (d == 0))
print('(delta h, pass):', sorted(shift))
print('coarse digit exact', sum(tt), 'of', len(tt), 'draws/addr', draws / 6)
