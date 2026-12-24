"""Moment-matched rejection: the numbers of proofs/moment-matching.md.

Run: python3 moment_matching.py

Inputs: the table of the row B = 0.0175, m = 18, slope 5.125 (cells 60 to 201, below, as 2^64 W in hexadecimal;
cells 0 to 59 have W = 1), the order alpha = 128 and the budget 2^-59 on the leading term. The script recomputes the
pass rate and slope of the table, its Hermite coefficients, the chi-square distance of one answer and the main term of
the masked-sum bound for six answers, the same for the plain rule, the least slope at which the plain rule meets the
budget, the largest roots of He_j, and the term of each order. Last it rebuilds the table by the convex program
(Newton's method on the dual, 60 digits) and compares.
"""
import json
from mpmath import mp, mpf, exp, sqrt, pi, log, erfc, factorial, binomial, matrix, lu_solve, findroot
import numpy as np

mp.dps = 60
B, M_MATCH, H, ALPHA, BUDGET_LOG2, J = mpf("0.0175"), 18, 6, 128, -59, 60
TABLE = """
60  F46585878A802151 D9D7691B6F27C072 FF440D3600199FD6 FED1E30EAAA12FA1 FE5FEBF8B081256E
 65  FDEE27DD29614376 FD7C96A5373732A0 FD0B383A06420DDB FC9A0C84CD05EF41 FC29136ECC477EF0
 70  EC6E8615E8FA01E3 E8F5B04706B6D844 EF0F689625032E87 F6EA9AE56A288200 F9F72A3BBE4818CE
 75  F9875F059C8EA61D F917C5D0964F53F3 F7D73367C917FC84 F3D076C2454255FD F0B1A614E2DD8D28
 80  EF05374530784E6F EEC3D2E9FB3DE00C EF822C5ECDA959FC F0AA4F8379FFF886 F1AED398A07F275D
 85  F22DA0AC9CAC9063 F1FED4B489FB8FAA F131B39111F28091 EFFCE9DB4E11FD70 EEA8C422F2297953
 90  ED79A7DDE5DBEC55 EC9F9C2D0DFE4004 EC2D98059F3D3B9F EC191EDA8278AEEA EC40DDA0AEDD72B5
 95  EC77BBBC80600300 EC914AB62520256A EC6CA5D8E0C79237 EBFB85CD2D6EEC9B EB4457B87D2D8CBF
100  EA5F501C09171938 E96F7ECE1A12B85F E899ACFFEDA51C6C E7FB2ACE2A2BC67B E7A29D4A9E0D2FE1
105  E78C61B73585682A E7A35134ED6094BD E7C5C01E5B74C4CF E7CDAA54B6D7ADB1 E79A45BA904FA7C3
110  E718D205E32DA583 E64A877E6A4D275B E54601E6B4E52EBE E43362CE7AAFCEF6 E3438512E9E71604
115  E2A3C93268781F8D E27105003EE6FDA9 E2ACBE1A6C6EBFE2 E337DB44C7C241DF E3D546C7AA6FEE33
120  E4359127CC45BF06 E40AA1C3A1AEDB36 E32032D0496B31D0 E173A55EAD1BC807 DF443219275AD704
125  DD1431A4C67848CE DB95B4F7BBB567AA DB8047B55477B384 DD53891C668B8D2E E111DF9630D07DCD
130  E2A6400364840221 E240E24BBAFBC5FD E1DBB1E8132B0714 E176AEC41B096FC2 E111D8CB89BC06FA
135  D72D54A051C07F46 CC440E4508413A86 CD1AC2E9F6D2F10B DF804306D8063A3A DF1C4DB844222DBB
140  DEB8851C21C71D3B DE54E91E67E6BA7B DDF179AB167FE521 DD8E36AE369AAB0B DD2B2013DA444A09
145  DCC835C81C8B32EA DC6577B7217B0DEA DC02E5CD1618C075 C08C09184B1AF4BD B8F0AD9901D821C6
150  DADC3832DA7D10CB DA7A561F02F0F59B DA189FCF823AEBC2 D9B71530BAE40CB4 D955B62F1852FD3F
155  D8F482B70EC7FE0D D8937AB51B58FD84 D8329E15C3EDAAF0 D7D1ECC5973B8B0B D77166B12CC20DD0
160  D7110BC524C6A5AA D6B0DBEE2850DFED D650D718E9267EA9 D5F0FD3221C793C6 D5914E26956A9D7B
165  D531C9E30FF8A40E D4D27054660958E9 D473416774DF36FD D4143D092263A475 D3B563265D2315BC
170  D356B3AC1C4931C9 D2F82E875F9CF7C6 D299D3A52F7CE5FA D23BA2F29CDB2209 D1DD9C5CC139A27F
175  D17FBFD0BEA659A4 D1220D3BBFB761AB D0C4848AF7872A1B D06725ABA1B0A696 D009F08B024B7EE2
180  CFACE51665E84042 CF50033B218C901D CEF34AE692AF5FEE CE96BC061F352282 CE3A5687356C027F
185  CDDE1A574C081A3D CD820763E21FACE1 CD261D9A7F2760CE CCCA5CE8B2EE7B56 CC6EC53C159B1DC4
190  CC13568247A683A1 CBB810A8F1D94255 CB5CF39DC5478A05 CB01FF4E7B4D67C4 CAA733A8D58B090C
195  CA4C909A9DE10085 C9F21611A66C8C13 C997C3FBC983DC31 C93D9A46E9B25C99 C8E398E0F1B4FE34
200  C889BFB7D4768254 C7FDA20BF449C2A8
"""
W = [mpf(1)] * 60 + [mpf(int(w, 16)) / mpf(2) ** 64 for line in TABLE.split("\n") if line.strip() for w in line.split()[1:]]
assert len(W) == 202
edges = [mpf("-inf")] + [mpf(-10) + mpf(k) / 10 for k in range(201)] + [mpf("inf")]
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
Phi = lambda x: mpf(1) if x == mpf("inf") else (mpf(0) if x == mpf("-inf") else erfc(-x / sqrt(2)) / 2)


def he(x, n):
    """He_0(x) .. He_n(x)."""
    h = [mpf(1), x]
    for j in range(1, n):
        h.append(x * h[j] - j * h[j - 1])
    return h


def cell_moments(shift, n):
    """m[j][k] = integral over cell k of phi(t) h_j(t + shift) dt, h_j = He_j / sqrt(j!)."""
    F = []
    for x in edges:
        if x == mpf("inf"):
            F.append([mpf(1)] + [mpf(0)] * n)
        elif x == mpf("-inf"):
            F.append([mpf(0)] * (n + 1))
        else:
            h, p = he(x, n), phi(x)
            F.append([Phi(x)] + [-p * h[i - 1] for i in range(1, n + 1)])
    C = [[binomial(j, i) * shift ** (j - i) for i in range(j + 1)] for j in range(n + 1)]
    out = [[None] * (len(edges) - 1) for _ in range(n + 1)]
    for k in range(len(edges) - 1):
        d = [F[k + 1][i] - F[k][i] for i in range(n + 1)]
        for j in range(n + 1):
            out[j][k] = sum(C[j][i] * d[i] for i in range(j + 1)) / sqrt(factorial(j))
    return out


mom = cell_moments(B, J)          # moments of phi(t) h_j(t + B), t the score
K = len(W)
p = sum(W[k] * mom[0][k] for k in range(K))
slope = (-log(p) - B * B / 2) / B
Rhat = [sum(W[k] * mom[j][k] for k in range(K)) / p for j in range(J + 1)]  # R_hat_j = E R(Z) h_j(Z)
l2 = lambda x: float(log(x, 2))
chi_direct = sum(W[k] ** 2 / p ** 2 * exp(B * B) * (Phi(edges[k + 1] - B) - Phi(edges[k] - B)) for k in range(K)) - 1


def main_term(R, h):
    """L = sum_r C(h, r) N_r^r with N_r^2 = sum_j (r/h)^j R_j^2."""
    return sum(binomial(h, r) * sqrt(sum((mpf(r) / h) ** j * R[j] ** 2 for j in range(1, J + 1))) ** r for r in range(1, h + 1))


print("table: p =", mp.nstr(p, 9), " slope =", mp.nstr(slope, 5))
print("table: largest |R_hat_j| for j <= 18, log2 =", round(l2(max(abs(Rhat[j]) for j in range(1, M_MATCH + 1))), 1))
print("table: R_hat_19 =", mp.nstr(Rhat[19], 3), " R_hat_20 =", mp.nstr(Rhat[20], 2))
print("matched, one answer alone: log2 chi^2 =", round(l2(chi_direct), 1), " (sum of R_hat_j^2 to order 60:", round(l2(sum(Rhat[j] ** 2 for j in range(1, J + 1))), 1), ")")
print("matched, masked sum of six: log2 L^2 =", round(l2(main_term(Rhat, H) ** 2), 1))


def clip(kappa):
    """The plain rule R = min(e^(B(u + kappa)), 1)/Z: its Hermite coefficients and chi-square distance."""
    p0, u0 = exp(-kappa * B - B * B / 2), -kappa
    pp = Phi(u0 - B) + p0 * (1 - Phi(u0))
    R = []
    for j in range(J + 1):
        t, hh, hu = u0 - B, he(u0 - B, J + 1), he(u0, J + 1)
        a = sum(binomial(j, i) * B ** (j - i) * (Phi(t) if i == 0 else -phi(t) * hh[i - 1]) for i in range(j + 1))
        b = (1 - Phi(u0)) if j == 0 else phi(u0) * hu[j - 1]
        R.append((a + p0 * b) / pp / sqrt(factorial(j)))
    chi = (exp(B * B) * Phi(u0 - 2 * B) + p0 * p0 * (1 - Phi(u0))) / pp ** 2 - 1
    return R, chi


Rc, chic = clip(slope)
print("plain rule at the same slope: alone log2 chi^2 =", round(l2(chic), 1), "; six masked log2 L^2 =", round(l2(main_term(Rc, H) ** 2), 1))

# Least slope at which the plain rule's leading term (alpha^2/2) L^2 meets 2^-59: masked sums of h, and h answers seen alone.
lead = lambda x2: l2(mpf(ALPHA) ** 2 / 2 * x2)
for h in (2, 3, 4, 6):
    kappa = findroot(lambda l: lead(main_term(clip(l)[0], h) ** 2) - BUDGET_LOG2, mpf(7))
    print("plain rule, masked sum of", h, ": least slope", mp.nstr(kappa, 3))
kappa = findroot(lambda l: lead(H * clip(l)[1]) - BUDGET_LOG2, mpf(8.6))
print("plain rule, six answers each seen alone: least slope", mp.nstr(kappa, 3))

# Largest roots of He_j for j = m/2 + 1.
for m in (20, 18, 16, 14, 12):
    j = m // 2 + 1
    c = np.polynomial.hermite_e.herme2poly([0] * j + [1])
    print("m =", m, " largest root of He_" + str(j), "=", round(float(max(np.roots(c[::-1]).real)), 2))

# The log2 of each order's term, one answer alone and in the masked sum of six.
bars = lambda R: [None if abs(R[j]) < mpf(2) ** -60 else round(l2(R[j] ** 2), 2) for j in range(1, 31)]
six = lambda R: [None if abs(R[j]) < mpf(2) ** -60 else round(l2(H * H * R[j] ** 2 / mpf(H) ** j), 2) for j in range(1, 31)]
print("terms by order:", json.dumps({"clipOne": bars(Rc), "clipSix": six(Rc), "matchOne": bars(Rhat), "matchSix": six(Rhat)}))

# Rebuild the table: minimise sum_k w'_k (W_k/W0_k - 1)^2 subject to E W = p, R_hat_1..m = 0 and W <= min(1, 1.02 W0).
w = mom[0]
target = [Phi(edges[k + 1] + B) - Phi(edges[k] + B) for k in range(K)]


def solve(kappa, m, al0):
    pp = exp(-kappa * B - B * B / 2)
    ps0 = [pp * target[k] / w[k] for k in range(K)]
    Hm = [[mom[j][k] / w[k] for k in range(K)] for j in range(m + 1)]
    hi = [min(mpf(1), ps0[k] * mpf("1.02")) for k in range(K)]

    def ev(al):
        raw = [ps0[k] * (1 + sum(al[j] * Hm[j][k] for j in range(m + 1))) for k in range(K)]
        ps = [min(hi[k], max(mpf(0), raw[k])) for k in range(K)]
        g = [sum(ps[k] * mom[j][k] for k in range(K)) / pp - (1 if j == 0 else 0) for j in range(m + 1)]
        D = sum(w[k] * ps0[k] * (ps[k] / ps0[k] - 1) ** 2 for k in range(K)) / (2 * pp) - sum(al[j] * g[j] for j in range(m + 1))
        return raw, ps, g, D
    al = list(al0)
    raw, ps, g, D = ev(al)
    for _ in range(60):
        if max(abs(x) for x in g) < mpf(10) ** -30:
            return al, ps
        free = [k for k in range(K) if 0 < raw[k] < hi[k]]
        Hs = matrix(m + 1, m + 1)
        for i in range(m + 1):
            u = [w[k] * ps0[k] * Hm[i][k] / pp for k in free]
            for j in range(i, m + 1):
                Hs[i, j] = Hs[j, i] = sum(u[x] * Hm[j][k] for x, k in enumerate(free))
        st, s = lu_solve(Hs, matrix([-x for x in g])), mpf(1)
        while True:
            al2 = [al[j] + s * st[j] for j in range(m + 1)]
            r2 = ev(al2)
            if r2[3] >= D - mpf(10) ** -50:
                break
            s /= 2
        al, (raw, ps, g, D) = al2, r2
    raise RuntimeError("no table")


al, kappa = [mpf(0)] * (M_MATCH + 1), mpf("8.5")
while True:
    al, ps = solve(kappa, M_MATCH, al)
    if kappa <= mpf("5.125"):
        break
    kappa = max(mpf("5.125"), kappa - (mpf("0.25") if kappa > 6.6 else mpf("0.125")))
print("solver at slope 5.125: largest difference from the table's W, log2 =", round(l2(max(abs(ps[k] - W[k]) for k in range(K)) + mpf(2) ** -200), 1))
