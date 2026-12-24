#!/usr/bin/env python3
# python3 calc/seeds/vote_keygen_costs.py   (about fifteen seconds)
"""Key generation for self-contained votes: the slack that the committee's check leaves on a
corrupt key, what that does to the vote, the sizes of the check, the prover's attempts, and the traffic of key
generation with either dealing, beside one proof per key, at 25, 37, 64 and 100 parties and block sizes 430 and 650.
The vote's sizes come from vote_costs.py, whose parameter sl takes separate slacks on |u|_1, |u|_2, |e|_2 and the
error of W; lattice prices are published formulas used as black boxes. A label's digits are taken at their worst,
B_kappa = 128 sqrt(n_e) |e|_2, for every key."""
import sys, os
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
import numpy as np
from math import log2, sqrt, comb, ceil, floor, log, pi, exp, lgamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vote_costs as vc
CELLS = (25, 37, 64, 100); CATS = (("block size 430", 128, 430), ("block size 650", 192, 650))
rng = np.random.default_rng(7)

def omega_B(kw, nu, trials=3):
    """Largest operator norm, over the 256 embeddings, of the rounding error of B' (kw x nu ring elements, entries of the
    error uniform in [-1/2, 1/2]), the largest over a few samples; it takes |u|_2 to the part of W's error that the rounding
    of B' makes. A deployment computes it from its own public seed."""
    tw = np.exp(1j * pi * np.arange(256) / 256); best = 0
    for _ in range(trials):
        d = rng.uniform(-0.5, 0.5, size=(kw, nu, 256)); emb = np.fft.fft(d * tw, axis=2)
        best = max(best, max(np.linalg.norm(emb[:, :, k], 2) for k in range(256)))
    return float(best)

def bounds(r, lam):
    """The integer bounds B_b^2 of (V): u by the redraw test, e and W's error by tails at 2^-(lam+7). e counts the
    rounding of V to a multiple of 2^floor(a) as uniform, and W's error the rounding of the switch, scaled by Q / Q-hat."""
    nh, ne, kp, a = r['n_r'], r['digits'], r['bind_rows'], r['exact'][0]
    Bu2 = floor(2 * nh / 3 * (1 + 4 / sqrt(nh / 64)))
    var_e = 4**a + (4**floor(a) - 1) / 12
    Be2 = floor(vc.chi(ne, lam + 7)**2 * var_e)
    Bw2 = floor(vc.chi(kp, lam + 7)**2 * (4**a + 4**(r['exact'][1] - r['exact'][2]) / 12))
    return Bu2, Be2, Bw2, var_e

def slacks_exact(r, lam, om):
    """Slacks on a corrupt key after the exact check, relative to the honest sizes of the vote's cost model."""
    nh, ne, kp, a = r['n_r'], r['digits'], r['bind_rows'], r['exact'][0]
    Bu2, Be2, Bw2, var_e = bounds(r, lam); Bu = sqrt(Bu2)
    s_u1 = sqrt(nh) * Bu / (2 * nh / 3); s_u2 = Bu / sqrt(nh)
    s_e = sqrt(Be2) / (2**a * sqrt(ne))                          # against the model's honest |e|_2 = 2^a sqrt(n_e)
    honest_eh = sqrt(kp) * sqrt((2 * nh / 3) / 12 + 1 / 12)
    s_eh = (om * Bu + 0.5 * sqrt(kp)) / honest_eh
    return (round(s_u1, 3), round(s_u2, 3), round(s_e, 3), round(s_eh, 2))

def worst_digits(r):
    """B_kappa at the worst digits, 128 sqrt(n_e) |e|_2, over the model's 15 deviations of the total noise, for |e|_2 = 2^a sqrt(n_e)."""
    return 128 * sqrt(r['digits']) / (15 * 1.04 / sqrt(0.8) * sqrt((4**8 - 1) / 12))

def radius(r, lam, N, sl, every=False):
    """log2 of the radius of a set's Y and the bound E, in deviations of the total noise, at the sizes of r, by the model's own formulas."""
    d = 64; m, lf, lT, G, L0 = vc.NORMS[N]; tau, l1, op = vc.CH[(d, lam)]; k = r['rows']; nh = r['n_r']
    Bn = vc.chi(d, lam + 7); Z = 3 * vc.sigma3(k, 32, vc.EPS) * Bn; gam_e = 4 * d * sqrt(tau) * Bn; V = sqrt(2 * log(2.0**(vc.EPS + 1) * 2 * k) * 0.4) * Bn
    room = 2.0**r['logq'] / max(8 * l1 * Z + 4 * gam_e, 20 * 4 * k * V); pen = room / sqrt(room**2 - (nh * 2 / 3 / 12 + 1 / 12))
    E = 4 * Z * pen + sl[0] * 2 * nh / 3 / room * pen + sl[2] * 30
    return (log2(2**lT * E) if every else log2(2**lf * E + 2**lT * 30)), E

def priced(N, lam, target, slacks, **kw):
    """The vote priced at exactly 2^-40 with the worst digits; slacks(r) gives the four slacks at the sizes of r, with omega_B kept at its sample for the base sizes, so we iterate to a fixed point."""
    r = vc.design(N, lam, target, 40, 8, **kw)
    for _ in range(6):
        s = slacks(r); r2 = vc.design(N, lam, target, 40, 8, sl=(s[0], s[1], s[2] * worst_digits(r), s[3]), **kw)
        if r2['vote'] == r['vote'] and r2['digits'] == r['digits'] and r2['logQ'] == r['logQ']: return r2
        r = r2
    raise AssertionError("no fixed point")

def aligned_error(n=4096, trials=200):
    """A key formed after a label is hashed can point its error along the digits of one output coefficient. The coefficient then
    reaches |g|_2 |e|_2; returned in units of the worst-digit bound (at most 1) and of the tail at 2^-135 of an error fixed before the digits."""
    top = 0; own = np.random.default_rng(11)
    for _ in range(trials):
        gd = own.integers(-128, 128, n); gd[gd == -128] *= own.choice([-1, 1], (gd == -128).sum())
        e = np.round(gd / 16); top = max(top, abs(gd @ e) / np.linalg.norm(e))
    return top / (128 * sqrt(n)), top / (sqrt(2 * log(128 * 2.0**135)) * sqrt((4**8 - 1) / 12))

def zk_log2(r, lam, N):
    """log2 of N eps_zk without the queries at salts, and of the same with points that may fall on a node or coincide."""
    f = (N - 1) // 3; lq = r['logQ'] - 0.05; nr = n_proj(lam, N); cf = log2(comb(2 * f + 1, f + 1)); kf = folds(lq, lam, cf)
    blocks = [flipcp(x, lq, lam, cf) for x in (r['n_r'], r['digits'], r['bind_rows'])]
    base = 3 * nr * 2.0**(-lam - 20); nodes = sum(b['kappa'] * (b['L'] + b['kappa']) for b in blocks) * 2.0**-lq
    assert all((b['L'] + b['kappa'])**2 < 2.0**lq for b in blocks) and 1 + (kf - 1 - 3 * nr) * lq < -40000
    return round(log2(N * base), 1), round(log2(N * (base + nodes)), 1)

def n_proj(lam, N, adaptive=False):
    f = (N - 1) // 3
    return lam + 20 + ceil(log2(comb(N, f + 1) if adaptive else comb(2 * f + 1, f + 1)))

def proj_bounds(n, B, lam, nr):
    """T_b (honest projection bound), Y_b = 3 n_r T_b / 4 (mask width) and Z_b = Y_b - T_b (published bound)."""
    t = sqrt(2 * log(2) * (lam + 21)); Tb = (sqrt(n + 4) + t) / 2 * B; Yb = 3 * nr * Tb / 4
    return Tb, Yb, Yb - Tb

def slacks_inf(r, lam, N, om):
    """Slacks with binary projections alone (no sum of squares): each coordinate within 2Z of zero."""
    nh, ne, kp, a = r['n_r'], r['digits'], r['bind_rows'], r['exact'][0]; nr = n_proj(lam, N)
    Bu2, Be2, _, _ = bounds(r, lam)
    Zu = proj_bounds(nh, sqrt(Bu2), lam, nr)[2]; Ze = proj_bounds(ne, sqrt(Be2) / 2**a, lam, nr)[2]
    honest_eh = sqrt(kp) * sqrt((2 * nh / 3) / 12 + 1 / 12)
    return (3 * Zu, 2 * Zu, 2 * Ze, (om * sqrt(nh) * 2 * Zu) / honest_eh)

def nowrap(r, lam, N):
    """log2 Q minus log2 of (n + 4)(2 Z_b)^2 for each block (u, e, W's error)."""
    nr = n_proj(lam, N); Bu2, Be2, Bw2, _ = bounds(r, lam); out = []
    for n, B2 in ((r['n_r'], Bu2), (r['digits'], Be2), (r['bind_rows'], Bw2)):
        Z = proj_bounds(n, sqrt(B2), lam, nr)[2]
        out.append(floor(10 * (r['exact'][1] - log2((n + 4) * (2 * Z)**2))) / 10)
    return out

def attempts(r, lam, N):
    """Expected attempts of the prover (one root over the three blocks) and additions per attempt."""
    nr = n_proj(lam, N); Bu2, Be2, Bw2, _ = bounds(r, lam); p = 1.0
    for n, B2 in ((r['n_r'], Bu2), (r['digits'], Be2), (r['bind_rows'], Bw2)):
        Tb, Yb, Zb = proj_bounds(n, sqrt(B2), lam, nr); p *= ((2 * floor(Zb) + 1) / (2 * floor(Yb) + 1))**nr
    return round(1 / p, 1), nr * (r['n_r'] + r['digits'] + r['bind_rows'] + 12)

def p_guess(N):
    f = (N - 1) // 3; T = N - f
    return max((comb(T - 1 - f, k - f) / comb(N, k), k) for k in range(f, T))

def flipcp(n, lq, lam, cf=0):
    """Sizes of the square test on a block of n values: rows m, columns L, points kappa. lq is a lower bound on log2 Q,
    and cf is log2 of the sets of f + 1 checkers that the union runs over."""
    L = ceil(sqrt(n + 4)); m = ceil((n + 4) / L); kap = 1
    while kap * (lq - log2(2 * (L + kap))) < lam + 20 + cf: kap += 1
    return dict(L=L, m=m, kappa=kap, opened=m * kap + kap + 1, shares=m * kap + 2 * (L + kap) - 1 + 4)

def folds(lq, lam, cf): return ceil((lam + 20 + cf) / lq)

def traffic(N, lam, r):
    """MB received by one party at key generation: payloads, with the dealing by the cited sharing or by the session on the log
    (calm, and for a party that is late). The cited sharing's coding multiplies its dealing by (2N - 1)/(f + 1), about 6:
    by its Figure 10 a party receives N fragments from the dealer and N - 1 in echoes, each 1/(f + 1) of its message.
    The coded rows count that; its roots and Merkle paths are counted apart (step1_paths). The head carries one fold over the three blocks.
    The session's checks take s sums and the cited sharing R blinding polynomials, each by the rule lam + 20 over the
    union that its test needs: A' sets of f + 2 honest holders for the sums (at most f corrupt parties), 2^N for the blinding (its Theorem 7.1)."""
    f = (N - 1) // 3; T = N - f; lq = r['logQ'] - 0.05; B = ceil(r['logQ']) / 8 / 1e6
    npf, nh, ne, kp = r['n_prf'], r['n_r'], r['digits'], r['bind_rows']; nr = n_proj(lam, N)
    cf = log2(comb(2 * f + 1, f + 1)); blocks = [flipcp(x, lq, lam, cf) for x in (nh, ne, kp)]; kf = folds(lq, lam, cf)
    Ap = comb(2 * f + 1, f + 2) + (N - 2 * f - 2) * comb(2 * f + 1, f + 1)
    s = ceil((lam + 20 + log2(Ap)) / r['exact'][1]); R = ceil((lam + 20 + N) / r['exact'][1])
    deal = N * T * npf / (f + 1) * B + N * R * (f + 2) * B; lines = N * npf * B
    DIG = 64; dep = ceil(log2(N))              # hash outputs of 64 bytes, in the dealing and in the check, so that collisions stay at Q_h^2 2^-505
    sess_calm = (N - 1 - f) * (npf + s) * B + (2 * f + 1) * npf * B + N * (DIG * N + s * (f + 1) * ceil(r['logQ']) / 8) / 1e6
    sess_late = T * (npf + s) * B + (2 * f + 1) * npf * B + N * (DIG * N + s * (f + 1) * ceil(r['logQ']) / 8) / 1e6
    step1_paths = N * (N * ((1 + dep) * DIG + 32) + (3 + dep) * DIG + (N - 1) * ((4 + 3 * dep) * DIG + 32) + N * DIG) / 1e6   # its Figures 10 and 14: send, echoes, votes
    uleaf = N * nh * B; other = N * sum(nr + b['shares'] for b in blocks) * B
    heads = N * (sum(nr + b['opened'] for b in blocks) + kf * f) * B
    paths = N * dep * DIG / 1e6                 # a Merkle path with each leaf
    keys = N * r['vk_B'] / 1e6; echo = 2 * N * N * (DIG + 16) / 1e6; check = uleaf + other + paths + heads + keys + echo
    coding = (2 * N - 1) / (f + 1)
    return dict(sums=s, blinding_R=R, sums_log2_error=ceil(10 * (log2(Ap) - s * r['exact'][1])) / 10, R_log2_error=ceil(10 * (N - R * r['exact'][1])) / 10,
                step1_cited=round(deal + lines, 2), coding=round(coding, 2), step1_cited_coded=round(deal * coding + lines, 2),
                step1_session=round(sess_calm, 2), step1_session_late=round(sess_late, 2), step1_paths=round(step1_paths, 1),
                leaf_kB=round((uleaf + other) / N * 1e3), leaves_hashed_per_attempt=round(uleaf + other, 1), projection_bits_per_attempt=round(nr * (nh + ne + kp + 12) / 8e6, 1),
                u_shares=round(uleaf, 2), other_leaves=round(other, 2), heads=round(heads, 2), keys=round(keys, 1), echo=round(echo, 2),
                total_cited=round(deal + lines + check, 1), total_cited_coded=round(deal * coding + lines + check, 1), total_session=round(sess_calm + check, 1), n_r=nr,
                square_test=[(b['L'], b['m'], b['kappa']) for b in blocks], folds=kf, head_kB=round((sum(nr + b['opened'] for b in blocks) + kf * f) * B * 1e3, 1))

def proof_A(r, lam):
    """Rough size in bytes of one proof per key: responses for u (as the vote's) and for e^(0), a commitment as the
    vote's t_A, a projection of all errors, garbage terms and the challenge [estimated]."""
    a, npf = r['exact'][0], r['n_prf']; tau, l1, op = vc.CH[(64, lam)]
    s_e0 = 5.4 * op * 2**a * sqrt(npf)
    return round(r['parts']['z_r'] + npf * vc.gauss_bits(s_e0) / 8 + r['parts']['t_A'] + 256 * 24 / 8 + 1000 + 2 * lam / 8)

def bind_log2(r, lam):
    """log2 of the chance, over B, that some V has two openings with |u|_2 <= B_u and |e|_2 <= B_e (counting)."""
    nh, ne, npf, lq = r['n_r'], r['digits'], r['n_prf'], r['exact'][1]; rows = (ne // npf - 1) * npf
    Bu2, Be2, _, _ = bounds(r, lam); Bu, Be = sqrt(Bu2), sqrt(Be2)
    ball = lambda n, rad: n / 2 * log2(pi) - lgamma(n / 2 + 1) / log(2) + n * log2(rad)
    count_u = ball(nh, 2 * Bu + sqrt(nh) / 2)
    count_s = ball(rows, 257 * 2 * Be + sqrt(rows) / 2)
    per = count_s + rows * (log2(32 * 2 * Bu) - lq)     # divisors of a short entry have norm at most (32 |du|)^256 per ring element
    return round(count_u + per)

if __name__ == "__main__":
    assert vc.design(25, 128, 430, 40, 8, sl=(1, 1, 1, 1))['vote'] == vc.design(25, 128, 430, 40, 8)['vote']      # control: unit slacks give the base vote
    assert vc.design(25, 128, 430, 40, 8, slack=2**6)['vote'] > vc.design(25, 128, 430, 40, 8)['vote']           # control: a slack costs bytes
    assert flipcp(4096, 88.05, 128, log2(comb(17, 9)))['kappa'] == 3 and flipcp(4096, 89, 128, log2(comb(17, 9)))['kappa'] == 2   # control: rounding log2 Q up drops a point at 25 parties
    al = aligned_error(); assert al[0] <= 1 and al[1] > 2                                                          # control: an aligned error passes the tail and stays under the worst-digit bound
    print("an error aligned with a label's digits, 4,096 coefficients: %.2f of the worst-digit bound, %.1f times the tail" % al)
    for name, lam, target in CATS:
        print("==", name)
        for N in CELLS:
            r0 = vc.design(N, lam, target, 40, 8); om = omega_B(r0['bind_rows'] // 256, r0['n_r'] // 256); sl = slacks_exact(r0, lam, om); wd = worst_digits(r0)
            rB = vc.design(N, lam, target, 40, 8, sl=(1, sl[1], 1, sl[3]))                   # the vote's own sizes, with the binding of W priced for a corrupt key
            (x0, E0), (x1, E1) = radius(rB, lam, N, (1, 1, 1, 1)), radius(rB, lam, N, (sl[0], sl[1], sl[2] * wd, sl[3]))
            rX = priced(N, lam, target, lambda r: slacks_exact(r, lam, om))
            rA6 = priced(N, lam, target, lambda r: (96, 64, 64, 64)); rI = priced(N, lam, target, lambda r: slacks_inf(r, lam, N, om)); si = slacks_inf(r0, lam, N, om)
            p, kD = p_guess(N); L = log2(1 / p); f = (N - 1) // 3; T = N - f
            rAd = priced(N, lam, target + ceil(L / 0.292), lambda r: slacks_exact(r, lam, om), radius="all")
            rAd2 = priced(N, lam, target + ceil((L + 12) / 0.292), lambda r: slacks_exact(r, lam, om), radius="all", extra=223)
            assert 6 + log2(N - kD) <= 12 and 6 + 65 + log2(N - kD) <= 12 + 223 * 0.292      # 2^5 (1 + Q_h rho) times the hybrids, and times the commitments outside D
            t = traffic(N, lam, rB); pa = proof_A(rB, lam); att, adds = attempts(rB, lam, N)
            tA = round(N * rB['n_prf'] * ceil(rB['logQ']) / 8e6 + N * rB['vk_B'] / 1e6 + N * pa / 1e6 + 2 * N * N * 48 / 1e6, 1)
            Bu2, Be2, Bw2, var_e = bounds(rB, lam); m, lf, lT, G, L0 = vc.NORMS[N]
            print(N, dict(base=r0['vote'], slacks_exact=sl, omega_B=round(om, 1), with_this_keygen=rB['vote'], worst_digits_over_model=round(wd * sl[2], 1),
                          E_grows=round(E1 / E0, 3), log2_two_values=round(-40 + x1 - x0, 2), log2_two_values_exposed=round(-40 + log2(2**vc.NORMS[N][2] * (E1 + 30)) - x0, 2), at_exactly_2to40=rX['vote'], slack_2to6=rA6['vote'],
                          inf_only_slacks=tuple(round(log2(x), 1) for x in si), inf_only=rI['vote'], logQ=(r0['logQ'], rB['logQ'], rI['logQ']),
                          B2_integers=(Bu2, Be2, Bw2), e_dropped_bits_variance=round(var_e / 4**rB['exact'][0], 4), N_eps_zk_log2=zk_log2(rB, lam, N),
                          adaptive_guess_bits=round(L, 1), kD=kD, adaptive_extra_projections=round(log2(comb(N, f + 1)) - log2(comb(2 * f + 1, f + 1)), 1),
                          adaptive=rAd['vote'], adaptive_all_losses=rAd2['vote'], adaptive_rank=(rAd['n_r'], rAd2['n_r']), guess_of_exposed_set_bits=round(log2(comb(2 * f + 1, f)), 1),
                          L0_L1=(L0, round(G + log2(sqrt(m / pi)), 2)), vk_kB=(r0['vk_kB'], rB['vk_kB'], rAd['vk_kB']), share_kB=(r0['share_kB'], rAd['share_kB']),
                          bind_log2=bind_log2(rB, lam), nowrap_bits=nowrap(rB, lam, N), attempts=att, additions_per_attempt=adds,
                          proof_A_B=pa, traffic=t, one_proof_per_key_MB=tA), flush=True)
