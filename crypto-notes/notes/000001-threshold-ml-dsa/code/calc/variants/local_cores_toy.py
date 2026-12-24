"""A model of local tests on cores (proofs/local-cores.md) at full size, with 25 makers, under a stock verifier.

Run:  python3 local_cores_toy.py

The adder runs in the clear on real indices: 13 summands on 18 places, of which a core keeps nine with the top, and dithers. Pads are uniform terms with
the true sum. The first run signs, and compares the simulator's pair (w1, psi') with the real one at each release. Four controls
leak: a kept dither, a summand whose bits name another residue, a cell number off the grid and a block that opens twice.
"""
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np

from _local_tables import TABLES

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
globals().update({k: v for k, v in vars(importlib.import_module("_mldsa")).items() if not k.startswith("_")})      # FIPS 204 on vectors
ps, q, G1, G2 = SETS[65], Q, 2**19, 261888; G = 2*G2
T, h, f, SIG, B, GMAX, r, b, ST = 25, 13, 12, 124000, 0.011, 1700, 11, 18, 3
V1, V2 = SIG**2/T, 1183**2/h; gamma = 1 - 64*1183**2/(h*V1)
W = np.array(TABLES['cores, 25 sign']['table'], float)/2.0**63
TW = np.exp(1j*np.pi*np.arange(256)/256)
auto = lambda x: (np.fft.ifft((np.abs(np.fft.fft(x.reshape(-1, 256)*TW))**2).sum(0))*np.conj(TW)).real
def run(NS, seed, ctl):
    rng = np.random.default_rng(seed)
    def piece():
        while True:
            x = (rng.integers(0, 128, 1280) < 90)*(1 - 2*rng.integers(0, 2, 1280)); a = auto(x)
            if 49*a[0] + 2*np.sqrt(GMAX*(a[1:128]**2).sum()) <= gamma*B*B*V1: return x
    rho = rng.bytes(32); A = expand_a(ps, rho); mv = lambda x: mat_vec(A, x % q, ZETAS)
    s1 = np.array([piece() for _ in range(T)]); s2 = rng.integers(-4, 4, 1536); odd = 2*s2 + 1; one = np.ones(1536, np.int64)
    t = (mv(s1.sum(0)) + s2) % q; t1, t0 = power2round(t); pk = pk_encode(rho, t1)
    kap = 2**(23 - b); Lo, Up, M2 = (f + 1)*kap - (q >> b), f + 1 + 16, 8*49*7          # the cut lies in [-Up, Lo); margin on 8c(2 s2 + 1)
    cen = (Lo - Up)//2//16                                                               # centres the window
    inv16 = pow(16, -1, q); gam = lambda F: F - (F >> 10)
    def core(n):            # f + 1 summands: residues, 23 bits and four bits each; the wires keep the top nine places of the sum of indices
        xi = rng.integers(0, q, (f + 1, n)); F = np.minimum(xi + xi//1023, 2**23 - 1); assert (gam(F) == xi).all()
        Fb = F.copy()
        if ctl == 'tie': x = (xi[1] - 16*400) % q; Fb[1] = np.minimum(x + x//1023, 2**23 - 1)
        I = ((((-xi) % 16) << b) + (Fb >> (23 - b))).sum(0) % 2**(b + 4)
        return xi.sum(0) % q, I >> (b - 5)
    om = (q - 1) >> r; start = lambda J: J*om
    crt = lambda xq, x16: xq + q*((x16 - xq) % 16)                                       # q = 1 mod 16
    gauss = lambda v, s: np.rint(rng.normal(0, v**.5, s)).astype(np.int64)
    xi, top = core(1536); n = 1536//ST; U_old = None; hist = []
    st = dict(att=0, void=0, filt=0, bits=0, blocks=0, low=0, short=0, ok=0, bad=0, wrong=0, hints=0, cutmin=10**9, cutmax=-10**9); leak = []; found = []
    for i in range(NS):
        msg = b'm%d' % i; mu = message_hash(pk, b'', msg)
        while True:
            st['att'] += 1
            y, yp, u = gauss(V1, (T, 1280)), gauss(V2, (T, 1536)).sum(0), rng.integers(0, 16, (f + 1, 1536)).sum(0)
            if ctl == 'stale':
                if U_old is None: U_old = u.copy()
                u = U_old.copy()
            w = (mv(y.sum(0)) + yp) % q
            d = rng.integers(0, q, (T, 1536)); d[-1] = (w + (u - xi)*inv16 + G2 + cen - d[:-1].sum(0)) % q
            if (d == q - 1).any(): st['void'] += 1; st['blocks'] += ST; xi, top = core(1536); hist = []; U_old = None; continue      # a void attempt drops its blocks
            J = (((d//om).sum(0) + T//2 + 2 >> 2 << 2) + (ctl == 'grid')) % 2**r; e = centred(d.sum(0) - start(J)); x = (xi + 16*start(J)) % q
            w1 = (((top + (J >> 2)) >> 5) + u) % 16
            X = crt(x, u % 16); N = (X - q*w1) % (16*q); N = np.where(N > 8*q, N - 16*q, N)
            if ctl not in ('tie', 'grid'): assert N.min() >= -Up and N.max() < q + Lo
            st['cutmin'], st['cutmax'] = min(st['cutmin'], int(N.min())), max(st['cutmax'], int(N.max() - q))
            ct = hashlib.shake_256(mu + w1_encode(ps, w1)).digest(48); c = sample_in_ball(ps, ct)
            if (auto(c)[1:128]**2).sum() > GMAX + .5: hist.append((J, w1)); continue
            st['filt'] += 1
            v = times(c, s1.ravel()).reshape(T, 1280); b2 = (v*v).sum(1)/V1; assert (b2 <= gamma*B*B).all()
            th = ((y*v).sum(1)/V1 + np.sqrt(B*B - b2)*rng.normal(size=T))/B
            if not (rng.random(T) < W[np.clip(np.floor((th + 10)*10).astype(int) + 1, 0, 201)]).all(): hist.append((J, w1)); continue
            st['bits'] += 1
            psi = (x - 8*times(c, odd)) % q; good, k = True, 0
            while good and k < ST:
                p = psi[k*n:(k + 1)*n]; good = p.min() >= Lo + M2 and p.max() < q - Up - M2; k += 1
            st['blocks'] += k; sl = slice(0, k*n)
            for J0, w0 in hist:     # an earlier attempt on these blocks: on which side of its cut did the value lie?
                P = (q*(w1[sl] - w0[sl]) + psi[sl] + 16*(start(J0[sl]) - start(J[sl])) + q//2) % (16*q) - q//2
                inner = (psi[sl] >= Lo + M2) & (psi[sl] < q - Up - M2); near = np.flatnonzero((np.abs((P - 200 + q//2) % q - q//2) < 600) & inner)
                if len(near): co = times(c, odd); leak += [(1 - 2*int((P[j] + q//2)//q % 2), int(co[j])) for j in near]
            if ctl == 'reopen':
                found.append((c.copy(), (psi[:256] - 16*start(J[:256])) % q))
                if len(found) == 2:
                    (ca, pa), (cb, pb) = found; num = ntt((pb - pa) % q, ZETAS); den = ntt(8*(ca - cb) % q, ZETAS)
                    got = centred(intt(num*np.array([pow(int(z), -1, q) for z in den]) % q, ZETAS)); print('reopen: coefficients of 2 s2 + 1 read from two openings of one block:', int((got == odd[:256]).sum()), 'of 256'); return (got == odd[:256]).all()
                continue
            nx, nt = core(k*n); xi[sl], top[sl] = nx, nt
            if U_old is not None: U_old[sl] = rng.integers(0, 16, (f + 1, k*n)).sum(0)
            hist = []
            if not good: continue
            st['low'] += 1
            z = y.sum(0) + v.sum(0)
            Xt = crt((16*(mv(z) - times(c, t) + yp - e + G2 + cen) + u - 8*times(c, one)) % q, (u - 8*times(c, one)) % 16)   # the simulator's value reads z, y', e, u, c and t only
            st['wrong'] += int(((Xt//q != w1) | (Xt % q != psi)).sum())
            if ctl == 'grid': st['short'] += 1; break      # the control counts releases
            if abs(z).max() >= G1 - 196: continue
            st['short'] += 1
            rr = (mv(z) - times(c, t1 << 13)) % q; hh = decompose(ps, rr)[0] != w1; st['hints'] += int(hh.sum())
            if hh.sum() > 55: continue
            st['ok' if stock_verify(ps, pk, b'', msg, sig_encode(ps, ct, z, hh)) else 'bad'] += 1
            break
    print('%s: %d of %d verify; attempts %.2f, openings %.2f, cores %.2f, releases %.3f, void %d | filter %.3f, bits %.3f, window %.3f, norm %.3f, hints %.3f (mean %.1f) | false lifts %d in %d releases' % (
        ctl, st['ok'], NS, st['att']/NS, st['bits']/NS, st['blocks']/ST/NS, st['low']/NS, st['void'], st['filt']/st['att'], st['bits']/st['filt'], st['low']/st['bits'], st['short']/st['low'], NS/st['short'], st['hints']/st['short'], st['wrong'], st['low']))
    L = np.array(leak, float); s, vv = L[:, 0] - L[:, 0].mean(), L[:, 1] - L[:, 1].mean(); slope, err = (s @ vv)/(vv @ vv), s.std()/np.sqrt(vv @ vv)
    print('   side of an earlier cut against c(2 s2 + 1): %d cases, slope %.4f +- %.4f' % (len(L), slope, err))
    return dict(none=st['ok'] == NS and st['wrong'] == 0 and abs(slope) < 3*err, stale=slope > 4*err, tie=st['wrong'] > NS, grid=st['wrong'] > NS)[ctl]
results = [run(500, 1, 'none'), run(300, 2, 'stale'), run(200, 3, 'tie'), run(60, 5, 'grid'), run(50, 4, 'reopen')]
print('the first run holds and the four controls leak:', all(results))
sys.exit(0 if all(results) else 1)
