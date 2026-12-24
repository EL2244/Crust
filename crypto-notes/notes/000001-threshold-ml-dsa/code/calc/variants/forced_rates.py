"""Honest attempts of proofs/rime-forced.md at true sizes: forced nonces, cells under shifts, a real file and a dealt key on groups, for the stock ML-DSA-87 verifier.

Run: python3 forced_rates.py [attempts on row A]   (about a quarter of an hour on two cores)
Each live attempt runs to Combine, whatever its flags are, and counts with the weight of the chance that all accept. So each attempt is a sample of a release.
Nonces are unit vectors under Haar rotations of the session, with radii from 32 forced bits, in double precision. Pads, pledges, proofs and signatures do not run.
A play gives f members another rest, along t_0 at the length nu_1, which changes the weights alone.
"""
import hashlib
import json
import sys
from math import exp, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import chi

import _forced_rime as FR
import _rime_earned as RE
from _rime_capped_parts import CELL, ML, Q, mat_vec, times, turn
from _rime_earned_dealt import P1, deal, lagrange
from _rime_earned_public import ONE, TWIST, basis, centre
from _rime_levers_basis import along, level, mix, nearest
from rime_earned_rates import scores
from rime_levers_centred_toy import sums

S = json.loads((Path(__file__).resolve().parent/"_forced_rows.json").read_text())
DEAL = {(17, 25): 10, (13, 19): 9, (7, 10): 8}
def ring(c, x):
    """The product of c with each polynomial of a real vector."""
    return (np.fft.ifft(np.fft.fft(c*TWIST)*np.fft.fft(x.reshape(-1, 256)*TWIST))/TWIST).real.ravel()
def haar(rng): a, b = np.linalg.qr(rng.normal(size=(256, 256))); return a*np.sign(np.diag(b))
def run(job):
    name, count, seed, how = job; r = S[name]; T, N, m, (L, L1, L2, L0) = r["T"], r["N"], r["m"], r["grid"]; k = deal(DEAL[T, N]); rng = np.random.default_rng(seed); ps = ML.SETS[87]
    members = tuple(sorted(rng.choice(N, T, replace=False).tolist())); x = [k.truth(i, members) for i in members]; share = [lagrange([l + 1 for l in members], i + 1, 0)*k.store[i]["share"] % P1 for i in members]
    ns = np.repeat([L0, L], [256, 1792]); d, db, M = CELL//ns, CELL//(L*L1), exp(r["lm"]); v1, vw, va, vb = (r[y]**2/T for y in ("s1", "sr", "sa", "sb")); dev = np.sqrt([v1]*7 + [vw] + [vb]*7 + [va - vb]*7)
    score, far = scores(sqrt(60*2**26/12), r["ha"], r["hb"], m/256, L); wide = np.tile(score, 20).astype(np.int32); centres = 128; s0 = level(score, 4/(512*centres), 1792)
    B, to, X, short = basis(); v = np.zeros(1792, np.int64); v[:256] = short; turns = np.stack([turn(k.image(v), a) for a in range(512)]) % Q; tail = np.ascontiguousarray(turns[:, 256:]).astype(np.int32)
    rb, rw, w1 = va/vb, va/vw, r["w1"]; wa = (1 - w1)/(59*(7*(256 - m + m*rb) + 256*rw)); nu1 = FR.nu_one(r); out, live, wraps, signed = [], 0, 0, [0, 0]
    for j in range(count):
        if j % 40 == 0: rot = [[haar(rng) for _ in range(22)] for _ in members]
        fine, y, n, e, W = [], [], [], [], []
        for l in range(T):
            a = rng.normal(size=(22, 256)) if how != "aligned" or l == 0 or l > 8 else a; u = (rng.integers(0, 2**32, 22) + rng.random(22))/2**32      # aligned: members 0 to 8 commit the same directions, and all members take the rotations of member 0
            g = np.stack([(a[b]/np.linalg.norm(a[b])) @ (rot[l][b] if how != "aligned" else rot[0][b]) for b in range(22)])*(chi.ppf(u, 256)*np.sqrt(dev**2 - 1/256))[:, None] + rng.normal(size=(22, 256))/16
            t = np.rint(256*g)/256; z = np.floor(t + .5).astype(np.int64); fine.append(t); y.append(z[:7].ravel()); n.append(z[7:15].ravel()); e.append(np.concatenate([np.zeros(256, np.int64), z[15:].ravel()])); W.append((k.image(y[-1]) + n[-1] + e[-1]) % Q)
        R, Tt = rng.integers(0, Q, (T, 2048)), rng.integers(0, db, (T, 2048)); V = (np.array(W) + R) % Q; cells = np.minimum(V//d, 16*ns - 1); total = cells.sum(0) % (16*ns); gone = -R.sum(0) % Q
        beta = (total[:256] + (gone[:256] + T*(d[0]//2) + d[0]//2)//d[0]) % L0; best = (1 << 60,)
        for i in range(centres):
            u = np.zeros(1792, np.int64); u[:256] = mix(nearest(B, along(ML.centred(16*(beta*d[0] + turn(k.a1[:256], i) + k.base[:256]) % Q).astype(float), to), 512), X); u[256 + i] = 1
            o = (k.image(u) + k.base + gone) % Q; s = sums(((total[256:] + T//2) % L).astype(np.uint8), (o[256:] + T % 2*(d[-1]//2)) % Q, tail, d[-1], wide); a = int(s.argmin()); best = min(best, (int(s[a]), i, a, u, o), key=lambda z: z[0])
        _, i, a, u, o = best; u, o = u + turn(v, a), (o + turns[a]) % Q + T*(d//2); b = (total[256:] + (o[256:] + d[-1]//2)//d[-1]) % L
        if score[b].sum() > s0: continue
        live += 1; I = np.sort(np.argsort((far[b]*2**32 + rng.integers(0, 2**32, 1792)).reshape(-1, 256), axis=1)[:, :m] + 256*np.arange(1, 8)[:, None], axis=None)
        digit = ((V - np.array(e) + Tt)//db - L1*cells - L1//2)[:, I].sum(0); wraps += bool((centre(digit % L2, L2) != digit).any())
        p = d*total + o; p[I] += db*centre(digit % L2, L2) + T*(db//2) - Tt[:, I].sum(0); p %= Q - 1; w0, pos = (p + CELL//2 - 1)//CELL % 16, centre(p, CELL); near = I[np.argsort(-abs(pos[I]), kind="stable")[:16]]; mu = k.mu(b"", b"m%d" % j)
        for ranks in RE.SUBSETS[:r["G"]]:
            w = w0.copy(); w[near[ranks]] = (w[near[ranks]] + np.where(pos[near[ranks]] >= 0, 1, -1)) % 16; ct = hashlib.shake_256(mu + ML.w1_encode(ps, w)).digest(64); c = ML.sample_in_ball(ps, ct)
            if c[0] == 1:
                f = abs(np.fft.ifft((c - ONE)*TWIST)[:128]*256)**2
                if f.max() <= r["filt"][1]*59 and ((f - 59)**2).mean() <= (r["filt"][2]*59)**2: break
        else: out.append((0, 0, 0, 0, 0, 0, 0, 0)); continue
        c1 = c - ONE; om = RE.one_omega((c1 @ RE.RC.COS.T)**2 + (c1 @ RE.RC.SIN.T)**2, np.ascontiguousarray((I % 256).reshape(7, m)), wa*(rb - 1), m, 8, 7, 59, w1/(59*1792), wa, wa*rw, (1 - w1)/2048, r["chi"], 0., RE.RC.COS)
        var = np.concatenate([np.full(1792, v1), np.full(256, vw), np.full(1792, va)]); var[1792 + I] = vb; on = np.zeros(2048); on[I] = 1
        bar = [np.concatenate([t[:7].ravel(), t[7:15].ravel() + np.concatenate([np.zeros(256), t[15:].ravel()])*(1 - on)]) for t in fine]
        take = lambda l, rest: (lambda s: min(1, exp(-(bar[l]*s/var).sum() - (s*s/var).sum()/2)/M))(ring(c1, rest))
        acc = [take(l, x[l]) for l in range(T)]; bad = np.concatenate([np.zeros(1792), k.t0.astype(float)]); bad *= nu1/sqrt((ring(c1, bad)**2/var).sum())
        z = u + centre(sum((y[l] + times(c1, share[l])) % P1 for l in range(T)) % P1, P1); sig = k.combine(w, ct, c, z)
        if sig is not None: signed[0] += 1; signed[1] += bool(ML.stock_verify(ps, k.pk, b"", b"m%d" % j, sig)) and not ML.stock_verify(ps, k.pk, b"", b"another", sig)
        play = lambda f, sign: np.prod([take(l, sign*bad) for l in range(f)])*np.prod(acc[f:])
        out.append((1, om <= r["om"], sig is None, np.prod(acc), np.mean(acc)*M, np.mean([(ring(c1, x[l])**2/var).sum() for l in range(T)]), play(min(8, T - 1), 1), play(min(8, T - 1), -1)))
    return np.array(out, float), live, wraps, signed, count
if __name__ == "__main__":
    n, ok = int(sys.argv[1]) if len(sys.argv) > 1 else 800, []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    jobs = [("A", n//4, i, "") for i in range(4)] + [("C", n//4, 4, ""), ("D", n//4, 5, ""), ("A", n//40, 6, "aligned")]      # each job has a signer set of its own; row B has the shape of row A
    with Pool(2) as p: got = p.map(run, jobs, 1)
    print("row | attempts; live; fit; admitted (aim) | wraps | misses x, error (model) | mean of M times the chance to accept | root mean square of nu (model) | signatures, accepted by the stock verifier | rise in x under another rest, either sign")
    rows = {}
    for (name, _, _, how), g in zip(jobs, got): rows.setdefault(name + how, []).append(g)
    for name, gs in rows.items():
        a, live, wraps, count = np.concatenate([g[0] for g in gs]), *[sum(g[i] for g in gs) for i in (1, 2, 4)]; s = np.sum([g[3] for g in gs], 0); r = S[name[0]]; b = a[a[:, 1] > 0]; x = lambda w: (b[:, w]*b[:, 2]).sum()/b[:, w].sum(); err = sqrt(x(3)*(1 - x(3))/len(b))
        print("  %s | %d; %.3f; %.3f; %.3f (%.2f) | %d | %.3f, %.3f (%.3f) | %.4f | %.4f (%.4f) | %d, %d | %+.3f, %+.3f" % (name, count, live/count, a[:, 0].mean(), len(b)/len(a), r["admit"], wraps, x(3), err, 1 - r["c"], b[:, 4].mean(), sqrt(b[:, 5].mean()), r["nu"], *s, x(6) - x(3), x(7) - x(3)))
        if name[1:]: check("control seen to fail: if nine members share directions and rotations, %.2f of the releases miss" % x(3), x(3) > .9); continue
        check("row %s: misses lie under the model plus two errors and within 0.09 of it; the verifier takes all; live, admitted and accept rates meet the row" % name,
              1 - r["c"] - .09 < x(3) < 1 - r["c"] + 2*err and s[0] == s[1] > 0 and live/count > .95 and abs(len(b)/len(a) - r["admit"]) < .04 and abs(b[:, 4].mean() - 1) < .003 and abs(sqrt(b[:, 5].mean())/r["nu"] - 1) < .04)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
