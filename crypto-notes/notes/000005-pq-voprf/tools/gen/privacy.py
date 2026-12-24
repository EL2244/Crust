#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Proof}/Math/Privacy/Suites.lean and Proof/Math/Privacy/Final.lean from params/suites.json."""
from fractions import Fraction as Fr
from math import isqrt, log, ceil
from put import J, put

def csqrt(x):
    x = ceil(x); r = isqrt(x); return r if r * r == x else r + 1
def tail(n, F, s, u2):
    """The k that minimises the tail bound, and the largest b with bound <= 2^-b."""
    acc, best = 0.0, (0.0, 0)
    for k in range(1, 6000):
        i = k - 1; acc += log((n + 2 * i) * (F + 2 * i * s) / (2 * (1 + 2 * i) * u2))
        best = min(best, (acc, k))
    k = best[1]; num = den = 1
    for i in range(k): num *= (n + 2 * i) * (F + 2 * i * s); den *= 2 * (1 + 2 * i) * u2
    return k, (den // num).bit_length() - 1

o = []
im = []
s02 = Fr(214308, 100)
assert Fr(*J['s0_sq'][0]) == s02
for s in J['suites']:
    n, N, d, m, G, e, L, Fh = (s[k] for k in ('name', 'deg', 'd', 'm', 'cts', 'tau', 'weight', 'fh_sq'))
    e -= 1; Fh = int(Fh)
    tn, td = (int(x) for x in s['t_s1sq']); assert td == 2 ** 20; t = Fr(tn, td); t2 = int(s['t_l2sq'])
    F0, F1, F2 = (int(g['f2']) for g in s['pk']['groups'])
    a1, sv = int(s['sigma1_sq']), int(s['sigma_v'])
    sk, v, u = csqrt(t * d / 2 * F2), min(sv, csqrt(t * t * F1)), csqrt(m * t * F2)
    P1 = min(a1, ceil(t * F0))
    s2 = ceil(a1 + (1 + L * L) * t + e * (1 + Fr(d, 2) * Fh))
    FM = G * N * (P1 + (e + 1) * m * (1 + L * L) * t2 + e * m * (1 + Fh))
    u1, u2, J1, J2 = int(s['u1']), int(s['u2']), s['j1'], s['j2']
    Wb, Wr, Ww, Wy, Wz = (int(s['lad_' + k]['W']) for k in ('beta', 'r', 'w', 'y1', 'y2'))
    kb = s['kappa_beta']
    k1, b1 = tail(J1, FM, s2, u1 * u1)
    k2, b2 = tail(J2, G * N * (v + u) ** 2, (sv + sk) ** 2, u2 * u2)
    use = (Fr(4 ** kb, Wb) + Fr(a1, Wr) + Fr((sv + sk) ** 2, Ww) + Fr(u1 * u1, Wy) + Fr(u2 * u2, Wz)) / s02
    ke = int(1 / (use * Fr(6931471808, 31415920000)))
    err = 8 * G * (e + 1) * m * N * Fr(1025, 1024) / 2 ** ke + Fr(1, 2 ** b1) + Fr(1, 2 ** b2)
    en = ceil(err * 2 ** 108)
    print(n, 'ke', ke, 'b1', b1, 'b2', b2, 'log2 err', round(log(en, 2) - 108, 2))
    gu = lambda k, c: c * (len(s['lad_' + k]['steps']) + 1) + 1
    att = G * (2 * gu('r', s['n'] * N) + gu('w', m * N) + (e + 1) * (gu('beta', m * N) + 26 * m * N)) + gu('y1', J1) + gu('y2', J2)
    tot = 3 * att + 256 * en + 1; b = (2 ** 116 // tot).bit_length() - 1
    print(n, 'attempt with samplers and norm test: log2', round(log(tot, 2) - 116, 2))
    im.append(f'''theorem matches_{n} : Matches consts_{n} c{n} :=
  ⟨{n}_blindFits, {n}_maskFits.1, {n}_maskFits.2.1, by decide +kernel, rfl, rfl, rfl⟩

theorem privacy_{n} : ∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ {b} ∧
    suite_{n}.ViewHides (cl_{n}_ok.sim (H := consts_{n}.hashes)) c{n}.Good ε₁ ∧
    suite_{n}.ShortWhp ε₂ :=
  ⟨_, _, errors_le (by decide +kernel),
    viewHides_concrete fits_{n} matches_{n} cl_{n}_ok keyCfg_{n} rfl rfl,
    shortWhp_concrete fits_{n} matches_{n} _⟩
''')
    c = dict(t2=t2, τn=tn, τd=td, F0=F0, F1=F1, F2=F2, a1=a1, σv=sv, Wβ=Wb, κ=kb, Wr=Wr, Ww=Ww, Wy=Wy)
    c.update({"Wy'": Wz, 'J': J1, "J'": J2})
    c.update(σk=sk, v=v, u=u, Φ1=P1, s2=s2, FM=FM, u1=u1, u2=u2, k1=k1, k2=k2, kε=ke, b1=b1, b2=b2, err=en)
    up = lambda x: f"{csqrt(x * 10 ** 6)} / 1000"
    hi = Fr(214310, 200)
    c.update(bβ=up(hi * Wb / 4 ** kb), br=up(hi * Wr), bw=up(hi * Ww), τr=up(t))
    o.append(f"def c{n} : Consts where\n" + ''.join(f"  {k} := {x}\n" for k, x in c.items()))
    o.append(f'''theorem fits_{n} : c{n}.Fits Suites.{n} where
  ok := by decide +kernel
  shortOk := by decide +kernel
  t2 := Suites.nsq_t{d}
  τ := (Suites.{n.lower()}_fits Suites.{n} rfl rfl rfl
    fun i => congrFun (Neg.coeff_ofCoeff _) i).norm_tz_le fun k hk => by
      have : (Suites.{n.lower()}.tt k : ℝ) ≤ {tn} := by exact_mod_cast Suites.tt{d}_max k hk
      refine this.trans (le_of_eq ?_); norm_num [c{n}]

/-- The certified key condition is the one that the privacy proof uses. -/
theorem good_{n} {{P : Params}} : Suites.{n.lower()}.Good (P := P) = c{n}.Good := by
  funext w; simp [KeyCert.Good, Consts.Good, Suites.{n.lower()}, c{n}]
''')
put('\n'.join(o), ("Proof/Math/Privacy/Suites", r"fits_"), "Spec/Math/Privacy/Suites")
put('\n'.join(im), "Proof/Math/Privacy/Final")
