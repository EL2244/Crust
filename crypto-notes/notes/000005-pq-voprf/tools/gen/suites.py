#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Spec/Lemmas,Proof}/Math/Protocol/Suites.lean from params/suites.json."""
from put import LEAN, J, put
F = J['field']
cert = ''.join((LEAN / d / 'Primes/Cat3.lean').read_text() for d in ('Spec/Math', 'Proof/Math'))
# The field constants are taken from the certificate file, so they must be those of suites.json.
for k in 'plg':
    assert f"def {k} : ℕ := {F[k]}\n" in cert, k
for d, R in F['rings'].items():
    assert f"def t{d} : List Int := {[int(x) for x in R['t']]}\n" in cert
    assert f"def tPrime{d} : List Int := {[int(x) for x in R['t_prime']]}\n" in cert
    assert f"ringCheck {d} p {R['y0']} t{d} tPrime{d}" in cert
o = ['''theorem l_factor {r : ℕ} (hr : r.Prime) (h : r ∣ Cat3.l) : 2 ^ 25 < r := by
  rw [← Cat3.l_eq, hr.prime.dvd_prod_iff] at h
  obtain ⟨a, ha, h⟩ := h
  rw [(Nat.prime_dvd_prime_iff_eq hr (Cat3.lFactors_prime a ha).1).1 h]
  exact (by decide +kernel : ∀ a ∈ Cat3.lFactors, 2 ^ 25 < a) a ha
''']
for d, R in F['rings'].items():
    o.append(f"theorem nsq_t{d} : Neg.nsq (Neg.ofList {d} Cat3.t{d}) = {R['l2sq']} := by\n"
             "  rw [Neg.nsq_ofList (by decide +kernel)]; decide +kernel\n")
for q in sorted({int(s['q']) for s in J['suites']}):
    e = ((q - 1) & (1 - q)).bit_length() - 1
    a = next(a for a in range(2, 999) if pow(a, (q - 1) // 2, q) == q - 1)
    o.append(f"theorem prime_{q} : Nat.Prime {q} :=\n  prime_of_check _ [(2, {e}, {a})] 0 "
             "(cons_prime Nat.prime_two nil_prime) (by decide +kernel)\n")
for s in J['suites']:
    n, d, f = s['name'], s['d'], s['fold']
    chk = s['slots'] - s['n_main']
    assert s['t_l2sq'] == int(F['rings'][str(d)]['l2sq'])
    o.append(f'''noncomputable def {n} : Params where
  N := {s['deg']}
  d := {d}
  s := {s['s']}
  n := {s['n']}
  m := {s['m']}
  G := {s['cts']}
  e := {s['tau'] - 1}
  q := {s['q']}
  p := Cat3.p
  l := Cat3.l
  g := Cat3.g
  nMain := {s['n_main']}
  nChk := {chk}
  f := {f}
  nGrp := {-(-chk // f)}
  du := {s['du']}
  dv := {s['dv']}
  L := {s['weight']}
  B := {s['B']}
  W := {s['W']}
  CL := {s['CL']}
  Fh2 := {s['fh_sq']}
  blindTries := 32
  keyTries := 256
  primeq := ⟨prime_{s['q']}⟩
  primep := ⟨Cat3.p_prime⟩
  t := Neg.ofList {d} Cat3.t{d}
  t' := Neg.ofList {d} Cat3.tPrime{d}
  y0 := (({F['rings'][str(d)]['y0']} : ℤ) : ZMod Cat3.p)
  hN := rfl
  hslots := rfl
  hf := by decide
  hgrp := by decide
  hqp := by decide +kernel
  hlg := Cat3.l_mul_g
  hy0 := Neg.cert_root Cat3.ring{d}
  htt := Neg.cert_mul Cat3.ring{d}
  hker := Neg.cert_ker Cat3.ring{d} Cat3.p_prime.ne_zero

theorem {n}_noWrap : {n}.NoWrap where
  scaled := by decide +kernel
  phase := by decide +kernel
  tag := {"fun h => absurd rfl h" if s['tau'] == 1 else f"""fun _ => by
    rw [show Neg.nsq {n}.t = _ from nsq_t{d}]; decide +kernel"""}

theorem {n}_fold {{r : ℕ}} (hr : r.Prime) (h : r ∣ {n}.l) : 2 ^ {n}.f < r :=
  lt_of_le_of_lt (by decide +kernel) (l_factor hr h)
''')
put('\n'.join(o), ("Spec/Lemmas/Math/Protocol/Suites", r"\w+_noWrap"), ("Proof/Math/Protocol/Suites", r"l_factor|\w+_fold"), "Spec/Math/Protocol/Suites")
