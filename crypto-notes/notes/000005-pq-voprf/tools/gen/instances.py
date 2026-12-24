#!/usr/bin/env python3
"""Writes, under lean/Sylvanite, {Spec,Spec/Lemmas,Proof}/Math/Protocol/Instances.lean and Spec/Lemmas/Math/Protocol/InstancesMore.lean from params/suites.json."""
from put import J, put
lad = lambda l: '[' + ', '.join(f'({a}, {b})' for a, b in l['steps']) + ']'
o = []
K = 'by decide +kernel'
for s in J['suites']:
    n, N, d = s['name'], s['deg'], s['d']
    pd = bytes.fromhex(s['pd'])
    words = ', '.join(f"{int.from_bytes(pd[8*i:8*i+8], 'little')}#64" for i in range(len(pd) // 8))
    t1 = sum(abs(int(x)) for x in J['field']['rings'][str(d)]['t'])
    bmax = t1 * (int(s['lad_beta']['max_abs']) // 2 ** s['kappa_beta'] + 3)
    o.append(f'''noncomputable def consts_{n} : Consts {n} where
  id := {s['id']}
  B := 2 ^ 20
  qb := {s['qb']}
  logN := {N.bit_length() - 1}
  ψ := ({s['psi'][str(N)]} : ℕ)
  ladR := {lad(s['lad_r'])}
  ladW := {lad(s['lad_w'])}
  ladβ := {lad(s['lad_beta'])}
  ladY0 := {lad(s['lad_y1'])}
  ladY1 := {lad(s['lad_y2'])}
  ladG := {lad(s['pk']['lad_g'])}
  κβ := {s['kappa_beta']}
  J0 := {s['j1']}
  J1 := {s['j2']}
  Jg := {s['pk']['jg']}
  reps := {s['reps']}
  pd := ![{words}]
  hN := rfl
  hψ := zmod_root ({K})
  h2 := neg_one_ne_one ({K})
  hmain := by decide

noncomputable abbrev suite_{n} : Suite := consts_{n}.full cl_{n} keyCfg_{n}
noncomputable abbrev seeded_{n} : Seeding suite_{n} := consts_{n}.seeded cl_{n} keyCfg_{n}

theorem {n}_blindFits : consts_{n}.BlindFits :=
  ⟨⟨{K}, {K}⟩, ⟨{K}, {K}⟩, {K}, {K}⟩

theorem {n}_maskFits : consts_{n}.GaussFits consts_{n}.ladY0 consts_{n}.J0 ∧
    consts_{n}.GaussFits consts_{n}.ladY1 consts_{n}.J1 ∧
    consts_{n}.GaussFits consts_{n}.ladG consts_{n}.Jg :=
  ⟨⟨{K}, {K}⟩, ⟨{K}, {K}⟩, ⟨{K}, {K}⟩⟩

set_option maxRecDepth 4000 in
theorem {n}_t_l1 : ∑ i, |Neg.coeff {n}.t i| = {t1} :=
  (Finset.sum_congr rfl fun i _ => congrArg abs (coeff_ofList (d := {d}) _ i)).trans ({K})

theorem {n}_bounded : suite_{n}.Bounded consts_{n}.ladW.bound.toNat {bmax} :=
  Consts.bounded _ {n}_blindFits (by rw [{n}_t_l1]; decide +kernel)
    (by rw [{n}_t_l1]; decide +kernel) ({K})

set_option maxRecDepth 4000 in
theorem {n}_faithful : seeded_{n}.Faithful (consts_{n}.coinsCl cl_{n} keyCfg_{n})
    (consts_{n}.coinsPk cl_{n} keyCfg_{n}) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :=
  Consts.full_faithful cl_{n}_ok keyCfg_{n}_ok
    ⟨{K}, {K}, {K}, {K}, {K}⟩
    ({K}) ({K})

set_option maxRecDepth 4000 in
theorem {n}_expands : suite_{n}.ExpandsUniformly (consts_{n}.fullResample cl_{n} keyCfg_{n}) :=
  Consts.full_expands ({K}) ({K})
    (show {N} * 256 ≤ 17 * 2 ^ 20 by norm_num)

theorem {n}_fits : consts_{n}.Fits := by constructor <;> decide +kernel

theorem {n}_proofFits : Consts.ProofFits cl_{n} keyCfg_{n} := by constructor <;> decide +kernel

/-- All hash queries of the suite as strings. -/
noncomputable def bridge_{n} : Bridge (List Byte) Block seeded_{n}.Q seeded_{n}.R :=
  Consts.bridge {n}_fits (Consts.proofBytes {n}_fits {n}_proofFits)
''')
put('\n'.join(o), ("Spec/Lemmas/Math/Protocol/Instances", r"\w+_(t_l1|proofFits)"), ("Spec/Lemmas/Math/Protocol/InstancesMore", r"\w+_(blindFits|bounded|faithful)"), ("Proof/Math/Protocol/Instances", r"\w+_(maskFits|expands)"), 
    "Spec/Math/Protocol/Instances")
