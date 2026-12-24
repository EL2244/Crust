#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Live/{LiftSuites,TagRates}.lean from params/suites.json."""
import math, sys
from put import ROOT as root, J, put
sys.path.insert(0, str(root / "params"))
from live_lift import group2, tag
a = t = ""
for s in J["suites"]:
    n, tau, F, Fh = s["name"], s["tau"], s["pk"]["groups"][2]["f2"], s["fh_sq"]
    f, b = group2(J, s); f6 = math.ceil(f * 10**6)
    head = f"""theorem {n}_group2 : Pr (piPMF fun _ : {n}.Blk => suite_{n}.Dk)
    (fun k => ({F} : ℤ) < Neg.nsqV fun b => {n}.short (k b)) ≤ ENNReal.ofReal ({f6} / 10 ^ 6) :="""
    if f >= 1:
        a += f"\n{head}\n  (Pr_le_one _ _).trans (by norm_num)\n"
    elif b is None:
        a += f"""
theorem {n}_short (μ) : Neg.nsq ({n}.short μ) ≤ ({F // tau} : ℕ) :=
  nsq_short_le_nat {n} (τn := {s['t_s1sq'][0]}) (fun ω hω => (fits_{n}.τ ω hω).trans_eq (by norm_num [c{n}]))
    (by decide +kernel) μ

{head}
  (never_long {n}_short (by decide +kernel) _).trans_le zero_le
"""
    else:
        a += f"""
theorem {n}_moments : LiftMoments {n} :=
  liftMoments rfl rfl (fun i => congrFun (Neg.coeff_ofCoeff _) i) fun i => congrFun (Neg.coeff_ofCoeff _) i

{head}
  (Pr_lifts_long {n}_moments (by decide +kernel) (F := {F}) {b} (by decide +kernel)).trans
    (ofReal_rat_le (r := {f6} / 10 ^ 6) (by decide +kernel) (by norm_num))
"""
    e, b = tag(J, s); head = f"theorem {n}_tagFails : suite_{n}.TagFails (2 ^ {e})⁻¹ :="
    if e == 0:
        t += f"\n{head}\n  (Pr_le_one _ _).trans (by simp)\n"
    elif tau == 1:
        t += f"\n{head}\n  (Pr_toH_none {n} (Pr_le_one _ _)).trans (by simp [show {n}.e = 0 from rfl])\n"
    elif b is None:
        t += f"""
theorem {n}_tagNever : suite_{n}.TagFails 0 :=
  (Nizk.Pr_eq_zero _ (toH_ne_none {n} fun μ =>
    ({n}_short μ).trans (Int.ofNat_le.2 (by decide +kernel)))).le

{head} {n}_tagNever.trans zero_le
"""
    else:
        t += f"""
{head}
  (Pr_toH_none {n} (Pr_lift_long {n}_moments (by decide +kernel) {b} (by decide +kernel))).trans
    (tries_le (by decide +kernel) (by decide +kernel) rfl)
"""
put(a, "Proof/Math/Live/LiftSuites")
put(t, "Proof/Math/Live/TagRates")
