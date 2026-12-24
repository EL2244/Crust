import Model.Lighter.TeEnd
/-! All fields of Test. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {T : Cert} {C : Num} {p0 u : Rat}
theorem link_tj (h : R.Ok) {s : Nat → Int} {c : Nat → NP Int × NP Int} (hn : R.Norms (R.nu s c) T.B2 T.Bp2 T.D T.B12 T.c1 T.c2) (hB : T.B2 ≤ 1 / 100)
    {a : Nat} (ha : a < 32) (j : Bool) (x : XI) : Link R (R.tj s c a j x) (R.tht (R.nu s c j) a x) := by
  have b : ofRat T.B2 ≤ 1 / 100 := by have := Real.ofRat_le.2 hB; rwa [Real.ofRat_div] at this
  exact ⟨_, (hn.xi a j ha).1, Std.le_trans (hn.xi a j ha).2 b, Row.tht_eq h s c ha j x⟩
theorem defi_ge (h : R.Ok) (hp : 0 < p0) (he : C.eps ≤ 1) (hK : 0 ≤ T.Kl) (hc : p0 * (1 + 1 / 2 ^ 64) * (1 - C.eps) ≤ T.Kl * eL ((R.wlo : Rat) / R.Lp))
    {s : Nat → Int} {c : Nat → NP Int × NP Int} {a : Nat} {x : XI} (l : ∀ j, Link R (R.tj s c a j x) (R.tht (R.nu s c j) a x)) (v : Nat × Nat) :
    plus (R.pv p0 v.1 * exp (R.tht (R.nu s c false) a x) * (1 - ofRat C.eps) - R.acc' s c a false v x)
      + plus (R.pv p0 v.2 * exp (R.tht (R.nu s c true) a x) * (1 - ofRat C.eps) - R.acc' s c a true v x)
      ≤ R.defi T.Kl (R.tj s c a false x) (R.tj s c a true x) v := by
  have a1 := low_one h hp he hK hc (l false) v.1
  have a2 := low_one h hp he hK hc (l true) v.2
  rw [Row.acc'_eq, Row.acc'_eq]
  unfold Row.defi
  have b1 := plus_mono (show R.pv p0 v.1 * exp (R.tht (R.nu s c false) a x) * (1 - ofRat C.eps) - R.accT (R.tj s c a false x) (R.tj s c a true x) false v
    ≤ ofRat T.Kl * R.pw ((R.tj s c a false x - R.wlo - R.off v.1 : Int) : ℝ) - R.accT (R.tj s c a false x) (R.tj s c a true x) false v by grind)
  have b2 := plus_mono (show R.pv p0 v.2 * exp (R.tht (R.nu s c true) a x) * (1 - ofRat C.eps) - R.accT (R.tj s c a false x) (R.tj s c a true x) true v
    ≤ ofRat T.Kl * R.pw ((R.tj s c a true x - R.wlo - R.off v.2 : Int) : ℝ) - R.accT (R.tj s c a false x) (R.tj s c a true x) true v by grind)
  grind
theorem scale_le {i m : ℝ} {d p : Rat} (n : Nat) (f g : Nat → ℝ) (hi : 0 ≤ i) (hp : (1 - ofRat p) * i = 1)
    (h : sumTo n (fun t => f t * g t) ≤ ofRat (d * (1 - p))) : sumTo n (fun t => f t * i * g t) ≤ ofRat d := by
  have := mul_le_right hi h
  rw [← sumTo_mul_right, Real.ofRat_mul, Real.ofRat_sub, show ofRat 1 = 1 from rfl,
    sumTo_congr (g := fun t => f t * i * g t) fun _ _ => by grind, Semiring.mul_assoc, hp, Semiring.mul_one] at this
  exact this
theorem tested_of (h : R.Ok) (hT : R.Tail T.Ku T.Kl) (t1 : R.Theta (thOf T.th) T.x1) (t2 : R.Theta0 (thOf T.tz) T.x2)
    (g1 : R.p1.Mgf R.L T.γ) (g2 : R.p2.Mgf R.L T.γ) (hf : Fit R T C p0 u) (v1 : V1 T = true) (v2 : V2 T = true) (v3 : V3 T = true) :
    R.Tested C p0 := by
  intro s c hi
  obtain ⟨⟨f1, D0, D1, hB, Z0, Z1, γ0, γ1, K1, K2⟩, ⟨x1a, x1b, x2a, x2b, k1a, k1b, _, k3a, k3b, ka, kb, _, na, nb⟩, ⟨s1, s2, sk⟩, ⟨S1, S2, S3⟩,
    ⟨u0, u1, i1, i2, u2⟩, hc, p1, p2, p3, p4, e0, e1, c1, c2⟩ := hf
  have hn := Row.norms h hi f1
  have hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku := ⟨K1, K2⟩
  have l := fun a (ha : a < 32) x j => link_tj h hn hB ha j x
  have q : (0 : ℝ) < 1 - ofRat C.pmax := by have : ofRat C.pmax < 1 := Real.ofRat_lt.2 p3; grind
  have qi : (1 - ofRat C.pmax) * (1 - ofRat C.pmax)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have q0 := Std.le_of_lt (Noise.inv_pos' q)
  have z02 : (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 2 := by decide +kernel
  refine ⟨{
    T := T.x2 + 7
    c := fun t => cfs R T T.tz T.x2 T.kk T.kk T.kk t * (1 - ofRat C.pmax)⁻¹
    ex := exs T.x2 T.kk T.kk T.kk
    W := fun a x => sumTo (T.x1 + 7) fun t => cfs R T T.th T.x1 T.k1 T.k2 T.k3 t *
      exp (((exs T.x1 T.k1 T.k2 T.k3 t).1 : ℝ) * R.tht (R.nu s c false) a x + ((exs T.x1 T.k1 T.k2 T.k3 t).2 : ℝ) * R.tht (R.nu s c true) a x)
    supp := Row.nu_supp R s c
    norm := norm_of h hn hB s1 hc
    p_range := fun v _ => ?_
    p_mean := p_mean h p1 p4
    range := Row.acc_range R s c
    same := fun a j v x _ hv ho => Row.acc_same h s c j hv ho
    up := fun a j v x ha _ => ?_
    c_nonneg := fun t => mul_nonneg' (cfs_nonneg R hK _ _ _ _ _ t) q0
    low := fun a v x ha hv => ?_
    d0 := fun a ha => ?_
    d1 := fun a ha => ?_
    mean := fun a x ha => ?_
    mass := ?_
    okmass := fun a ha => ?_ }⟩
  · have f := pv_facts h p1 v
    have := Real.ofRat_le.2 p2
    rw [Real.ofRat_mul, show ofRat 2 = 2 from rfl] at this
    exact ⟨f.1, by grind⟩
  · rw [Row.acc'_eq, Row.tht_eq h s c ha j x]
    refine Std.le_trans (Row.accT_up h hT _ _ j v) ?_
    rw [show (if j then R.tj s c a true x else R.tj s c a false x) = R.tj s c a j x by cases j <;> rfl]
    exact up_one h p1 e0 K2 ⟨Rat.le_trans D0 D1, hB⟩ c2 (hn.xi a j ha).2 _
  · have a1 := defi_ge h p1 e1 K1 c1 (l a ha x) v
    have a2 := Row.defi_le (k1 := T.kk) (k2 := T.kk) (k3 := T.kk) h hT hK ka (by omega) (R.tj s c a false x) (R.tj s c a true x) hv
    have a3 := Row.p12_le h hT x2a t2 (R.tj s c a false x) (R.tj s c a true x) v
    have a4 := env_ge (k1 := T.kk) (k2 := T.kk) (k3 := T.kk) hK (l a ha x false) (l a ha x true) T.tz x2b kb kb
    rw [← sumTo_mul_left, sumTo_congr (g := fun j => cfs R T T.tz T.x2 T.kk T.kk T.kk j * exp (((exs T.x2 T.kk T.kk T.kk j).1 : ℝ) * R.tht (R.nu s c false) a x
      + ((exs T.x2 T.kk T.kk T.kk j).2 : ℝ) * R.tht (R.nu s c true) a x)) fun _ _ => by grind]
    grind
  · refine scale_le (m := 0) _ _ _ q0 qi ?_
    have := env_sum (sl := 0) hK hn ⟨D0, D1⟩ hB ⟨Z0, Z1⟩ x2b (by omega) (by omega) z02 z02.1 (by rw [Rat.add_zero]; exact v2) S2 ha
    refine Std.le_trans (Std.le_of_eq (sumTo_congr fun t _ => ?_)) this
    unfold wj; rw [Real.ofRat_zero]; congr 2; split <;> grind
  · simp only [Semiring.mul_assoc (_ * (1 - ofRat C.pmax)⁻¹) (exp _)]
    refine scale_le (m := 0) _ _ _ q0 qi (Std.le_trans (sumTo_le fun t _ => ?_) (env_sum hK hn ⟨D0, D1⟩ hB ⟨Z0, Z1⟩ x2b (by omega) (by omega)
      ⟨s2.2.1, s2.2.2.1⟩ sk.2.1 v3 S3 ha))
    refine mul_le_left (cfs_nonneg R hK _ _ _ _ _ t) ?_
    rw [exp_add]
    refine mul_le_left (exp_nn _) ?_
    have b := exs_abs T.x2 T.kk t
    unfold wj; split
    · next k => rw [if_pos k] at b; exact sqrt_exp (chb_of h hn s2 ha _ b)
    · next k => rw [if_neg k] at b; exact sqrt_exp (chb_of h hn sk ha _ b)
  · have a1 := avg2_le (c := R.sing T.Ku T.Kl T.k1 T.k2 T.k3 (R.tj s c a false x) + R.sing T.Ku T.Kl T.k1 T.k2 T.k3 (R.tj s c a true x)) fun v hv =>
      Std.le_trans (defi_ge h p1 e1 K1 c1 (l a ha x) v) (show _ ≤ 2 * R.p12 (R.tj s c a false x) (R.tj s c a true x) v + _ by
        have := Row.defi_le (k2 := T.k2) h hT hK k1a k3a (R.tj s c a false x) (R.tj s c a true x) hv; grind)
    have a3 := Row.p12_mean h hT x1a t1 (R.tj s c a false x) (R.tj s c a true x)
    have a4 := env_ge (k2 := T.k2) hK (l a ha x false) (l a ha x true) T.th x1b k1b k3b
    grind
  · have := Real.ofRat_le.2 u1
    rw [Real.ofRat_pow, Real.ofRat_add, Real.ofRat_add, show ofRat 1 = 1 from rfl] at this
    refine Std.le_trans (Row.mass_le h g1 g2 _ _ _ (cfs_nonneg R hK _ _ _ _ _) _ fun a ha => ?_) this
    refine Std.le_trans (Std.le_of_eq (sumTo_congr fun t _ => ?_)) (env_sum hK hn ⟨D0, D1⟩ hB ⟨Z0, Z1⟩ x1b (by omega) k3a ⟨γ0, by grind⟩ γ0 v1 S1 ha)
    unfold wj; rw [Real.ofRat_zero]; congr 2; split <;> grind
  · have w1 := wrap_mean h g1 g2 γ0 na ha false (hn.xi a false ha) i1 i2
    have w2 := wrap_mean h g1 g2 γ0 na ha true (hn.xi a true ha) i1 i2
    have f := Real.ofRat_le.2 u2
    rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_add, show ofRat 2 = 2 from rfl] at f
    refine Std.le_trans ((mean_Ex R).mono _ (fun x => wrap R T (R.tht (R.nu s c false) a x) + wrap R T (R.tht (R.nu s c true) a x)) fun x => ?_) ?_
    · have b1 := wrap_ge (T := T) h (l a ha x false) nb
      have b2 := wrap_ge (T := T) h (l a ha x true) nb
      unfold iv; split
      · grind
      · next k =>
        by_cases c : R.whi - 𝐩 ≤ R.tj s c a false x ∧ R.tj s c a false x + (R.F.length * 𝐠 + 2 * 𝐒 : Nat) ≤ 𝐩 + R.wlo
        · have := b2.2 fun d => k fun j => by cases j <;> assumption
          grind
        · have := b1.2 c; grind
    · rw [(mean_Ex R).add]; grind
end Lighter.Te
