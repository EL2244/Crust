import Model.Lighter.TeSum
import Model.Lighter.TeTheta
/-! The side of the test from the certificate. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {T : Cert} {C : Num} {p0 u : Rat}
theorem Lp_range (h : R.Ok) : 2000000000 ≤ R.Lp ∧ R.Lp ≤ 2 ^ 33 ∧ (𝐩ₙ : Rat) / (R.L * (𝐩ₙ - 1 : Nat)) = 1 / R.Lp := by
  obtain ⟨_, _, _, _, _, _, a, b, _⟩ := h.p1.num
  have e : ((𝐩ₙ - 1 : Nat) : Rat) = 16291530648 := by decide +kernel
  have e' : ((𝐩ₙ : Nat) : Rat) = 16291530649 := by decide +kernel
  unfold Row.Lp
  rw [e, e']
  refine ⟨by grind, by grind, ?_⟩
  have : R.L ≠ 0 := by grind
  grind
theorem bern {y : ℝ} (h : y ≤ 1) (n : Nat) : 1 - (n : ℝ) * y ≤ (1 - y) ^ n := by
  induction n with
  | zero => rw [Noise.cast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, Noise.cast_add, Noise.cast_one]
    have a := mul_le_right (show 0 ≤ 1 - y by grind) ih
    have b := mul_nonneg' (Noise.cast_nonneg (K := ℝ) n) (sq_nn y)
    grind
theorem pv_facts (h : R.Ok) (hp : 0 < p0) (v : Nat) : 0 < R.pv p0 v ∧ R.pv p0 v ≤ ofRat p0 ∧
    ofRat p0 * (1 - (R.off v : ℝ) / ofRat R.Lp) ≤ R.pv p0 v ∧ ofRat p0 * R.pw (-(R.off v : ℝ)) ≤ R.pv p0 v ∧
    R.pv p0 v ≤ ofRat p0 * (1 + 1 / 2 ^ 64) * R.pw (-(R.off v : ℝ)) := by
  obtain ⟨l0, l1, e⟩ := Lp_range h
  have L0 : (2000000000 : ℝ) ≤ ofRat R.Lp := Real.ofRat_le.2 l0
  have P0 : 0 < ofRat p0 := Real.ofRat_lt (r := 0).2 hp
  have i : ofRat R.Lp * (ofRat R.Lp)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have x0 := Noise.inv_pos' (show 0 < ofRat R.Lp by grind)
  have o : (R.off v : ℝ) ≤ 134217728 := Noise.cast_le (K := ℝ) (Nat.le_of_lt (R.off_lt v))
  have o0 := Noise.cast_nonneg (K := ℝ) (R.off v)
  unfold Row.pv Row.pq Row.pw
  rw [e, Real.ofRat_mul, Real.ofRat_pow, kn_ofRat_base, Real.ofRat_div, show ofRat 1 = 1 from rfl]
  simp only [Field.div_eq_mul_inv, Semiring.one_mul]
  have x1 := mul_le_right (Std.le_of_lt x0) L0
  generalize (ofRat R.Lp)⁻¹ = X at *
  have X1 : X ≤ 1 / 2000000000 := by grind
  have s := sq_nn X
  have s1 := mul_le_left (Std.le_of_lt x0) X1
  have b0 : 0 ≤ 1 - X := by grind
  have b1 : 1 - X ≤ 1 - X + X * X * 2⁻¹ := by grind
  have b2 : 1 - X + X * X * 2⁻¹ ≤ 1 := by grind
  have c1 := pow_le_pow_left' b0 b1 (R.off v)
  have c2 := pow_le_pow_left' (Std.le_trans b0 b1) b2 (R.off v)
  rw [Semiring.one_pow] at c2
  have c3 := bern (y := X) (by grind) (R.off v)
  have d1 := pow_le_pow_left' (exp_nn _) (show exp (-X) ≤ 1 - X + X * X * 2⁻¹ by have := (exp_neg_bounds (Std.le_of_lt x0) (by grind)).2; grind) (R.off v)
  have d2 := pow_le_pow_left' (Std.le_trans b0 b1) (show 1 - X + X * X * 2⁻¹ ≤ exp (-(X * (1 - X * X))) by
    have := kn_base_le_exp x0 (by grind); grind) (R.off v)
  rw [← exp_nat_mul] at d1 d2
  have g : exp ((R.off v : ℝ) * -(X * (1 - X * X))) ≤ (1 + 1 / 2 ^ 64) * exp (-(R.off v : ℝ) * X) := by
    have t : exp (1 / 2 ^ 65 : ℝ) ≤ 1 + 1 / 2 ^ 64 := by have := dl_exp_small (y := 1 / 2 ^ 65) (by grind) (by grind); grind
    refine Std.le_trans ?_ (mul_le_right (exp_nn _) t)
    rw [← exp_add]
    refine exp_le_exp ?_
    have u1 := mul_le_right s X1
    have u2 : X * (X * X) ≤ 1 / 8000000000000000000000000000 := by grind
    have u3 := Noise.mul_le_mul4 o0 o (mul_nonneg' (Std.le_of_lt x0) s) u2
    grind
  have pos := Noise.pow_pos' (show 0 < 1 - X + X * X * 2⁻¹ by grind) (R.off v)
  rw [show (R.off v : ℝ) * -X = -(R.off v : ℝ) * X by grind] at d1
  generalize (1 - X + X * X * 2⁻¹) ^ R.off v = q at *
  have P := Std.le_of_lt P0
  refine ⟨mul_pos' P0 pos, ?_, mul_le_left P (Std.le_trans c3 c1), mul_le_left P d1, ?_⟩
  · have := mul_le_left P c2; grind
  · have := mul_le_left P (Std.le_trans d2 g); grind
theorem pw_split (R : Row) (t : Int) (v : Nat) : R.pw ((t - R.wlo - R.off v : Int) : ℝ)
    = exp ((t : ℝ) / ofRat R.Lp) * exp (-ofRat ((R.wlo : Rat) / R.Lp)) * R.pw (-(R.off v : ℝ)) := by
  unfold Row.pw
  rw [← exp_add, ← exp_add, Real.ofRat_div, Real.ofRat_intCast, Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_natCast]
  congr 1; simp only [Field.div_eq_mul_inv]; grind
theorem w_in (h : R.Ok) : 0 ≤ (R.wlo : Rat) / R.Lp ∧ (R.wlo : Rat) / R.Lp ≤ 10 := by
  obtain ⟨l0, _, _⟩ := Lp_range h
  obtain ⟨a, b, c⟩ := h.window
  have a' : (0 : Rat) ≤ (R.wlo : Rat) := Rat.intCast_nonneg.2 (by omega)
  have b' : (R.wlo : Rat) ≤ ((16291530649 : Int) : Rat) := Rat.intCast_le_intCast.2 (by omega)
  have e : ((16291530649 : Int) : Rat) = 16291530649 := by decide +kernel
  refine ⟨Skel.div_nonneg' a' (by grind), ?_⟩
  have i0 : 0 ≤ R.Lp⁻¹ := Skel.inv_nonneg' (by grind)
  have i1 : R.Lp * R.Lp⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have m1 := Rat.mul_le_mul_of_nonneg_right b' i0
  have m2 := Rat.mul_le_mul_of_nonneg_right l0 i0
  rw [Rat.div_def]; grind
theorem low_one (h : R.Ok) (hp : 0 < p0) (he : C.eps ≤ 1) (hK : 0 ≤ T.Kl) (hc : p0 * (1 + 1 / 2 ^ 64) * (1 - C.eps) ≤ T.Kl * eL ((R.wlo : Rat) / R.Lp))
    {t : Int} {θ : ℝ} (hl : Link R t θ) (v : Nat) :
    R.pv p0 v * exp θ * (1 - ofRat C.eps) ≤ ofRat T.Kl * R.pw ((t - R.wlo - R.off v : Int) : ℝ) := by
  obtain ⟨ξ, a0, _, rfl⟩ := hl.ex
  have w := w_in h
  have e := mul_le_left (ofRat_nonneg hK) (eL_spec w.1 (by unfold In; grind))
  have c := Real.ofRat_le.2 hc
  simp only [Real.ofRat_mul, Real.ofRat_add, Real.ofRat_sub, Real.ofRat_div 1, Real.ofRat_pow] at c
  have c' : ofRat p0 * (1 + 1 / 2 ^ 64) * (1 - ofRat C.eps) ≤ ofRat T.Kl * exp (-ofRat ((R.wlo : Rat) / R.Lp)) := Std.le_trans c e
  have f := (pv_facts h hp v)
  have e1 : 0 ≤ 1 - ofRat C.eps := by have : ofRat C.eps ≤ 1 := Real.ofRat_le.2 he; grind
  have x := exp_le_exp (show (t : ℝ) / ofRat R.Lp - ξ / (2 * 16291530649) ≤ (t : ℝ) / ofRat R.Lp by grind)
  have m1 := mul_le_right e1 (Noise.mul_le_mul4 (Std.le_of_lt f.1) f.2.2.2.2 (exp_nn _) x)
  have m2 := mul_le_right (mul_nonneg' (exp_nn ((t : ℝ) / ofRat R.Lp)) (exp_nn (-(R.off v : ℝ) / ofRat R.Lp))) c'
  rw [pw_split]
  unfold Row.pw at m1 ⊢
  grind
theorem up_one (h : R.Ok) (hp : 0 < p0) (he : 0 ≤ C.eps) (hK : 0 ≤ T.Ku) (hB : 0 ≤ T.B2 ∧ T.B2 ≤ 1 / 100)
    (hc : T.Ku * eP (-((R.wlo : Rat) / R.Lp) + T.B2 / (2 * 16291530649)) ≤ p0 * (1 + C.eps))
    {t : Int} {ξ : ℝ} (hξ : ξ ≤ ofRat T.B2) (v : Nat) :
    ofRat T.Ku * R.pw ((t - R.wlo - R.off v : Int) : ℝ) ≤ R.pv p0 v * exp ((t : ℝ) / ofRat R.Lp - ξ / (2 * 16291530649)) * (1 + ofRat C.eps) := by
  have w := w_in h
  have e := mul_le_left (ofRat_nonneg hK) (eP_spec (y := -((R.wlo : Rat) / R.Lp) + T.B2 / (2 * 16291530649)) (by unfold In; grind))
  have c := Real.ofRat_le.2 hc
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_add 1, show ofRat 1 = 1 from rfl] at c
  rw [Real.ofRat_add, Real.ofRat_neg, Real.ofRat_div T.B2, Real.ofRat_mul, show ofRat 2 = 2 from rfl, show ofRat 16291530649 = 16291530649 from rfl] at e
  have x : exp ((t : ℝ) / ofRat R.Lp) * exp (-ofRat ((R.wlo : Rat) / R.Lp)) ≤ exp (-ofRat ((R.wlo : Rat) / R.Lp) + ofRat T.B2 / (2 * 16291530649))
      * exp ((t : ℝ) / ofRat R.Lp - ξ / (2 * 16291530649)) := by
    rw [← exp_add, ← exp_add]; exact exp_le_exp (by grind)
  have f := (pv_facts h hp v).2.2.2.1
  have e1 : 0 ≤ 1 + ofRat C.eps := by have := ofRat_nonneg he; grind
  have n := exp_nn ((t : ℝ) / ofRat R.Lp - ξ / (2 * 16291530649))
  have w0 : 0 ≤ R.pw (-(R.off v : ℝ)) := exp_nn _
  have m1 := mul_le_right w0 (mul_le_left (ofRat_nonneg hK) x)
  have m2 := mul_le_right w0 (mul_le_right n (Std.le_trans e c))
  have m3 := mul_le_right e1 (mul_le_right n f)
  rw [pw_split]
  grind
theorem plus_mono {a b : ℝ} (h : a ≤ b) : plus a ≤ plus b := by
  unfold plus
  rcases BasicAux.ab_cases a with x | x <;> rcases BasicAux.ab_cases b with y | y <;> grind
theorem p_mean (h : R.Ok) (hp : 0 < p0) (hc : C.plo ≤ 2 * p0 * (1 - 67500000 / R.Lp)) : ofRat C.plo ≤ 2 * avg 𝐩ₙ (R.pv p0) := by
  have a := Noise.avg_le (N := 𝐩ₙ) fun v _ => (pv_facts h hp v).2.2.1
  have c := Real.ofRat_le.2 hc
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_sub, Real.ofRat_div, show ofRat 2 = 2 from rfl, show ofRat 1 = 1 from rfl,
    show ofRat 67500000 = 67500000 from rfl] at c
  simp only [Field.div_eq_mul_inv] at a c
  rw [Noise.avg_mul_left, Noise.avg_sub, Noise.avg_const (by decide), Noise.avg_mul_right] at a
  have L0 : (2000000000 : ℝ) ≤ ofRat R.Lp := Real.ofRat_le.2 (Lp_range h).1
  have x0 := Noise.inv_pos' (show 0 < ofRat R.Lp by grind)
  have m := mul_le_left (Std.le_of_lt (Real.ofRat_lt (r := 0).2 hp)) (mul_le_right (Std.le_of_lt x0) (Row.off_mean h))
  grind
end Lighter.Te
