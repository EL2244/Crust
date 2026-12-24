import Model.Lighter.TeLA
import Model.Lighter.TeLB
/-! Powers of λ, the tail, and the terms with one exponent. -/
namespace Lighter.TeL
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Noise.avg Noise.avgVec exp Row.top Row.off
variable {R : Row} {Ku Kl : Rat}
theorem icast_le {a b : Int} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Real.ofRat_le.2 (Rat.intCast_le_intCast.2 h)
theorem Lp_pos (h : R.Ok) : (0 : ℝ) < ofRat R.Lp := by
  rw [← Real.ofRat_zero, Real.ofRat_lt]
  have a : (2 : Rat) ^ 31 ≤ R.L := h.p1.num.2.2.2.2.2.2.1
  have b : (0 : Rat) < 2 ^ 31 := by decide +kernel
  unfold Row.Lp
  rw [Rat.div_def]
  exact mul_pos' (mul_pos' (by grind) (by decide +kernel)) (by decide +kernel)
theorem pw_nn (R : Row) (y : ℝ) : 0 ≤ R.pw y := Std.le_of_lt (exp_pos _)
theorem pw_add (R : Row) (a b : ℝ) : R.pw (a + b) = R.pw a * R.pw b := by
  unfold Row.pw; rw [← exp_add]; congr 1; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
theorem pw_nat (R : Row) (k : Nat) (a : ℝ) : R.pw ((k : ℝ) * a) = R.pw a ^ k := by
  unfold Row.pw; rw [← exp_nat_mul]; congr 1; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
theorem pw_le (h : R.Ok) {a b : ℝ} (hab : a ≤ b) : R.pw a ≤ R.pw b := by
  unfold Row.pw; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  exact exp_le_exp (mul_le_right (Std.le_of_lt (Noise.inv_pos' (Lp_pos h))) hab)
theorem pwI_le (h : R.Ok) {a b : Int} (hab : a ≤ b) : R.pw (a : ℝ) ≤ R.pw (b : ℝ) := pw_le h (icast_le hab)
theorem pwI_add (R : Row) (a b : Int) : R.pw ((a + b : Int) : ℝ) = R.pw (a : ℝ) * R.pw (b : ℝ) := by rw [Ring.intCast_add, pw_add]
theorem pwI_nat (R : Row) (k : Nat) (a : Int) : R.pw ((k * a : Int) : ℝ) = R.pw (a : ℝ) ^ k := by
  rw [Ring.intCast_mul, Ring.intCast_natCast, pw_nat]
theorem bern {y : ℝ} (h : -1 ≤ y) (n : Nat) : 1 + (n : ℝ) * y ≤ (1 + y) ^ n := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.natCast_succ, Semiring.pow_succ]
    have a := mul_le_right (c := 1 + y) (by grind) ih
    have b := mul_nonneg' (Noise.cast_nonneg (K := ℝ) n) (sq_nn y)
    grind
theorem cx_nn (k : Nat) : 0 ≤ Cx k := Skel.div_nonneg' Rat.natCast_nonneg Rat.natCast_nonneg
theorem cx_le {k : Nat} (hk : 2 ≤ k) {z : ℝ} (hz : 0 ≤ z) : z - 1 ≤ ofRat (Cx k) * z ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hN : (0 : ℝ) < (n : ℝ) := Noise.cast_pos (by omega)
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by grind
  have e : ofRat (Cx (n + 1)) = (n : ℝ) ^ n * (((n : ℝ) + 1) ^ (n + 1))⁻¹ := by
    unfold Cx
    rw [Real.ofRat_div, Nat.add_sub_cancel, Field.div_eq_mul_inv]
    show ((n ^ n : Nat) : ℝ) * ((((n + 1) ^ (n + 1) : Nat) : ℝ))⁻¹ = _
    rw [Semiring.natCast_pow, Semiring.natCast_pow, Semiring.natCast_succ]
  have i1 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i0 := Noise.inv_pos' hM
  have p1 := Noise.pow_mul_inv_pow (K := ℝ) (a := (n : ℝ) + 1) (by grind) (n + 1)
  have p0 := Noise.pow_pos' hM (n + 1)
  have p2 : ((n : ℝ) + 1) ^ (n + 1) * (((n : ℝ) + 1) ^ (n + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have b := bern (y := z * (n : ℝ) * ((n : ℝ) + 1)⁻¹ - 1) (by have := mul_nonneg' (mul_nonneg' hz (Std.le_of_lt hN)) (Std.le_of_lt i0); grind) (n + 1)
  rw [show 1 + (z * (n : ℝ) * ((n : ℝ) + 1)⁻¹ - 1) = z * (n : ℝ) * ((n : ℝ) + 1)⁻¹ by grind, CommSemiring.mul_pow, CommSemiring.mul_pow,
    Semiring.natCast_succ, Semiring.pow_succ (n : ℝ) n] at b
  rw [e]
  generalize ((n : ℝ) + 1) ^ (n + 1) = A at *
  generalize ((n : ℝ) + 1)⁻¹ ^ (n + 1) = B at *
  have eB : B = A⁻¹ := by
    have : B = B * (A * A⁻¹) := by rw [p2, Semiring.mul_one]
    have : B * (A * A⁻¹) = (A * B) * A⁻¹ := by grind
    grind
  rw [← eB]
  generalize ((n : ℝ) + 1)⁻¹ = I at *
  refine Noise.le_of_mul_le hN ?_
  have : 1 + ((n : ℝ) + 1) * (z * (n : ℝ) * I - 1) = (n : ℝ) * (z - 1) := by
    have : ((n : ℝ) + 1) * (z * (n : ℝ) * I) = z * (n : ℝ) * (((n : ℝ) + 1) * I) := by grind
    rw [i1] at this; grind
  generalize (n : ℝ) ^ n = C at *
  generalize z ^ (n + 1) = Z at *
  grind
theorem plus_le {x c : ℝ} (h : x ≤ c) (hc : 0 ≤ c) : plus x ≤ c := by
  unfold plus; rcases BasicAux.ab_cases x with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e] <;> grind
theorem tail_nn (R : Row) (e : Int) : 0 ≤ R.tail e := by
  rw [tail_eq]; exact avg_nn (by decide) fun _ _ => fine_nn fun _ => iv_nn _
theorem any_mono {a b : Int} (h : a ≤ b) {o : Option Nat} (k : rb (b) o = true) : rb (a) o = true := by
  cases o with
  | none => cases k
  | some n => have : b ≤ n := of_decide_eq_true k; exact decide_eq_true (by omega)
theorem tail_anti (R : Row) {a b : Int} (h : a ≤ b) : R.tail b ≤ R.tail a := by
  rw [tail_eq, tail_eq]
  exact Noise.avg_le fun _ _ => fine_le fun _ _ => iv_le (any_mono h)
theorem tail_zero (R : Row) {e : Int} (h : (R.nhi + 1) * 134217728 + 16777216 ≤ e) : R.tail e ≤ 0 := by
  rw [tail_eq]
  have : (avg 𝐔 fun u => R.fineR fun d => reach e (R.level u d)) ≤ avg 𝐔 fun _ => R.fineR fun _ => 0 := Noise.avg_le fun u _ => fine_le fun d hd => by
    unfold reach
    rw [iv_f]; exact Std.le_refl _
    cases k : R.level u d with
    | none => exact fun a => by cases a
    | some n =>
      intro a
      have a : e ≤ n := of_decide_eq_true a
      have := level_some k; have := above_le R.F u
      unfold Row.nhi at h; omega
  rwa [fine_const, Noise.avg_const (by decide)] at this
theorem bit_up (t : Int) (o : Option Nat) (v : Nat) (h : R.bit' t o v = true) : rb (R.wlo + R.off v - t) o = true := by
  cases o with
  | none => cases h
  | some n => rw [bit'_some] at h; have := (_root_.of_decide_eq_true h).1; exact decide_eq_true (by omega)
theorem bit_low (t : Int) (o : Option Nat) (v : Nat) :
    reach (R.wlo + R.off v - t) o - reach (R.top v + 1 - t) o ≤ iv (R.bit' t o v = true) := by
  unfold reach
  by_cases c : R.bit' t o v = true
  · rw [iv_t c]
    have := iv_nn (rb (R.top v + 1 - t) o = true)
    have := iv_le (p := rb (R.wlo + R.off v - t) o = true) (q := True) fun _ => trivial
    rw [iv_t trivial] at this; grind
  · rw [iv_f c]
    have := iv_le (p := rb (R.wlo + R.off v - t) o = true) (q := rb (R.top v + 1 - t) o = true) fun a => by
      cases o with
      | none => cases a
      | some n =>
        have a : R.wlo + R.off v - t ≤ n := of_decide_eq_true a
        have b : ¬ (R.wlo + R.off v ≤ t + n ∧ t + n ≤ R.top v) := fun k => c (by rw [bit'_some]; exact decide_eq_true k)
        exact decide_eq_true (by omega)
    grind
theorem pick_iv (b b' : Bool) : (iv (Row.pick b b' = some false) : ℝ) = iv (b = true) - iv (b = true ∧ b' = true) ∧
    (iv (Row.pick b b' = some true) : ℝ) = iv (b' = true) - iv (b = true ∧ b' = true) := by
  cases b <;> cases b' <;> simp [Row.pick, iv] <;> grind
theorem pick_le (b b' j : Bool) (h : Row.pick b b' = some j) : (if j then b' else b) = true := by
  revert h; cases b <;> cases b' <;> cases j <;> decide
theorem accT_up (hT : R.Tail Ku Kl) (t t' : Int) (j : Bool) (v : Nat × Nat) :
    R.accT t t' j v ≤ ofRat Ku * R.pw (((if j then t' else t) - R.wlo - R.off (sd j v) : Int) : ℝ) := by
  have u := hT.up (R.wlo + R.off (sd j v) - (if j then t' else t))
  rw [← Ring.intCast_neg, show -(R.wlo + R.off (sd j v) - (if j then t' else t)) = (if j then t' else t) - R.wlo - R.off (sd j v) by omega] at u
  refine Std.le_trans ?_ u
  cases j
  · rw [← noise_fst]; exact noise_le fun _ _ _ _ _ _ => iv_le fun k => bit_up _ _ _ (pick_le _ _ _ k)
  · rw [← noise_snd]; exact noise_le fun _ _ _ _ _ _ => iv_le fun k => bit_up _ _ _ (pick_le _ _ _ k)
theorem accT_low (R : Row) (t t' : Int) (v : Nat × Nat) :
    R.tail (R.wlo + R.off v.1 - t) - R.tail (R.top v.1 + 1 - t) - R.p12 t t' v ≤ R.accT t t' false v ∧
    R.tail (R.wlo + R.off v.2 - t') - R.tail (R.top v.2 + 1 - t') - R.p12 t t' v ≤ R.accT t t' true v := by
  unfold Row.p12 Row.accT
  constructor
  · rw [← noise_fst, ← noise_fst, ← lin_sub (lin_noise R), ← lin_sub (lin_noise R)]
    refine noise_le fun u d d' _ _ _ => ?_
    have := bit_low (R := R) t (R.level u d) v.1
    rw [(pick_iv _ _).1]; grind
  · rw [← noise_snd, ← noise_snd, ← lin_sub (lin_noise R), ← lin_sub (lin_noise R)]
    refine noise_le fun u d d' _ _ _ => ?_
    have := bit_low (R := R) t' (R.level (𝐔 - 1 - u) d') v.2
    rw [(pick_iv _ _).2]; grind
theorem case_low (h : R.Ok) (hT : R.Tail Ku Kl) (hK : 0 ≤ Kl) {k : Nat} (hk : 2 ≤ k) (t : Int) (o : Nat) (c : R.wlo + o - t < 25165824) :
    ofRat Kl * R.pw ((t - R.wlo - o : Int) : ℝ) - R.tail (R.wlo + o - t) ≤ ofRat (Kl * Cx k) * R.pw ((-(3 * 𝐒) + k * (t - R.wlo + 3 * 𝐒) : Int) : ℝ) := by
  have n1 : 1 ≤ R.nhi := by have := h.tables.2.2.2.1; unfold Row.nhi; omega
  have a := hT.low 25165824 (by omega) (by omega)
  have b := tail_anti R (a := R.wlo + o - t) (b := 25165824) (by omega)
  rw [← Ring.intCast_neg] at a
  have e : R.pw ((t - R.wlo - o : Int) : ℝ) = R.pw ((-25165824 : Int) : ℝ) * R.pw ((t - R.wlo - o + 25165824 : Int) : ℝ) := by
    rw [← pwI_add]; congr 2; omega
  have z := cx_le hk (pw_nn R ((t - R.wlo - o + 25165824 : Int) : ℝ))
  rw [← pwI_nat] at z
  have m : R.pw ((k * (t - R.wlo - o + 25165824) : Int) : ℝ) ≤ R.pw ((k * (t - R.wlo + 3 * 𝐒) : Int) : ℝ) :=
    pwI_le h (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  rw [pwI_add, Real.ofRat_mul, e, show (-(3 * 𝐒) : Int) = -25165824 by omega]
  have z2 := Std.le_trans z (mul_le_left (ofRat_nonneg (cx_nn k)) m)
  have z3 := mul_le_left (mul_nonneg' (ofRat_nonneg hK) (pw_nn R ((-25165824 : Int) : ℝ))) z2
  grind
theorem case_high (h : R.Ok) (hK : 0 ≤ Kl) (k : Nat) (t : Int) {o : Nat} (ho : o < 134217728) (c : R.nhi * 134217728 < R.wlo + o - t) :
    ofRat Kl * R.pw ((t - R.wlo - o : Int) : ℝ) ≤ ofRat Kl * R.pw ((-(R.nhi * 𝐠) - k * (t - R.wlo + (R.nhi - 1) * 𝐠) : Int) : ℝ) := by
  refine mul_le_left (ofRat_nonneg hK) (pwI_le h ?_)
  have : (k : Int) * (t - R.wlo + (R.nhi - 1) * 𝐠) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  omega
theorem case_top (h : R.Ok) (hT : R.Tail Ku Kl) (hK : 0 ≤ Ku) {k : Nat} (hk : 1 ≤ k) (t : Int) {v : Nat} (hv : v < 𝐩ₙ) :
    R.tail (R.top v + 1 - t) ≤ ofRat Ku * R.pw ((-((R.nhi + 1) * 𝐠 + 2 * 𝐒) + k * (t - (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) : Int) : ℝ) := by
  have r := top_range h hv
  by_cases c : R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒 ≤ t
  · have a := hT.up (R.top v + 1 - t)
    rw [← Ring.intCast_neg] at a
    refine Std.le_trans a (mul_le_left (ofRat_nonneg hK) (pwI_le h ?_))
    have : (1 : Int) * (t - (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) ≤ k * (t - (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · exact Std.le_trans (tail_zero R (by omega)) (mul_nonneg' (ofRat_nonneg hK) (pw_nn _ _))
theorem one_side (h : R.Ok) (hT : R.Tail Ku Kl) (hK : 0 ≤ Kl ∧ 0 ≤ Ku) {k1 k2 k3 : Nat} (h1 : 2 ≤ k1) (h3 : 1 ≤ k3) (t : Int) {v : Nat} (hv : v < 𝐩ₙ) :
    0 ≤ R.sing Ku Kl k1 k2 k3 t ∧ ofRat Kl * R.pw ((t - R.wlo - R.off v : Int) : ℝ) - (R.tail (R.wlo + R.off v - t) - R.tail (R.top v + 1 - t))
      ≤ R.sing Ku Kl k1 k2 k3 t := by
  have s1 := mul_nonneg' (ofRat_nonneg (Rat.mul_nonneg hK.1 (cx_nn k1))) (pw_nn R ((-(3 * 𝐒) + k1 * (t - R.wlo + 3 * 𝐒) : Int) : ℝ))
  have s2 := mul_nonneg' (ofRat_nonneg hK.1) (pw_nn R ((-(R.nhi * 𝐠) - k2 * (t - R.wlo + (R.nhi - 1) * 𝐠) : Int) : ℝ))
  have s3 := case_top h hT hK.2 h3 t hv
  have s4 := tail_nn R (R.top v + 1 - t)
  have s5 := tail_nn R (R.wlo + R.off v - t)
  unfold Row.sing
  refine ⟨by grind, ?_⟩
  by_cases c1 : R.wlo + R.off v - t < 25165824
  · have := case_low h hT hK.1 h1 t (R.off v) c1; grind
  · by_cases c2 : R.nhi * 134217728 < R.wlo + R.off v - t
    · have := case_high h hK.1 k2 t (off_lt R v) c2; grind
    · have a := hT.low (R.wlo + R.off v - t) (by omega) (by omega)
      rw [← Ring.intCast_neg, show -(R.wlo + R.off v - t) = t - R.wlo - R.off v by omega] at a
      grind
theorem p12_nn (R : Row) (t t' : Int) (v : Nat × Nat) : 0 ≤ R.p12 t t' v :=
  avg_nn (by decide) fun _ _ => fine_nn fun _ => fine_nn fun _ => iv_nn _
theorem defi_le (h : R.Ok) (hT : R.Tail Ku Kl) (hK : 0 ≤ Kl ∧ 0 ≤ Ku) {k1 k2 k3 : Nat} (h1 : 2 ≤ k1) (h3 : 1 ≤ k3) (t t' : Int) {v : Nat × Nat} (hv : In2 v) :
    R.defi Kl t t' v ≤ 2 * R.p12 t t' v + R.sing Ku Kl k1 k2 k3 t + R.sing Ku Kl k1 k2 k3 t' := by
  have a := one_side (k2 := k2) h hT hK h1 h3 t hv.1
  have b := one_side (k2 := k2) h hT hK h1 h3 t' hv.2
  have c := accT_low R t t' v
  have d := p12_nn R t t' v
  have e1 := plus_le (x := ofRat Kl * R.pw ((t - R.wlo - R.off v.1 : Int) : ℝ) - R.accT t t' false v)
    (c := R.p12 t t' v + R.sing Ku Kl k1 k2 k3 t) (by grind) (by grind)
  have e2 := plus_le (x := ofRat Kl * R.pw ((t' - R.wlo - R.off v.2 : Int) : ℝ) - R.accT t t' true v)
    (c := R.p12 t t' v + R.sing Ku Kl k1 k2 k3 t') (by grind) (by grind)
  unfold Row.defi; grind
theorem acc_same (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) {a : Nat} (j : Bool) {v : Nat × Nat} {x : XI} (hv : In2 v)
    (ho : R.okT s c a x) : R.acc s c a j v x = R.acc' s c a j v x := by
  unfold Row.acc Row.acc'
  rw [pr_noise, pr_noise]
  have e : ∀ u d d', d < 150994944 → d' < 150994944 →
      Row.pick (R.bit (R.tj s c a false x) (R.level u d) v.1) (R.bit (R.tj s c a true x) (R.level (𝐔 - 1 - u) d') v.2)
      = Row.pick (R.bit' (R.tj s c a false x) (R.level u d) v.1) (R.bit' (R.tj s c a true x) (R.level (𝐔 - 1 - u) d') v.2) := fun u d d' hd hd' => by
    rw [bit_eq h hv.1 (ho false).1 (ho false).2 u hd, bit_eq h hv.2 (ho true).1 (ho true).2 _ hd']
  exact Std.le_antisymm (noise_le fun u d d' _ hd hd' => iv_le fun k => (e u d d' hd hd') ▸ k)
    (noise_le fun u d d' _ hd hd' => iv_le fun k => (e u d d' hd hd').symm ▸ k)
end Lighter.TeL
