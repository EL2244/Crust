import Pingo.Statement.Contents
import Pingo.Bound.Proof.Loss
import Pingo.Masks.Main
import JointTest.Proof.Ends
/-! # Pingo: the bound in numbers

Factors are bounded by exponentials, so that each figure on a row is one inequality between rationals. -/
set_option exponentiation.threshold 800
noncomputable section
namespace Pingo.Game
open Real
open Common Coin JointTest
open Glaze.Proof (bits_eq_exp bits_169_9)
open Bound (Printed lines kappaSum)
open Bound.Proof (pow_le_exp inv_range eps_sq bits_up bits_low kappaSum_nonneg)
open Scores (cutFactor cut figures)

/-! ## The factors -/

/-- The factor for each signer. -/
def signerFactor : ℝ := cutFactor * (1 + 2⁻¹ ^ 110) * smoothFactor (1 / 2 ^ 110)

lemma figures_k (ρ Z α t) : (figures ρ Z α t).k = signerFactor := rfl
lemma figures_h (ρ Z α t) : (figures ρ Z α t).h = ρ.active := rfl
lemma one_le_k : 1 ≤ signerFactor := by rw [signerFactor, cutFactor, cut, smoothFactor]; norm_num
lemma k_le : signerFactor ≤ exp (1.0002 / 2 ^ 86) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [signerFactor, cutFactor, cut, smoothFactor]; norm_num

lemma one_le_smooth : 1 ≤ smoothFactor (1 / 2 ^ 110) := by rw [smoothFactor]; norm_num
lemma smooth_le : smoothFactor (1 / 2 ^ 110) ≤ exp (1 / 2 ^ 108) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [smoothFactor]; norm_num

lemma loop_nonneg (ρ Z α t) (L : ℕ) : 0 ≤ loopFactor (figures ρ Z α t) L := by
  have : exp (-L / 1025) ≤ 1 := exp_le_one_iff.2 (by have : (0 : ℝ) ≤ L := L.cast_nonneg; linarith)
  exact div_nonneg (pow_nonneg (zero_le_one.trans one_le_smooth) _) (by linarith)

lemma loop_range (ρ Z α t) (h : ρ.active ≤ 17) :
    1 ≤ loopFactor (figures ρ Z α t) (2 ^ 18) ∧ loopFactor (figures ρ Z α t) (2 ^ 18) ≤ exp (20 / 2 ^ 108) := by
  have e : exp (-((2 ^ 18 : ℕ) : ℝ) / 1025) ≤ 1 / 2 ^ 200 := by
    rw [← Glaze.Proof.bits_lit 200, bits_eq_exp, exp_le_exp]; push_cast; linarith [log_two_lt_d9]
  have e0 := exp_pos (-((2 ^ 18 : ℕ) : ℝ) / 1025)
  have s := pow_le_exp (zero_le_one.trans one_le_smooth) smooth_le (ρ.active + 2)
  have s1 : 1 ≤ smoothFactor (1 / 2 ^ 110) ^ (ρ.active + 2) := one_le_pow₀ one_le_smooth
  have a : (ρ.active : ℝ) ≤ 17 := by exact_mod_cast h
  change 1 ≤ smoothFactor (1 / 2 ^ 110) ^ (ρ.active + 2) / _ ∧ smoothFactor (1 / 2 ^ 110) ^ (ρ.active + 2) / _ ≤ _
  generalize exp (-((2 ^ 18 : ℕ) : ℝ) / 1025) = u at *
  have u1 : 0 < 1 - u := by linarith
  refine ⟨by rw [le_div_iff₀ u1]; linarith, ?_⟩
  have b : 1 / (1 - u) ≤ exp (1 / 2 ^ 108) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ u1]; linarith
  rw [div_eq_mul_one_div]
  refine (mul_le_mul s b (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]; push_cast; linarith

lemma moment_eq (ρ Z t) {α : ℝ} (h : α ≠ 0) (r : ℝ) : (figures ρ Z α t).M ^ (r / α) = exp (0.51 * α * eps ^ 2 * r) := by
  change exp _ ^ _ = _
  rw [← exp_mul]; congr 1; field_simp

lemma J_nonneg : 0 ≤ Masks.J := (lt_trans (by norm_num) Masks.jValue.1).le
lemma masks_nonneg (N : Budget) (ρ : Row) {α : ℝ} (h : 0 ≤ α) : 0 ≤ N.masks ρ α := by
  have := J_nonneg; have := kappaSum_nonneg ρ
  unfold Budget.masks; positivity
lemma small_nonneg (N : Budget) : 0 ≤ N.small := by unfold Budget.small; positivity

/-! ## The two parts -/

lemma rest_nonneg (N : Budget) (ρ Z α') {t : ℝ} (L : ℕ) (t0 : 0 ≤ t) : 0 ≤ 1 / 2 ^ 219 +
    freshTerm (figures ρ Z α' t) ⟨N.a, N.r, L⟩ N.calls N.acts + N.a * (figures ρ Z α' t).k ^ (figures ρ Z α' t).h * t := by
  have := zero_le_one.trans one_le_k
  rw [freshTerm, figures_k]; positivity

lemma core_nonneg (N : Budget) (ρ α' t) {R Z y : ℝ} (L : ℕ) (R0 : 0 ≤ R) (Z0 : 0 ≤ Z) (y0 : 0 ≤ y) :
    let n := figures ρ Z α' t
    0 ≤ (Z * n.k ^ n.h) ^ N.a * n.M ^ (N.r / α') * (loopFactor n L ^ N.a * R *
      (y + (N.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / α') := by
  intro n
  have : 0 ≤ n.k := zero_le_one.trans one_le_k
  have : 0 ≤ n.M := (exp_pos _).le
  have : 0 ≤ loopFactor n L := loop_nonneg _ _ _ _ _
  positivity

theorem twoParts : TwoParts := by
  intro N ρ R Z t α α' L y R0 Z0 t0 a1 y0
  have u0 := rest_nonneg N ρ Z α' L t0
  have v0 := core_nonneg N ρ α' t L R0 Z0 y0
  obtain ⟨i0, i1⟩ := inv_range a1
  have e := (exp_pos (N.masks ρ α)).le
  have s := small_nonneg N
  simp only [Budget.free, Budget.carried, Budget.bound] at *
  refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow u0 (by linarith) i0) e),
    le_add_of_nonneg_of_le s (mul_le_mul_of_nonneg_left (rpow_le_rpow v0 (by linarith) i0) e), ?_⟩
  have := mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow u0 v0 i0 i1) e
  linarith

lemma bound_mono (N : Budget) (ρ : Row) {R Z t α α' y y' : ℝ} (L : ℕ) (R0 : 0 ≤ R) (Z0 : 0 ≤ Z) (t0 : 0 ≤ t) (a1 : 1 < α)
    (a2 : 1 < α') (y0 : 0 ≤ y) (h : y ≤ y') : N.bound ρ R Z t α α' L y ≤ N.bound ρ R Z t α α' L y' := by
  have u0 := rest_nonneg N ρ Z α' L t0
  have v0 := core_nonneg N ρ α' t L R0 Z0 y0
  have i := (inv_range a1).1
  have j := (inv_range a2).1
  have : 0 ≤ (figures ρ Z α' t).k := zero_le_one.trans one_le_k
  have : 0 ≤ (figures ρ Z α' t).M := (exp_pos _).le
  have := loop_nonneg ρ Z α' t L
  simp only [Budget.bound] at *
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow (add_nonneg u0 v0) ?_ i) (exp_pos _).le)
  gcongr

/-! ## The caps -/
section Caps
variable {N : Budget} {x : Row × Printed} {h p : ℕ} {Z t : ℝ}

lemma calls_le (c : N.Within x h p Z t) : (N.calls : ℝ) ≤ 2 ^ 128 + 2 ^ 100 ∧ (N.acts : ℝ) ≤ 2 ^ 80 := by
  have := c.q; have := c.m; have := c.w; have := c.a
  have a : N.calls ≤ 2 ^ 128 + 2 ^ 100 := by unfold Budget.calls; omega
  have b : N.acts ≤ 2 ^ 80 := by unfold Budget.acts; omega
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

lemma real_caps (c : N.Within x h p Z t) :
    (N.a : ℝ) ≤ 2 ^ 72 ∧ (N.n : ℝ) ≤ h * 2 ^ 62 ∧ (N.s : ℝ) ≤ p * 2 ^ 64 ∧ (N.r : ℝ) ≤ h * 2 ^ 64 :=
  ⟨by exact_mod_cast c.a, by exact_mod_cast c.n, by exact_mod_cast c.s, by exact_mod_cast c.r⟩

/-- The price of the masks at the caps, in rationals. -/
def maskCap (ρ : Row) (h p α : ℝ) : ℝ :=
  α * (0.51 * (1 / 7.988) * ((p * 2 ^ 64 * 305 + h * 2 ^ 62 * ρ.active * kappaSum ρ) / 4 ^ 43)) +
    (p * 2 ^ 64 * 311 + h * 2 ^ 62 * ρ.active * 128) * (0.5359 / 2 ^ 86)

lemma masks_le (c : N.Within x h p Z t) {α : ℝ} (a0 : 0 ≤ α) : N.masks x.1 α ≤ maskCap x.1 h p α := by
  obtain ⟨-, n, s, -⟩ := real_caps c
  have e : (2 : ℝ) ^ (-86.9 : ℝ) ≤ 0.5359 / 2 ^ 86 := bits_up 86 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := J_nonneg; have := Masks.jValue.2.le; have := kappaSum_nonneg x.1
  unfold Budget.masks maskCap
  gcongr

/-- The inequality behind a loss of `B` bits at values from `2^{-K}` on. -/
def LossOk (x : Row × Printed) (h p K B : ℝ) : Prop := 0 ≤ B - K * (1 - (1 - 1 / 12000) * (1 - 1 / x.2.order)) ∧
  maskCap x.1 h p x.2.order + ((x.2.lack3 + 0.5) / 1000 + x.1.active * (1.0002 / 2 ^ 14) + h * 0.0022118 + 0.00001) *
    (1 - 1 / x.2.order) ≤ (B - K * (1 - (1 - 1 / 12000) * (1 - 1 / x.2.order))) * 0.6931471803

lemma carried_le (c : N.Within x h p Z t) (ha : x.1.active ≤ 17) (ho : 2 ≤ x.2.order) {K B R y v : ℝ} (b : LossOk x h p K B)
    (R1 : 1 ≤ R) (y0 : 0 ≤ y) (hy : y + 1.000001 / 2 ^ 257 ≤ 1.000001 * v) (hv : 2 ^ (-K) ≤ v) :
    N.carriedAt x R Z t y ≤ 2 ^ B * R * v := by
  obtain ⟨b0, b⟩ := b
  obtain ⟨a, -, -, r⟩ := real_caps c
  obtain ⟨c1, c2⟩ := calls_le c
  obtain ⟨l1, l2⟩ := loop_range x.1 Z 12000 t ha
  have o : (2 : ℝ) ≤ x.2.order := by exact_mod_cast ho
  obtain ⟨i0, i1⟩ := inv_range (show (1 : ℝ) < x.2.order by linarith)
  have v0 : 0 < v := (rpow_pos_of_pos two_pos _).trans_le hv
  have u0 : 0 < R * v := by positivity
  have hl : -K * log 2 ≤ log (R * v) := by
    rw [le_log_iff_exp_le u0, ← bits_eq_exp]; exact hv.trans (le_mul_of_one_le_left v0.le R1)
  have k0 := zero_le_one.trans one_le_k
  have f1 : (Z * signerFactor ^ x.1.active) ^ N.a ≤ exp ((x.2.lack3 + 0.5) / 1000 + x.1.active * (1.0002 / 2 ^ 14)) := by
    have z : Z ≤ exp (Z - 1) := by linarith [add_one_le_exp (Z - 1)]
    have g := mul_le_mul z (pow_le_exp k0 k_le x.1.active) (by positivity) (exp_pos _).le
    rw [← exp_add] at g
    refine (pow_le_exp (mul_nonneg (by linarith [c.lack.1]) (by positivity)) g _).trans (exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left a (x.1.active.cast_nonneg (α := ℝ))
    linarith [c.lack.2]
  have f2 : 0.51 * 12000 * eps ^ 2 * N.r ≤ h * 0.0022118 := by
    have := eps_sq
    calc _ ≤ (0.51 : ℝ) * 12000 * (0.7579 / 2 ^ 85) * (h * 2 ^ 64) := by gcongr
      _ ≤ _ := by linarith [h.cast_nonneg (α := ℝ)]
  have f3 : ((N.calls : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * N.acts + 4) ^ 2 / 2 ^ 513 ≤ 1.000001 / 2 ^ 257 := by
    calc _ ≤ ((2 ^ 128 + 2 ^ 100 : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * 2 ^ 80 + 4) ^ 2 / 2 ^ 513 := by gcongr
      _ ≤ _ := by norm_num
  have f4 : loopFactor (figures x.1 Z 12000 t) (2 ^ 18) ^ N.a * R *
      (y + ((N.calls : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * N.acts + 4) ^ 2 / 2 ^ 513) ≤ exp (0.00001 + log (R * v)) := by
    have g := (pow_le_exp (zero_le_one.trans l1) l2 N.a).trans (exp_le_exp.2 (show _ ≤ 0.000001 by linarith))
    have e : 1.000001 ≤ exp 0.000001 := by linarith [add_one_le_exp (0.000001 : ℝ)]
    calc _ ≤ exp 0.000001 * R * (exp 0.000001 * v) := by
          refine mul_le_mul (by gcongr) (le_trans (by linarith) (mul_le_mul_of_nonneg_right e v0.le)) (by positivity) (by positivity)
      _ = exp (0.000001 + 0.000001) * (R * v) := by rw [exp_add]; ring
      _ ≤ _ := by rw [exp_add 0.00001, exp_log u0]; gcongr; norm_num
  have f5 := rpow_le_rpow (by positivity) f4 (show (0 : ℝ) ≤ 1 - 1 / 12000 by norm_num)
  rw [← exp_mul] at f5
  have f6 := mul_le_mul (mul_le_mul f1 (exp_le_exp.2 f2) (exp_pos _).le (exp_pos _).le) f5 (by positivity) (by positivity)
  rw [← exp_add, ← exp_add, ← moment_eq x.1 Z t (by norm_num)] at f6
  have f7 := rpow_le_rpow (core_nonneg N x.1 12000 t (2 ^ 18) (by linarith) (by linarith [c.lack.1]) y0) f6 i0
  refine (mul_le_mul (exp_le_exp.2 (masks_le c (by linarith))) f7 (rpow_nonneg
    (core_nonneg N x.1 12000 t (2 ^ 18) (by linarith) (by linarith [c.lack.1]) y0) _) (exp_pos _).le).trans ?_
  rw [← exp_mul, ← exp_add, mul_assoc, rpow_def_of_pos two_pos]
  conv_rhs => rw [← exp_log u0, ← exp_add]
  rw [exp_le_exp]
  have g := mul_le_mul_of_nonneg_left log_two_gt_d9.le b0
  generalize 1 - 1 / (x.2.order : ℝ) = i at *
  have θ : 0 ≤ 1 - (1 - 1 / 12000) * i := by linarith
  have u := mul_le_mul_of_nonneg_left hl θ
  linarith
end Caps

section Free
variable {N : Budget} {x : Row × Printed} {h p : ℕ} {Z t : ℝ}

/-- The inequality behind a part with no advantage of at most `D 2⁻⁹⁵`. -/
def FreeOk (x : Row × Printed) (h p D : ℝ) : Prop :=
  let c := maskCap x.1 h p x.2.order + 67.24 / x.2.order
  c ≤ 1 ∧ p + 1 / 2 ^ 27 + (x.1.f * 0.5361 + 0.0001) / 4 * (1 + c + c ^ 2 / 2 + c ^ 3 * (2 / 9)) ≤ D

lemma exp_le_cubic {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : exp c ≤ 1 + c + c ^ 2 / 2 + c ^ 3 * (2 / 9) := by
  have := exp_bound' c0 c1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

lemma small_le (c : N.Within x h p Z t) (hh : h ≤ 17) : N.small ≤ (p + 1 / 2 ^ 27) / 2 ^ 95 := by
  obtain ⟨-, n, s, -⟩ := real_caps c
  have c1 := (calls_le c).1
  have n' : (N.n : ℝ) ≤ 17 * 2 ^ 62 := n.trans (by gcongr; exact_mod_cast hh)
  have a : (N.n : ℝ) ^ 2 ≤ (17 * 2 ^ 62) ^ 2 := by gcongr
  have b : (N.calls : ℝ) ^ 2 ≤ (2 ^ 128 + 2 ^ 100) ^ 2 := by gcongr
  unfold Budget.small
  linarith

lemma rest_le (c : N.Within x h p Z t) (ha : x.1.active ≤ 17) (α' : ℝ) : 1 / 2 ^ 219 +
    freshTerm (figures x.1 Z α' t) ⟨N.a, N.r, 2 ^ 18⟩ N.calls N.acts + N.a * (figures x.1 Z α' t).k ^ (figures x.1 Z α' t).h * t ≤
      (x.1.f * 0.5361 + 0.0001) / 2 ^ 97 := by
  obtain ⟨a, -⟩ := real_caps c
  obtain ⟨c1, c2⟩ := calls_le c
  have k0 := zero_le_one.trans one_le_k
  have act : (x.1.active : ℝ) ≤ 17 := by exact_mod_cast ha
  have k2 : signerFactor ≤ 2 := by rw [signerFactor, cutFactor, cut, smoothFactor]; norm_num
  have kh : signerFactor ^ x.1.active ≤ 1.0001 :=
    (pow_le_exp k0 k_le _).trans ((exp_le_exp.2 (show _ ≤ 0.00001 by linarith)).trans
      ((exp_le_cubic (by norm_num) (by norm_num)).trans (by norm_num)))
  have far : (2 : ℝ) ^ 700 ≤ 2 ^ 6000 := pow_le_pow_right₀ one_le_two (by norm_num)
  have fr : freshTerm (figures x.1 Z α' t) ⟨N.a, N.r, 2 ^ 18⟩ N.calls N.acts ≤ 1 / 2 ^ 400 := by
    rw [freshTerm, figures_k]
    generalize (2 : ℝ) ^ 6000 = F at far
    calc _ ≤ ((2 ^ 128 + 2 ^ 100 : ℝ) + 2 ^ 13 * (((2 ^ 18 : ℕ) : ℝ) + 2) * (2 ^ 80 + 2)) * 2 ^ 72 * 2 / 2 ^ 700 := by gcongr
      _ ≤ _ := by norm_num
  have f0 := x.1.f.cast_nonneg (α := ℝ)
  have t1 : t ≤ 1 / 2 ^ 350 + x.1.f * (0.536 / 2 ^ 169) := c.tail.2.trans (by gcongr; exact bits_169_9)
  have := c.tail.1
  have m : N.a * signerFactor ^ x.1.active * t ≤ 2 ^ 72 * 1.0001 * (1 / 2 ^ 350 + x.1.f * (0.536 / 2 ^ 169)) := by gcongr
  rw [figures_k, figures_h]
  linarith

lemma free_le (c : N.Within x h p Z t) (ha : x.1.active ≤ 17) (hh : h ≤ 17) (hf : 2 ≤ x.1.f) (ho : 2 ≤ x.2.order) {D : ℝ}
    (b : FreeOk x h p D) : N.freeAt x Z t ≤ D / 2 ^ 95 := by
  obtain ⟨b1, b⟩ := b
  have o : (2 : ℝ) ≤ x.2.order := by exact_mod_cast ho
  have f : (2 : ℝ) ≤ x.1.f := by exact_mod_cast hf
  have i0 := (inv_range (show (1 : ℝ) < x.2.order by linarith)).1
  have m := masks_le c (show (0 : ℝ) ≤ x.2.order by linarith)
  have m0 := masks_nonneg N x.1 (show (0 : ℝ) ≤ x.2.order by linarith)
  have r := rpow_le_rpow (rest_nonneg N x.1 Z 12000 (2 ^ 18) c.tail.1) (rest_le c ha 12000) i0
  set U := (x.1.f * 0.5361 + 0.0001 : ℝ) / 2 ^ 97 with hU
  have U0 : 0 < U := by positivity
  have hl : -97 * log 2 ≤ log U := by
    rw [le_log_iff_exp_le U0, ← bits_eq_exp, Glaze.Proof.bits_lit, hU]; gcongr; linarith
  have j : 0 ≤ 1 / (x.2.order : ℝ) := by positivity
  have e : exp (N.masks x.1 x.2.order) * U ^ (1 - 1 / (x.2.order : ℝ)) ≤ exp (maskCap x.1 h p x.2.order + 67.24 / x.2.order) * U := by
    rw [rpow_def_of_pos U0, ← exp_add]
    conv_rhs => rw [← exp_log U0, ← exp_add]
    rw [exp_le_exp, div_eq_mul_one_div 67.24]
    have g : -log U ≤ 67.24 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right g j]
  have c0 : 0 ≤ maskCap x.1 h p x.2.order + 67.24 / x.2.order := add_nonneg (m0.trans m) (by positivity)
  have g := mul_le_mul_of_nonneg_right (exp_le_cubic c0 b1) U0.le
  have := mul_le_mul_of_nonneg_left r (exp_pos (N.masks x.1 x.2.order)).le
  have s := small_le c hh
  refine (add_le_add s (this.trans (e.trans g))).trans ?_
  rw [hU]
  linarith
end Free

/-! ## The rows -/

/-- What is computed on a row with its loss `l`. -/
def Fact (x : Row × Printed) (l : ℕ) : Prop :=
  let h : ℝ := (x.1.T - x.1.f : ℕ); let p : ℝ := (min x.1.active (x.1.T - x.1.f) : ℕ)
  (LossOk x h p 192 (l / 1000) ∧ LossOk x h p 257 0.7 ∧ FreeOk x h p 10.55) ∧
  LossOk x x.1.T x.1.active 192 0.688 ∧ LossOk x x.1.T x.1.active 257 0.8 ∧ FreeOk x x.1.T x.1.active 18.37

theorem rowFacts : ∀ z ∈ lines.zip losses, Fact z.1 z.2 := by
  intro z hz
  simp only [lines, rows, losses, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Fact, LossOk, FreeOk, maskCap, kappaSum]

lemma sizes : ∀ x ∈ lines, x.1.T ≤ 17 ∧ x.1.active ≤ 17 ∧ 2 ≤ x.1.f ∧ 2 ≤ x.2.order ∧ x.2.order ≤ 2 ^ 12 := by decide
lemma losses_le : ∀ z ∈ lines.zip losses, z.2 ≤ 588 ∧ z.2 ≤ 10 * z.1.2.lost2 := by decide
lemma exists_loss {x : Row × Printed} (hx : x ∈ lines) : ∃ l, (x, l) ∈ lines.zip losses := by
  have e : (lines.zip losses).map Prod.fst = lines := List.map_fst_zip (by decide)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (e ▸ hx)
  exact ⟨z.2, hz⟩

lemma low_91_6 : 10.55 / 2 ^ 95 ≤ (2 : ℝ) ^ (-91.6 : ℝ) :=
  le_trans (by norm_num) (bits_low (c := 0.6597) 91 5 3 (by norm_num) (by norm_num) (by norm_num))
lemma low_90_8 : 18.37 / 2 ^ 95 ≤ (2 : ℝ) ^ (-90.8 : ℝ) := le_trans (by norm_num) Bound.Proof.low_90_8

variable {N : Budget} {x : Row × Printed} {h p : ℕ} {R Z t B y : ℝ}

lemma loss_at (hx : x ∈ lines) (c : N.Within x h p Z t) (b : LossOk x h p 192 B) (R1 : 1 ≤ R) (hy : 1 / 2 ^ 192 ≤ y) :
    N.carriedAt x R Z t y ≤ 2 ^ B * R * y := by
  obtain ⟨-, a, -, o, -⟩ := sizes x hx
  exact carried_le c a o b R1 (le_trans (by positivity) hy) (by linarith) ((Glaze.Proof.bits_lit 192).trans_le hy)

lemma none_at (hx : x ∈ lines) (c : N.Within x h p Z t) (b : LossOk x h p 257 B) (R1 : 1 ≤ R) :
    N.carriedAt x R Z t 0 ≤ R * 2 ^ (B - 257) := by
  obtain ⟨-, a, -, o, -⟩ := sizes x hx
  have e : (2 : ℝ) ^ (-257 : ℝ) = 1 / 2 ^ 257 := Glaze.Proof.bits_lit 257
  refine (carried_le c a o b R1 le_rfl (v := 2 ^ (-257 : ℝ)) (by rw [e]; norm_num) le_rfl).trans_eq ?_
  rw [sub_eq_add_neg, rpow_add two_pos]; ring

lemma parts_at (hx : x ∈ lines) (c : N.Within x h p Z t) (R1 : 1 ≤ R) (y0 : 0 ≤ y) :
    N.boundAt x R Z t y ≤ N.freeAt x Z t + N.carriedAt x R Z t y :=
  (twoParts N _ _ _ _ _ _ _ _ (by linarith) (by linarith [c.lack.1]) c.tail.1
    (by exact_mod_cast (sizes x hx).2.2.2.1) y0).2.2

theorem freePart : FreePart := by
  intro x hx N Z t c
  obtain ⟨l, hl⟩ := exists_loss hx
  obtain ⟨T, a, f, o, -⟩ := sizes x hx
  exact (free_le c a (by omega) f o (rowFacts _ hl).1.2.2).trans low_91_6

theorem rowLoss : RowLoss := ⟨by decide, fun z hz => ⟨(losses_le z hz).1, (losses_le z hz).2, fun _ _ _ _ _ c R1 hy =>
  loss_at (List.of_mem_zip hz).1 c (rowFacts z hz).1.1 R1 hy⟩⟩

theorem wholeBound : WholeBound := by
  refine fun x hx => ⟨(sizes x hx).2.2.2, fun N R Z t y c R1 hy => ?_⟩
  obtain ⟨l, hl⟩ := exists_loss hx
  obtain ⟨l1, -, g⟩ := rowLoss.2 _ hl
  have y0 : 0 ≤ y := le_trans (by positivity) hy
  have : (l : ℝ) ≤ 588 := by exact_mod_cast l1
  refine (parts_at hx c R1 y0).trans (add_le_add (freePart x hx N Z t c) ((g N R Z t y c R1 hy).trans ?_))
  gcongr
  · exact one_le_two
  · linarith

theorem noAdvantage : NoAdvantage := by
  intro x hx N R Z t c R1
  obtain ⟨l, hl⟩ := exists_loss hx
  refine (parts_at hx c R1 le_rfl).trans (add_le_add (freePart x hx N Z t c) ((none_at hx c (rowFacts _ hl).1.2.1 R1).trans_eq ?_))
  norm_num

theorem wideBound : WideBound := by
  intro x hx N R Z t c R1
  obtain ⟨l, hl⟩ := exists_loss hx
  obtain ⟨T, a, f, o, -⟩ := sizes x hx
  obtain ⟨-, b1, b2, b3⟩ := rowFacts _ hl
  have fr := (free_le c a T f o b3).trans low_90_8
  refine ⟨fr, fun y hy => loss_at hx c b1 R1 hy, (parts_at hx c R1 le_rfl).trans (add_le_add fr ((none_at hx c b2 R1).trans_eq ?_))⟩
  norm_num

/-! ## Forgery -/

theorem forgeryInNumbers_of (u : Unforgeable) : ForgeryInNumbers := by
  intro Γ C h some deal pass R Z t A N x hx hp hR hN hl ht B seen y
  have R1 : 1 ≤ R := by
    have a : (deal.toOuterMeasure {d | pass d}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
      exact (ENNReal.tsum_le_tsum fun d => Set.indicator_le_self _ _ d).trans_eq deal.tsum_coe)
    have b := ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})
    have R0 : 0 ≤ R := by
      by_contra n
      linarith [mul_nonpos_of_nonneg_of_nonpos b (not_le.1 n).le]
    linarith [mul_le_of_le_one_left R0 a]
  have y0 := (show 0 ≤ keyOnly seen B from ENNReal.toReal_nonneg).trans ((JointTest.Proof.ends _ B).1 seen)
  have hy : 1 / 2 ^ 192 ≤ y := le_max_right _ _
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have key {h' p : ℕ} (c : N.Within (Γ.row, x) h' p Z t) : forgery Γ C A ≤ N.boundAt (Γ.row, x) R Z t y :=
    (u Γ C h some deal pass R Z t x.order 12000 A N (2 ^ 18) hp hR hN (by exact_mod_cast o1) (by exact_mod_cast o2) (by norm_num)
      (by norm_num) (by norm_num) c.lack.1 c.tail.1 hl ht).trans (bound_mono N _ _ (by linarith) (by linarith [c.lack.1]) c.tail.1
        (by exact_mod_cast o1) (by norm_num) y0 (le_max_left _ _))
  refine ⟨fun c => (key c).trans ((wholeBound _ hx).2 N R Z t y c R1 hy), fun c => (key c).trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R Z t c R1
  exact (parts_at hx c R1 (le_trans (by positivity) hy)).trans (add_le_add b1 (b2 y hy))

/-- `KeyOnlyInNumbers` for the chance `φ`. -/
def KeyOnlyInNumbersAt (φ : Contents.Chance) : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t : ℝ)
  (A : Threshold.Adversary (scheme Γ) (Threshold.Forgery (types Γ))) (N : Budget) (x : Printed), (Γ.row, x) ∈ lines → Γ.Proper C h (given deal pass) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N (2 ^ 18)) ≤ y → 1 / 2 ^ 192 ≤ y →
  (N.OnLine (Γ.row, x) Z t → φ Γ C A ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * y) ∧
  (N.Wide (Γ.row, x) Z t → φ Γ C A ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * R * y)
theorem keyOnlyInNumbersAt_of {φ} (u : Contents.ToKeyOnlyAt φ) : KeyOnlyInNumbersAt φ := by
  intro Γ C h some deal pass R Z t A N x hx hp hR hN hl ht y y0 hy
  have R1 : 1 ≤ R := by
    have a : (deal.toOuterMeasure {d | pass d}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
      exact (ENNReal.tsum_le_tsum fun d => Set.indicator_le_self _ _ d).trans_eq deal.tsum_coe)
    have b := ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})
    have R0 : 0 ≤ R := by
      by_contra n
      linarith [mul_nonpos_of_nonneg_of_nonpos b (not_le.1 n).le]
    linarith [mul_le_of_le_one_left R0 a]
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have key {h' p : ℕ} (c : N.Within (Γ.row, x) h' p Z t) : φ Γ C A ≤ N.boundAt (Γ.row, x) R Z t y :=
    u Γ C h some deal pass R Z t x.order 12000 A N (2 ^ 18) hp hR hN (by exact_mod_cast o1) (by exact_mod_cast o2) (by norm_num)
      (by norm_num) (by norm_num) c.lack.1 c.tail.1 hl ht y y0
  refine ⟨fun c => (key c).trans ((wholeBound _ hx).2 N R Z t y c R1 hy), fun c => (key c).trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R Z t c R1
  exact (parts_at hx c R1 (le_trans (by positivity) hy)).trans (add_le_add b1 (b2 y hy))
theorem keyOnlyInNumbers_of (u : ToKeyOnly) : KeyOnlyInNumbers := keyOnlyInNumbersAt_of (φ := forgery) u

end Pingo.Game
