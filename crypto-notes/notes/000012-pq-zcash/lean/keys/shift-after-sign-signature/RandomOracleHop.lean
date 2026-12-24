import LeftoverHashLemmas

/-! The acceptance rate of the signing loop under a fixed random oracle stays near its mean. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking

variable {I C M : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype M]

/-- reprogramming one point of a uniform function with a fresh uniform value changes nothing -/
theorem resample (i : I) (F : (I → C) → ℝ) :
    ∑ H, unif (I → C) H * F H = ∑ H, unif (I → C) H * ∑ c, unif C c * F (update H i c) := by
  have inv : Involutive (fun z : (I → C) × C => (update z.1 i z.2, z.1 i)) := fun z => by simp
  have h := Equiv.sum_comp inv.toPerm (fun z : (I → C) × C => F z.1)
  simp only [Involutive.coe_toPerm, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at h
  have hN : (Fintype.card C : ℝ) ≠ 0 := by positivity
  simp only [unif, ← mul_sum, h]; field_simp

theorem avg_abs_le (w F G : M → ℝ) (e : ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x ≤ 1) (he : 0 ≤ e)
    (h : ∀ x, |F x - G x| ≤ e) : |∑ x, w x * F x - ∑ x, w x * G x| ≤ e := by
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ x, w x * e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]; exact mul_le_mul_of_nonneg_left (h x) (hw x))
    _ ≤ e := by rw [← sum_mul]; nlinarith

theorem tv_rescale (a : M → ℝ) (β : ℝ) (ha : ∀ x, 0 ≤ a x) (hb : 0 < β) :
    tv (fun x => a x / ∑ x, a x) (fun x => a x / β) ≤ (1 / 2) * (|∑ x, a x - β| / β) := by
  set α := ∑ x, a x with hα
  have hα0 : 0 ≤ α := sum_nonneg fun x _ => ha x
  unfold tv; gcongr
  rcases hα0.eq_or_lt with h | h
  · have : ∀ x, a x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg fun x _ => ha x).mp h.symm x (mem_univ _)
    simp [this]; positivity
  · have : ∀ x, |a x / α - a x / β| = a x * (|α - β| / (α * β)) := fun x => by
      have : a x / α - a x / β = a x * ((β - α) / (α * β)) := by field_simp
      rw [this, abs_mul, abs_div, abs_of_nonneg (ha x), abs_of_pos (mul_pos h hb), abs_sub_comm]
    simp only [this, ← sum_mul, ← hα]
    apply le_of_eq; field_simp

/-- collision probability of a(y), y ~ D -/
def colp (a : M → I) (D : M → ℝ) : ℝ := ∑ y, ∑ y', D y * D y' * ind (a y) (a y')

variable (a : M → I) (D : M → ℝ) (acc : M → C → ℝ)

/-- acceptance probability of one trial for the fixed oracle H, and its mean -/
def pH (H : I → C) : ℝ := ∑ y, D y * acc y (H (a y))
noncomputable def pbar : ℝ := ∑ y, D y * ∑ c, unif C c * acc y c

theorem var_pH (hD : ∀ y, 0 ≤ D y) (h0 : ∀ y c, 0 ≤ acc y c) (h1 : ∀ y c, acc y c ≤ 1) :
    ∑ H, unif (I → C) H * (pH a D acc H - pbar D acc) ^ 2 ≤ colp a D := by
  have hC : IsLaw (unif C) := unif_isLaw
  have hH : IsLaw (unif (I → C)) := unif_isLaw
  set b : M → C → ℝ := fun y c => acc y c - ∑ c, unif C c * acc y c with hb
  have bz : ∀ y, ∑ c, unif C c * b y c = 0 := fun y => by
    simp only [hb, mul_sub, sum_sub_distrib, ← sum_mul, hC.sum]; ring
  have b1 : ∀ y c, |b y c| ≤ 1 := fun y c => by
    have l : 0 ≤ ∑ c, unif C c * acc y c := sum_nonneg fun c _ => mul_nonneg (hC.nonneg _) (h0 _ _)
    have u : ∑ c, unif C c * acc y c ≤ ∑ c, unif C c :=
      sum_le_sum fun c _ => mul_le_of_le_one_right (hC.nonneg _) (h1 _ _)
    rw [hC.sum] at u
    rw [abs_le]; simp only [hb]; constructor <;> linarith [h0 y c, h1 y c]
  have e : ∀ H, unif (I → C) H * (pH a D acc H - pbar D acc) ^ 2
      = ∑ y, ∑ y', D y * D y' * (unif (I → C) H * (b y (H (a y)) * b y' (H (a y')))) := fun H => by
    have : pH a D acc H - pbar D acc = ∑ y, D y * b y (H (a y)) := by
      simp only [pH, pbar, hb, mul_sub, sum_sub_distrib]
    rw [this, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y' _ => by ring
  simp only [e]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y' _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hD _) (hD _))
  unfold ind; split_ifs with h
  · rw [← hH.sum]
    refine sum_le_sum fun H _ => mul_le_of_le_one_right (hH.nonneg _) ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_one₀ (b1 _ _) (abs_nonneg _) (b1 _ _)
  · rw [resample (a y)]
    simp only [update_self, update_of_ne (Ne.symm h), ← mul_assoc, ← sum_mul, bz]
    simp

end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.resample
#print axioms ListRejectionSig.ListSignerMasking.var_pH
