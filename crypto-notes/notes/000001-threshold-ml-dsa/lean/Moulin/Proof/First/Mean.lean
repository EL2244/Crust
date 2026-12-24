import Moulin.Proof.First.Mean.Base
open Common
noncomputable section
namespace Moulin.Base
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type}

theorem bind_congr_support {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p >>= f = p >>= f' :=
  ext_mean fun g => by rw [mean_bind', mean_bind']; exact mean_congr p fun a ha => by rw [h a ha]
theorem mem_support_bind' {p : PMF α} {f : α → PMF β} {b : β} :
    b ∈ (p >>= f).support ↔ ∃ a ∈ p.support, b ∈ (f a).support := PMF.mem_support_bind_iff _ _ _
theorem mem_support_pure' {a b : α} : b ∈ (pure a : PMF α).support ↔ b = a := PMF.mem_support_pure_iff _ _

theorem given_apply {μ : PMF α} {test : α → Prop} (h : ∃ x ∈ μ.support, test x) (a : α) :
    given μ test a = (if test a then μ a else 0) * (mean μ fun x => if test x then 1 else 0)⁻¹ := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [given, dif_pos ⟨x, hx', hx⟩, PMF.filter_apply]
  simp [mean, Set.indicator_apply]
theorem mem_support_given {μ : PMF α} {test : α → Prop} (h : ∃ x ∈ μ.support, test x) {a : α} :
    a ∈ (given μ test).support ↔ test a ∧ a ∈ μ.support := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [given, dif_pos ⟨x, hx', hx⟩]; exact PMF.mem_support_filter_iff _
theorem mean_given_mul (μ : PMF α) (test : α → Prop) (g : α → ℝ≥0∞) :
    (mean μ fun x => if test x then 1 else 0) * mean (given μ test) g = mean μ fun x => if test x then g x else 0 := by
  by_cases h : ∃ x ∈ μ.support, test x
  · have h0 : (mean μ fun x => if test x then 1 else 0) ≠ 0 := fun h0 => by
      obtain ⟨x, hx, hx'⟩ := h
      simpa [hx'] using (mean_eq_zero_iff _ _).1 h0 x hx
    have h1 : (mean μ fun x => if test x then 1 else 0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one μ fun x => by split_ifs <;> simp)
    generalize hm : (mean μ fun x => if test x then 1 else 0) = m at h0 h1
    rw [mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [given_apply h, hm]
    split_ifs
    · rw [mul_comm (μ a), ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
    · simp
  · have : ∀ x ∈ μ.support, ¬ test x := fun x hx ht => h ⟨x, hx, ht⟩
    rw [(mean_eq_zero_iff _ _).2 fun x hx => if_neg (this x hx), (mean_eq_zero_iff _ _).2 fun x hx => if_neg (this x hx),
      zero_mul]
theorem mean_split (μ : PMF α) (f : α → β) (g : β → α → ℝ≥0∞) :
    mean μ (fun r => g (f r) r) = mean (μ.map f) fun y => mean (given μ (f · = y)) (g y) := by
  have (y : β) : μ.map f y = mean μ fun x => if f x = y then 1 else 0 := by rw [← mean_point, mean_map]
  conv_rhs => rw [mean]
  simp only [this, mean_given_mul]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a) fun y hy => by simp [Ne.symm hy]]; simp

end Moulin.Base
