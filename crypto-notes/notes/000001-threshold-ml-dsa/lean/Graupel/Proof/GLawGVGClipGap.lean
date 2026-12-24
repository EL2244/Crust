import Mathlib

open Finset

namespace Mldsa.LawG.VG.VgclipP

variable {α : Type} [DecidableEq α]

theorem sep_sum (a : α → ℤ) (lo : ℤ) (sg : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ (n : ℕ) (T : Finset α), T.card = n → (∀ x ∈ T, lo ≤ a x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (sg : ℤ) ≤ |a x - a y|) →
      (∑ x ∈ T, Real.exp (-(u * a x)) ≤ ∑ i ∈ range n, Real.exp (-(u * (lo + i * sg)))) ∧
      (T.Nonempty → ∃ x0 ∈ T, (∀ y ∈ T, a y ≤ a x0) ∧ lo + ((n : ℤ) - 1) * sg ≤ a x0) := by
  intro n
  induction n with
  | zero =>
    intro T hT _ _
    rw [card_eq_zero] at hT
    subst hT
    simp
  | succ n ih =>
    intro T hT hlo hgap
    have hne : T.Nonempty := card_pos.1 (by omega)
    obtain ⟨x0, hx0, hmax⟩ := T.exists_max_image a hne
    set T' := T.erase x0 with hT'
    have hc : T'.card = n := by rw [card_erase_of_mem hx0]; omega
    obtain ⟨h1, h2⟩ := ih T' hc (fun x hx => hlo x (mem_of_mem_erase hx))
      (fun x hx y hy hxy => hgap x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
    have key : lo + (((n + 1 : ℕ) : ℤ) - 1) * sg ≤ a x0 := by
      rcases T'.eq_empty_or_nonempty with he | he
      · have : n = 0 := by rw [← hc, he, card_empty]
        subst this
        simpa using hlo x0 hx0
      · obtain ⟨y0, hy0, -, hy0l⟩ := h2 he
        have hyT := mem_of_mem_erase hy0
        have hne' : y0 ≠ x0 := ne_of_mem_erase hy0
        have hg := hgap y0 hyT x0 hx0 hne'
        have hle := hmax y0 hyT
        have : a y0 - a x0 ≤ -(sg : ℤ) := by
          rw [abs_of_nonpos (by linarith)] at hg
          linarith
        push_cast at hy0l ⊢
        linarith
    refine ⟨?_, fun _ => ⟨x0, hx0, hmax, key⟩⟩
    rw [← add_sum_erase T _ hx0, sum_range_succ, add_comm]
    refine add_le_add h1 (Real.exp_le_exp.2 ?_)
    have : ((lo : ℝ) + (n : ℝ) * sg) ≤ a x0 := by
      have := key; push_cast at this; exact_mod_cast (by linarith : (lo : ℤ) + n * sg ≤ a x0)
    nlinarith

theorem geom_exp (lo : ℤ) (sg : ℕ) {u : ℝ} (hr : Real.exp (-(u * sg)) < 1) (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-(u * (lo + i * sg))) =
      Real.exp (-(u * lo)) * (1 - Real.exp (-(u * sg)) ^ n) / (1 - Real.exp (-(u * sg))) := by
  have h1 : 1 - Real.exp (-(u * sg)) ≠ 0 := by linarith
  rw [eq_div_iff h1]
  have : ∀ i : ℕ, Real.exp (-(u * (lo + i * sg))) = Real.exp (-(u * lo)) * Real.exp (-(u * sg)) ^ i :=
    fun i => by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp only [this, ← mul_sum]
  rw [mul_assoc, geom_sum_mul_neg]

theorem sep_bound (a : α → ℤ) (lo X : ℤ) (sg : ℕ) {u : ℝ} (hu : 0 < u) (hsg : 0 < sg)
    (T : Finset α) (hT : T.Nonempty) (hlo : ∀ x ∈ T, lo ≤ a x) (hX : ∀ x ∈ T, a x < X)
    (hgap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (sg : ℤ) ≤ |a x - a y|) :
    ∑ x ∈ T, Real.exp (-(u * a x)) ≤
      Real.exp (-(u * lo)) * (1 - Real.exp (-(u * (X - lo + sg)))) / (1 - Real.exp (-(u * sg))) := by
  obtain ⟨h1, h2⟩ := sep_sum a lo sg hu.le T.card T rfl hlo hgap
  obtain ⟨x0, hx0, -, hl⟩ := h2 hT
  have hr : Real.exp (-(u * sg)) < 1 := Real.exp_lt_one_iff.2 (by
    have : (0 : ℝ) < sg := by exact_mod_cast hsg
    nlinarith)
  rw [geom_exp lo sg hr] at h1
  refine h1.trans ?_
  have hd : 0 < 1 - Real.exp (-(u * sg)) := by linarith
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hd.le
  have hn : (T.card : ℤ) * sg < X - lo + sg := by have := hX x0 hx0; linarith
  have hn' : ((T.card : ℝ) * sg) < X - lo + sg := by exact_mod_cast hn
  rw [← Real.exp_nat_mul]
  have : Real.exp (-(u * (X - lo + sg))) ≤ Real.exp (T.card * -(u * sg)) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith

end Mldsa.LawG.VG.VgclipP
