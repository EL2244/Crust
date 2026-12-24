import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG
namespace VgwinP

lemma per_mul {q : ℤ → ℝ} {t : ℕ} (h : ∀ a, q (a + t) = q a) : ∀ (k : ℤ) (a : ℤ), q (a + k * t) = q a := by
  intro k
  induction k using Int.induction_on with
  | zero => intro a; simp
  | succ k ih => intro a; rw [show a + ((k : ℤ) + 1) * t = (a + k * t) + t by ring, h, ih]
  | pred k ih =>
    intro a
    have := h (a + (-(k : ℤ) - 1) * t)
    rw [show a + (-(k : ℤ) - 1) * t + t = a + (-(k : ℤ)) * t by ring, ih] at this
    exact this.symm

lemma per_emod {q : ℤ → ℝ} {t : ℕ} (h : ∀ a, q (a + t) = q a) (x s : ℤ) :
    q (x % t - s) = q (x - s) := by
  have e : x % (t : ℤ) - s = (x - s) + (-(x / (t : ℤ))) * t := by
    have := Int.emod_def x (t : ℤ)
    rw [this]; ring
  rw [e, per_mul h]

lemma sum_shift {q : ℤ → ℝ} {t : ℕ} (h : ∀ a, q (a + t) = q a) (c : ℤ) :
    ∑ l ∈ range t, q (l + c) = ∑ l ∈ range t, q l := by
  have step : ∀ c : ℤ, ∑ l ∈ range t, q (l + (c + 1)) = ∑ l ∈ range t, q (l + c) := by
    intro c
    have a1 := Finset.sum_range_succ' (fun l => q ((l : ℤ) + c)) t
    have a2 := Finset.sum_range_succ (fun l => q ((l : ℤ) + c)) t
    have e1 : ∀ l : ℕ, q (((l + 1 : ℕ) : ℤ) + c) = q ((l : ℤ) + (c + 1)) := fun l => by
      push_cast; ring_nf
    simp only [e1] at a1
    have e2 : q (((t : ℕ) : ℤ) + c) = q (((0 : ℕ) : ℤ) + c) := by
      rw [show ((t : ℕ) : ℤ) + c = c + t by ring, h]; simp
    linarith
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at this
    exact this.symm

lemma sum_fin_shift {q : ℤ → ℝ} {t : ℕ} (h : ∀ a, q (a + t) = q a) (c : ℤ) :
    ∑ l : Fin t, q ((l : ℤ) + c) = ∑ l : Fin t, q (l : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => q ((l : ℤ) + c)),
    Fin.sum_univ_eq_sum_range (fun l => q (l : ℤ))]
  have := sum_shift h c
  simpa using this

lemma gap_sum {u lo sg : ℝ} (hu : 0 < u) (hsg : 0 < sg) :
    ∀ (T : Finset ℤ), (∀ a ∈ T, lo ≤ a) → (∀ a ∈ T, ∀ b ∈ T, a ≠ b → sg ≤ |(a : ℝ) - b|) →
      ∑ a ∈ T, Real.exp (-(u * a)) ≤ Real.exp (-(u * lo)) / (1 - Real.exp (-(u * sg))) := by
  have hr : Real.exp (-(u * sg)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hr0 := Real.exp_pos (-(u * sg))
  intro T
  induction T using Finset.strongInduction generalizing lo with
  | H T ih =>
    intro hlo hgap
    rcases T.eq_empty_or_nonempty with h | hne
    · subst h; simp; positivity
    · set m := T.min' hne with hm
      have hmT : m ∈ T := T.min'_mem hne
      have hT' : T.erase m ⊂ T := Finset.erase_ssubset hmT
      have hlo' : ∀ a ∈ T.erase m, (m : ℝ) + sg ≤ a := fun a ha => by
        have ham : a ≠ m := Finset.ne_of_mem_erase ha
        have haT := Finset.mem_of_mem_erase ha
        have hle : m ≤ a := T.min'_le a haT
        have hg := hgap a haT m hmT ham
        have : (m : ℝ) ≤ a := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith)] at hg
        linarith
      have i1 := ih (T.erase m) hT' (lo := (m : ℝ) + sg) hlo'
        (fun a ha b hb hab => hgap a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
      rw [← Finset.add_sum_erase T _ hmT]
      have hm0 : lo ≤ (m : ℝ) := hlo m hmT
      have e1 : Real.exp (-(u * m)) ≤ Real.exp (-(u * lo)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 : Real.exp (-(u * ((m : ℝ) + sg))) = Real.exp (-(u * m)) * Real.exp (-(u * sg)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e2] at i1
      have key : Real.exp (-(u * m)) + Real.exp (-(u * m)) * Real.exp (-(u * sg)) /
          (1 - Real.exp (-(u * sg))) = Real.exp (-(u * m)) / (1 - Real.exp (-(u * sg))) := by
        have hd : (1 - Real.exp (-(u * sg))) ≠ 0 := by linarith
        rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
        ring
      have e3 : Real.exp (-(u * m)) / (1 - Real.exp (-(u * sg))) ≤
          Real.exp (-(u * lo)) / (1 - Real.exp (-(u * sg))) :=
        div_le_div_of_nonneg_right e1 (by linarith)
      linarith

end VgwinP
end Mldsa.LawG.VG
