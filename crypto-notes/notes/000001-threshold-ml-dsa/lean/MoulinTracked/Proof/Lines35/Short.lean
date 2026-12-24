import MoulinTracked.Proof.Lines35.Full
import MoulinTracked.Proof.Lines35.ZeroLow

open MeasureTheory Finset

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

noncomputable def short (π : Fin 51) : Fn :=
  if π.val < 49 then low (π + 4) else if π.val = 49 then fun _ => base52 else rem

lemma rem_fun : rem = fun A y => high A y + above52 y := funext fun A => funext fun y => rem_eq A y

lemma short_tame (π : Fin 51) (A : Signs) : Tame (short π A) := by
  unfold short
  split_ifs
  exacts [tame_low _ A, tame_base52, by rw [rem_fun]; exact (tame_high A).add tame_above52]

lemma short_sum (A : Signs) (y : Fin H → ℝ) : F A y = 1 + ∑ π, short π A y := by
  have e : ∑ π, short π A y =
      ∑ i ∈ range 51, (if i < 49 then low (i + 4) A y else if i = 49 then base52 y else rem A y) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun π _ => ?_
    unfold short
    split_ifs <;> rfl
  have e1 : ∑ L ∈ Icc 4 52, low L A y = ∑ i ∈ range 49, low (i + 4) A y := by
    rw [range_eq_Ico, sum_Ico_add' (fun L => low L A y) 0 49 4]; rfl
  have e3 : ∀ f : ℕ → ℝ, ∑ i ∈ range 51, f i = ∑ i ∈ range 49, f i + f 49 + f 50 := fun f => by
    rw [sum_range_succ f 50, sum_range_succ f 49]
  rw [e, e3, sum_congr (s₂ := range 49) rfl (g := fun i => low (i + 4) A y) fun i hi => if_pos (mem_range.1 hi)]
  simp only [rem_eq, high, above52, e1]
  norm_num
  ring

lemma NormLt.mono {G : Fn} {p : ℕ} {a b : ℚ} (h : NormLt G p a) (ha : 0 ≤ a) (hab : a ≤ b) : NormLt G p b :=
  h.trans_le (pow_le_pow_left₀ (by exact_mod_cast ha) (by exact_mod_cast hab) p)

lemma zero_le {K : ℕ} (hK : K ∈ T2) : ∫ y, zeroCol K y ^ 2 ∂(γ (Fin H)) ≤ ((Zero.zN K ^ 2 : ℚ) : ℝ) := by
  have c := Zero.zero_col (T2_eq ▸ hK)
  unfold NormLt at c
  rw [moment_const] at c
  push_cast
  exact c.le

end MoulinTracked.Proof.Lines35
