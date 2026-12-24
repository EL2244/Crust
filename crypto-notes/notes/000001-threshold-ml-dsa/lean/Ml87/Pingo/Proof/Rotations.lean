import Ml87.Pingo.Statement.Design
import Ml87.Pingo.Proof.Rows
import Ml87.Pingo.Proof.Base.Scores.Rotations
/-! # The mean lack and the tail on the rows, from the lemma on rotations -/
noncomputable section
namespace Ml87.Pingo.Proof
open MeasureTheory Finset Classical _root_.Pingo JointTest Coin Scores Scores.Proof
open Common
open _root_.Pingo.Relation (dev)
open scoped ENNReal

theorem le_worst' {Γ : Family} {C : Finset (Party Γ)} (fa : Γ.row.f + 1 ≤ Γ.row.active) (hC : #C ≤ Γ.row.f) (A : Team Γ) :
    lackMean ↥(A.1 ∩ C) Γ.row (honest C A) ≤ worst Γ.row lackMean ∧ tailMean ↥(A.1 ∩ C) Γ.row (honest C A) ≤ worst Γ.row tailMean := by
  have n : #(A.1 ∩ C) ≤ Γ.row.f := (card_le_card inter_subset_right).trans hC
  have s := card_sdiff_add_card_inter A.1 C
  rw [A.2] at s
  have e1 : honest C A = honestTotal (Fin (Γ.row.active - #(A.1 ∩ C))) (dev Γ.row) :=
    sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  have e2 : tops ↥(A.1 ∩ C) Γ.row = tops (Fin #(A.1 ∩ C)) Γ.row := sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin])
  have e3 : bottoms ↥(A.1 ∩ C) Γ.row = bottoms (Fin #(A.1 ∩ C)) Γ.row :=
    sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin])
  have m : #(A.1 ∩ C) ∈ range (min Γ.row.f (Γ.row.active - 1) + 1) := mem_range.2 (by omega)
  rw [lackMean, tailMean, e1, e2, e3]
  exact ⟨le_sup (f := fun k => lackMean (Fin k) Γ.row (honestTotal (Fin (Γ.row.active - k)) (dev Γ.row))) m,
    le_sup (f := fun k => tailMean (Fin k) Γ.row (honestTotal (Fin (Γ.row.active - k)) (dev Γ.row))) m⟩

theorem fromRotations : FromRotations := by
  intro Γ C hr hC R
  have tu := tuned hr
  have fa := (sized hr).active.1
  have f8 : Γ.row.f ≤ 8 := by have := (sized hr).corrupt; omega
  have wt : worst Γ.row lackMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => (lackMean_ne_top tu _ _).lt_top).ne
  have ep := Coin.Proof.eps_pos
  have k0 : (0 : ℝ) ≤ 1 + 2 ^ (-21.5 : ℝ) := by positivity
  have n : ∀ A : Team Γ, #(A.1 ∩ C) ≤ Γ.row.f := fun A => (card_le_card inter_subset_right).trans hC
  have fac : ∀ A : Team Γ, ENNReal.ofReal (1 + eps) * .ofReal (1 + 2 ^ (-21.5 : ℝ)) ^ #(A.1 ∩ C) ≤ .ofReal (1 + 1 / 10 ^ 5) :=
    fun A => by
      rw [← ENNReal.ofReal_pow k0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (factor_le (by have := n A; omega))
  constructor <;> intro A e c _
  · have b : ∀ ω, Open C A e ω c → ∑' v, lackAt C A e ω c v ≤ .ofReal (1 + eps) * Γ.row.deltaPlus (honest C A) (top C A e ω c) +
        .ofReal (1 + eps) * Γ.row.deltaMinus (honest C A) (bottom C A e ω c) := fun ω o => by
      simp only [lackAt, if_pos o, ← mul_add]; exact lack_le _ _ le_rfl le_rfl
    have z : ∀ ω, ¬ Open C A e ω c → ∑' v, lackAt C A e ω c v = 0 := fun ω o => by simp only [lackAt, if_neg o, tsum_zero]
    refine (mean_le_free tu R (K := .ofReal ((1 + eps) * (Real.exp 33 + 1)))
      (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.1 h) _) (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.2 h) _)
      z b fun ω => ?_).trans ?_
    · by_cases o : Open C A e ω c
      swap; · rw [z ω o]; exact zero_le
      refine (b ω o).trans ?_
      rw [← mul_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, ENNReal.ofReal_one]
      refine mul_le_mul_right (add_le_add (deltaPlus_le _ _ _ ((top_le tu R o).trans ?_)) (deltaMinus_le _ _ _)) _
      have : (#(A.1 ∩ C) : ℝ) ≤ 8 := by exact_mod_cast (n A).trans f8
      linarith
    · rw [mean_mul, mean_mul, ← mul_add, ← mul_assoc, mul_comm _ (ENNReal.ofReal (1 + eps)), rowZ,
        show ∀ a b : ℝ, 1 + a + b - 1 = a + b from fun a b => by ring, ofReal_split wt (by positivity)]
      refine add_le_add (mul_le_mul' (fac A) (le_worst' fa hC A).1) ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (exception_le ((n A).trans f8))
  · have d := delta_pos
    refine (mean_le_free tu R (K := 1) (F := fun m => mean (honest C A) fun n => ind (7.3 < (n + m : ℤ) * delta))
      (G := fun m => mean (honest C A) fun n => ind ((n + m : ℤ) * delta < -7.3))
      (fun a b h => mean_ind_mono _ fun n _ l => l.trans_le (by gcongr))
      (fun a b h => mean_ind_mono _ fun n _ l => lt_of_le_of_lt (by gcongr) l)
      (fun ω o => (mean_ind_eq_zero _ _).2 fun _ _ h => o h.1) (fun ω o => ?_) fun ω => mean_ind_le_one _ _).trans ?_
    · refine (mean_ind_mono _ fun n _ h => ?_).trans (mean_ind_or_le _ _ _)
      have le : bottom C A e ω c ≤ top C A e ω c := sum_le_sum fun j hj =>
        csInf_le_csSup (o j hj) (provable_finite j).bddBelow (provable_finite j).bddAbove
      have le' : ((n + bottom C A e ω c : ℤ) : ℝ) * delta ≤ (n + top C A e ω c : ℤ) * delta := by gcongr
      by_contra no
      push Not at no
      refine h.2 ⟨?_, ?_⟩ <;> rw [Int.cast_abs, ← abs_of_pos d, ← abs_mul, abs_le] <;> constructor <;> linarith [no.1, no.2]
    · have fin : worst Γ.row tailMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => (ENNReal.add_ne_top.2
        ⟨mean_ne_top _ fun _ => mean_ind_le_one _ _, mean_ne_top _ fun _ => mean_ind_le_one _ _⟩).lt_top).ne
      rw [rowTail, ofReal_split fin (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_one]
      refine add_le_add (mul_le_mul' (le_trans (le_mul_of_one_le_left' ?_) (fac A)) (le_worst' fa hC A).2)
        (mul_le_mul_left (Nat.cast_le.2 (n A)) _)
      exact ENNReal.one_le_ofReal.2 (by linarith)

end Ml87.Pingo.Proof
