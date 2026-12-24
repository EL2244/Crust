import RimeCapped.Keygen.Witness.Claims
import Common.Tools.GaussVec
import RimeCapped.Witness.Samplers
/-! # A sampler on strings is not exact -/
noncomputable section
namespace RimeCapped.Keygen.Wit
open Classical Finset Function Common
variable {ρ : Row} {κ : Choice} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}

theorem fin_supp (h : Premises S W D) : D.laws.piece.support.Finite := by
  have f : D.piece.support.Finite := by
    rw [← h.piece]
    exact (Set.finite_range S.piece).subset fun o ho => by
      obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact ⟨x, e⟩
  refine ((f.subset (support_given_subset (test := (·.isSome)))).image (·.getD default)).subset fun x hx => ?_
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact ⟨o, ho, e⟩
theorem full_supp (g : ¬ ρ.stock) (a : ρ.σ1 ≠ 0) (b : ρ.σ2 ≠ 0) (x : Pair) : x ∈ ρ.piece.support := by
  rw [PMF.mem_support_iff, Row.piece, if_neg g, Gauss.gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (Gauss.gauss_pos (mul_ne_zero (by norm_num) a) _ _).ne')
    (prod_ne_zero_iff.2 fun i _ => (Gauss.gauss_pos (mul_ne_zero (by norm_num) b) _ _).ne')
theorem clash : Clash := fun ρ κ S W D g a b z n h => by
  have r : renyi (2 ^ 14) D.laws.piece ρ.piece ≤ 1 := by simpa [z] using n.piece.2
  have e := event_rpow_le_renyi (a := 2 ^ 14) (by norm_num) (r.trans_lt ENNReal.one_lt_top).ne D.laws.piece.support
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 subset_rfl, ENNReal.one_rpow] at e
  have lt : ρ.piece.toOuterMeasure D.laws.piece.support < 1 := by
    refine lt_of_le_of_ne ((ρ.piece.toOuterMeasure.mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))) fun q => ?_
    have sub := (PMF.toOuterMeasure_apply_eq_one_iff _ _).1 q
    have : Infinite Pair := Infinite.of_injective (fun n : ℤ => ((fun _ => n, 0) : Pair)) fun a b e => congrFun (congrArg Prod.fst e) 0
    exact Set.infinite_univ ((fin_supp h).subset fun x _ => sub (full_supp g a b x))
  have := e.trans (mul_le_mul' r le_rfl)
  rw [one_mul] at this
  exact absurd this (not_le.2 (ENNReal.rpow_lt_one lt (by norm_num)))
end RimeCapped.Keygen.Wit
