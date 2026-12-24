import Ogive.Proof.Pairs.BooksBase
import Common.Tools.Mean
/-! # Books for two pairs: the mass of a digest -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {A : Mat} {s : Pair}
set_option exponentiation.threshold 600

theorem take_mass (c : Bytes) : (unif Out).map (take 64) c ≤ 1 / 2 ^ 512 := by
  have := mean_take_set 64 (by decide) {c} 1 (by simp)
  refine le_trans (le_of_eq ?_) (this.trans_eq (by norm_num))
  rw [PMF.map_apply, mean]
  refine tsum_congr fun e => ?_
  by_cases h : take 64 e = c
  · rw [if_pos h.symm, ind_pos (by exact h), mul_one]
  · rw [if_neg (Ne.symm h), ind_neg (by exact h), mul_zero]
theorem commit_fst : (commitLaw Γ).map Prod.fst = unif Hash := by
  show PMF.map _ (PMF.bind _ _) = _
  rw [PMF.map_bind]
  refine (congrArg _ (funext fun h => ?_)).trans (PMF.bind_pure _)
  show PMF.map _ (PMF.bind _ _) = _
  rw [PMF.map_bind]
  refine (congrArg _ (funext fun y => PMF.pure_map _ _)).trans (PMF.bind_const _ (PMF.pure h))
theorem peak_hash : Terms.peak (𝒯 := terms slots Γ A s) (unif Hash) (fun x => some (.inr x)) ≤ 1 / 2 ^ 512 :=
  (Terms.peak_unif (𝒯 := terms slots Γ A s) Sum.inr Sum.inr_injective fun _ => rfl).trans_eq (Terms.inv_card_bits 512)
theorem peak_commit : Terms.peak (𝒯 := terms slots Γ A s) (commitLaw Γ) (fun x => some (.inr x.1)) ≤ 1 / 2 ^ 512 :=
  Terms.peak_le_of_map (𝒯 := terms slots Γ A s) Prod.fst Sum.inr Sum.inr_injective (fun _ => rfl) fun c => by
    rw [commit_fst, PMF.uniformOfFintype_apply, Terms.inv_card_bits]
theorem peaks : Peaks slots Γ A s := by
  refine ⟨fun z => ?_, fun h => ?_⟩
  · rcases z with y | x | x
    · exact Terms.peak_le_of_map (𝒯 := terms slots Γ A s) (take 64) Sum.inl Sum.inl_injective (fun _ => rfl) take_mass
    · cases x
      case pool | token | content | list | opened | begin | chain => exact peak_hash
      case commit => exact peak_commit
      all_goals exact (Terms.peak_none fun _ => rfl).trans_le zero_le
    · exact (Terms.peak_none fun _ => rfl).trans_le zero_le
  · cases h
    case tok | ch => exact peak_hash
    case com => exact peak_commit
    all_goals exact (Terms.peak_none fun _ => rfl).trans_le zero_le
end Ogive.Pairs.Sym.Ledger
