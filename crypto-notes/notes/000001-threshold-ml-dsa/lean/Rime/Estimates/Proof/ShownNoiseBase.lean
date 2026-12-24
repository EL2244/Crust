import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Tools.PrimLaw
noncomputable section
namespace Rime.Estimates.Shown
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {α β ι : Type}
theorem le_given {p : PMF α} {E : α → Prop} {x : α} (hx : E x) : p x ≤ given p E x := by
  unfold given
  split_ifs with h
  · rw [PMF.filter_apply, Set.indicator_of_mem (show x ∈ {x | E x} from hx)]
    refine le_mul_of_one_le_right' (ENNReal.one_le_inv.2 ?_)
    exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a).trans_eq p.tsum_coe
  · exact le_rfl
theorem noise_le (v : ℕ × ℕ) (ψ : Pair → ℝ≥0∞) :
    avg (unif Strings) (fun b => (noiseOf v b).elim 0 ψ) ≤ avg (sampLaw (v.1, 1) (v.2, 1)) ψ := by
  have e : avg (unif Strings) (fun b => (noiseOf v b).elim 0 ψ) ≤
      avg ((unif Strings).map (gaussianSample (v.1, 1) (v.2, 1))) fun o => o.elim 0 ψ := by
    rw [Hyb.avg_map]
    exact le_rfl
  refine e.trans ?_
  generalize hp : (unif Strings).map (gaussianSample (v.1, 1) (v.2, 1)) = p
  rw [sampLaw, hp, Hyb.avg_map]
  refine ENNReal.tsum_le_tsum fun o => ?_
  cases o with
  | none => simp
  | some x => exact mul_le_mul' (le_given rfl) le_rfl
theorem cells_le [Fintype ι] [Fintype β] [Nonempty β] {d : DecidableEq ι} (z₀ : α) (L : ℕ) (e : Fin L → ι) (he : Injective e)
    (f : Fin L → β → Option α) (μ : Fin L → PMF α) (one : ∀ k ψ, avg (unif β) (fun b => (f k b).elim 0 ψ) ≤ avg (μ k) ψ)
    (G : (Fin L → α) → (ι → β) → ℝ≥0∞) (off : ∀ z X k b, G z (update X (e k) b) = G z X) :
    avg (unif (ι → β)) (fun X => if ∀ k, (f k (X (e k))).isSome then G (fun k => (f k (X (e k))).getD z₀) X else 0) ≤
      avg (each L μ) fun z => avg (unif (ι → β)) (G z) := by
  induction L with
  | zero =>
    refine le_of_eq (.trans (congrArg _ (funext fun X => ?_)) (avg_pure Fin.elim0 fun z => avg (unif (ι → β)) (G z)).symm)
    rw [if_pos fun k => k.elim0]; exact congrArg (G · X) (funext fun k => k.elim0)
  | succ L ih =>
    let ψ (X : ι → β) (a : α) : ℝ≥0∞ := if ∀ k : Fin L, (f k.succ (X (e k.succ))).isSome then
      G (Fin.cons a fun k => (f k.succ (X (e k.succ))).getD z₀) X else 0
    have ne (k : Fin L) : e k.succ ≠ e 0 := fun h => Fin.succ_ne_zero k (he h)
    rw [← Hyb.avg_update (d := d) (e 0), Hyb.avg_comm]
    refine (Hyb.avg_mono _ fun X => le_trans (le_of_eq (congrArg _ (funext fun b => ?_))) (one 0 (ψ X))).trans ?_
    · simp only [Fin.forall_fin_succ, update_self, update_of_ne (ne _), off, ψ]
      cases h : f 0 b with
      | none => simp
      | some a =>
        simp only [Option.isSome_some, true_and, Option.elim_some]
        refine if_congr Iff.rfl (congrArg (G · X) (funext fun k => ?_)) rfl
        cases k using Fin.cases with
        | zero => simp [h]
        | succ k => simp [update_of_ne (ne k)]
    · rw [Hyb.avg_comm]
      refine le_of_le_of_eq (Hyb.avg_mono _ fun a => ih (fun k => e k.succ) (fun _ _ h => Fin.succ_injective _ (he h))
        (fun k => f k.succ) (fun k => μ k.succ) (fun k => one k.succ) (fun z => G (Fin.cons a z)) fun z X k b => off ..) ?_
      refine Eq.symm ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => (Hyb.avg_bind' ..).trans ?_)))
      exact congrArg _ (funext fun v => avg_pure ..)
end Rime.Estimates.Shown
