import Common.Hops.Proof.LawVia
import MoulinMajority.Proof.KeyConsistency.AboveSpec
open Common.Hop
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem fixed_records (g : Oracles) (l : List (Party G × KeyInfo)) :
    fixed g (l.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho) : X _) = PMF.pure (l.map fun x => (x.2, g (.a x.2.rho))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, fixed_bind, fixed_map, show fixed g (call (Ora.a x.2.rho) : X _) = PMF.pure (g (.a x.2.rho)) from rfl]
    simp only [PMF.pure_map, PMF.pure_bind, fixed_bind, ih, fixed_pure]
    rfl
theorem fixed_broken (g : Oracles) (u : Unit) (s : State G) : fixed g (inconsistent u s) true = if s.BrokenAt g then 1 else 0 := by
  rw [inconsistent, fixed_bind, fixed_records, PMF.pure_bind, fixed_pure, PMF.pure_apply]
  simp only [State.BrokenAt, List.forall_mem_map, true_eq_decide_iff]
  congr

theorem avg_add' {α : Type} (p : PMF α) (φ ψ : α → ℝ≥0∞) : avg p (fun a => φ a + ψ a) = avg p φ + avg p ψ := by
  unfold avg; simp only [mul_add, ENNReal.tsum_add]

theorem keySplits : KeySplits := fun G g A _ => by
  simp only [upper, afterEngine, worth, Hop.val]
  rw [← avg_add']
  refine avg_le_avg fun r _ => ?_
  simp only [paid, payOn, fixed_broken]
  by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : r.2.2.1.Split <;> simp [l, a, b]
end MoulinMajority
