import Common.Hops.Proof.LawVia
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Majority.Roster.FlatBookBase
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task)
open Shared.Gauss.Tool MeasureTheory
variable {α Z ι : Type} {V : Z → Type}

theorem lazy_le_sum [∀ z, Countable (V z)] [Fintype ι] (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (q : ι → Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ ∑ i, fixed g (q i) true) : lazy ν p (fun _ => none) true ≤ ∑ i, lazy ν (q i) (fun _ => none) true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  exact (lintegral_mono h).trans (lintegral_finsetSum _ fun i _ => measurable_fixed (q i) indB).le
theorem val_le_sum {Q σ : Type} {R : Q → Type} [Fintype ι] (h : (y : Q) → σ → PMF (R y × σ)) {f : α → σ → ℝ≥0∞} {f' : ι → α → σ → ℝ≥0∞}
    (le : ∀ a s, f a s ≤ ∑ i, f' i a s) (p : Prog Q R α) (s : σ) : Hop.val h f p s ≤ ∑ i, Hop.val h (f' i) p s :=
  (Hyb.avg_mono _ fun r : α × σ => le r.1 r.2).trans (Hyb.avg_sum (lawWith h p s) fun i r => f' i r.1 r.2).le
end MoulinUnaided.Whole.Marking
