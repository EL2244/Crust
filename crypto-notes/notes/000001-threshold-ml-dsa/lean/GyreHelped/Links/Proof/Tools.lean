import Common.OracleGames.Proof.WholeTop
import Common.Tools.OracleTable
/-! # A general tool: tables drawn as they are read, compared through whole tables -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

/-- A bound for each whole table gives a bound for tables drawn as they are read. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β)
    (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F') :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  exact MeasureTheory.lintegral_mono h
end GyreHelped.Links
