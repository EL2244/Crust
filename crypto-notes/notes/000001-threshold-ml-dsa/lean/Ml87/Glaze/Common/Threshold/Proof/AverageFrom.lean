import Ml87.Glaze.Common.Threshold.Proof.Average
import Common.Threshold.Abort
import Common.Threshold
import Ml87.Glaze.Common.Hardness
-- A copy of `Common.Threshold.Proof.AverageFrom`, cut to what is used here, with no constant changed.
/-! # Bounds at each fixed function, carried to random oracles from any table -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common MeasureTheory
open scoped ENNReal

variable {Z : Type} {V : Z → Type}

/-- A bound on one game by a sum of games and a constant, at each fixed function, holds under random oracles from each
table. -/
theorem lazy_le_sum [∀ z, Countable (V z)] {ι : Type} (ν : (z : Z) → PMF (V z)) (s : Finset ι) (p : Prog Z V Prop)
    (q : ι → Prog Z V Prop) (c : ℝ≥0∞) (T : (z : Z) → Option (V z))
    (h : ∀ g, fixed g p True ≤ ∑ i ∈ s, fixed g (q i) True + c) :
    lazy ν p T True ≤ ∑ i ∈ s, lazy ν (q i) T True + c := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have meas (q : Prog Z V Prop) : Measurable fun g => fixed (fill T g) q True :=
    (measurable_fixed q True).comp (measurable_fill T _ fun z _ => measurable_pi_apply z)
  simp only [lazy_eq_lintegral]
  rw [← lintegral_finsetSum s fun i _ => meas (q i)]
  refine (lintegral_mono fun g => h (fill T g)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
theorem lazy_le_lazy [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p q : Prog Z V Prop)
    (T : (z : Z) → Option (V z)) (h : ∀ g, fixed g p True ≤ fixed g q True) : lazy ν p T True ≤ lazy ν q T True := by
  simpa using lazy_le_sum ν ({()} : Finset Unit) p (fun _ => q) 0 T fun g => by simpa using h g

end Common.Threshold.Witness
