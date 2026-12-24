import Whiteout.Statement.Claim
import Whiteout.Statement.Hints
import Whiteout.Witness.Settings
/-! # The data under the statements exist -/
noncomputable section
open Matrix ProbabilityTheory

/-- On a secret of 2,816 real numbers, some call fits a fresh ledger, at a budget and a precision
that meet the premises of FromOneCopy. -/
theorem AdaptiveHints.fits : ∃ (m : Move (Fin 2816) (Fin 2816) Unit) (B P₀ : Matrix (Fin 2816) (Fin 2816) ℝ),
    B.PosSemidef ∧ (P₀ - B).PosDef ∧ m.Fits B ((), 0) := by
  refine ⟨⟨fun _ => 1, fun _ => 1, fun _ _ => measurable_const, fun _ _ => measurable_const, .deterministic _ measurable_fst, .id,
    inferInstance, inferInstance⟩, 1, 1 + 1, .one, by simpa using PosDef.one, .one, ?_⟩
  have : (of 0 : Matrix (Fin 2816) (Fin 2816) ℝ) = 0 := rfl
  simpa [Move.next, this] using PosSemidef.zero

namespace Whiteout.Witness
open Common
/-- The scheme of the simulator at 67 of 100 parties, on the zero matrix. -/
def scheme : General.Par (ty 100) := par large_valid (rule_valid 100 0) 0
/-- The layout of hints, at the types of a scheme. -/
abbrev Laid (τ : General.Ty) := AdaptiveHints.Proof.Layout τ.κ τ.κ (General.X4 τ) τ.Z (General.Rec τ) τ.G τ.Ct
/-- The layout for this scheme. -/
def laid : Laid (ty 100) := General.layout (hyp large_valid (rule_valid 100 0) 0)
/-- The solver of the general game around the forger with one query. -/
def general : General.Solver (ty 100) (General.Y4 (ty 100) × General.Hid (ty 100)) :=
  General.Cap.B2c (lifted 0 (rule 100 0) (forger 0 (rule 100 0)) 1) (hyp large_valid (rule_valid 100 0) 0) (fun _ _ => 0) cap
/-- The solver for SelfTargetMSIS around this forger. -/
def solver : Solver (General.Y4 (ty 100) × General.Hid (ty 100)) :=
  toStmsis large_valid (rule_valid 100 0) 0 (forger 0 (rule 100 0)) 1
/-- Among 100 parties the scheme of the simulator, the layout of its hints and both forms of the solver exist. -/
theorem built : Nonempty (General.Par (ty 100)) ∧ Nonempty (Laid (ty 100)) ∧
    Nonempty (General.Solver (ty 100) (General.Y4 (ty 100) × General.Hid (ty 100))) ∧
    Nonempty (Solver (General.Y4 (ty 100) × General.Hid (ty 100))) := ⟨⟨scheme⟩, ⟨laid⟩, ⟨general⟩, ⟨solver⟩⟩
end Whiteout.Witness
