import QuorumLock.Proof.Hiding.InSpan
import QuorumLock.Proof.Span.Adaptive
/-! # The two games for deterministic adversaries -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

def Query.HashCall : Query P → Prop
  | .saltHash _ => True
  | .lockHash _ => True
  | _ => False
def Query.MultCall : Query P → Prop
  | .multHash _ _ => True
  | .lock _ _ _ _ => True
  | _ => False

noncomputable def treeReal (B : Alg (Query P) (Answer P) Bool) : ℝ≥0∞ :=
  Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
    Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Honest → P.Seed)) fun seed =>
      ind (runWith (World.step ⟨φ, H, T, seed⟩) B {} = true)

noncomputable def treeIdeal (B : Alg (Query P) (Answer P) Bool) : ℝ≥0∞ :=
  Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
    Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
      ind (runWith (idealStep ⟨φ, H, T, e⟩) B (fun _ _ => none, {}) = true)

noncomputable def spanTerm (P : Params) (Q' : ℕ) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 2 Q', (Q'.choose r : ℝ≥0∞) * ENNReal.ofReal (spanBound (Fintype.card P.F) P.K r P.N P.f P.g P.D)

def TreeHiding : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (Q Q' : ℕ),
    3 * P.f + 1 ≤ P.N → P.g ≤ P.f → 3 ≤ Fintype.card P.F → B.Bound Query.HashCall Q → B.Bound Query.MultCall Q' →
    treeReal B ≤ treeIdeal B + Q * (Fintype.card P.F : ℝ≥0∞)⁻¹ + Q * (Fintype.card P.Seed : ℝ≥0∞)⁻¹ + spanTerm P Q' ∧
    treeIdeal B ≤ treeReal B + Q * (Fintype.card P.F : ℝ≥0∞)⁻¹ + Q * (Fintype.card P.Seed : ℝ≥0∞)⁻¹ + spanTerm P Q'

def TreeHidingOneCount : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (Q : ℕ),
    3 * P.f + 1 ≤ P.N → P.g ≤ P.f → 3 ≤ Fintype.card P.F → Fintype.card P.Seed = 2 ^ 256 →
    B.Bound (fun q => Query.HashCall q ∨ Query.MultCall q) Q →
    treeReal B ≤ treeIdeal B + Q * ((Fintype.card P.F - Q : ℕ) : ℝ≥0∞)⁻¹ + Q * (2 : ℝ≥0∞)⁻¹ ^ 255 + spanTerm P Q ∧
    treeIdeal B ≤ treeReal B + Q * ((Fintype.card P.F - Q : ℕ) : ℝ≥0∞)⁻¹ + Q * (2 : ℝ≥0∞)⁻¹ ^ 255 + spanTerm P Q

end QuorumLock
