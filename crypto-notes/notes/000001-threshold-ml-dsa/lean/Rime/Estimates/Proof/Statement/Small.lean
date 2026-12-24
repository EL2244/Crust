import Rime.Estimates.Proof.Statement.Terms
/-! # Suites 7 and 11: the caps of the number against quantum adversaries -/
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common
/-- The order 1,024 for ideal rejection, the order 2^18 for masks, and 512 tries for an attempt. -/
def chosen : Choice := ⟨1024, 2 ^ 18, 512⟩
/-- One run of the party h, and the caps on runs, offers, commitments and sessions. -/
def Capped {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun ≤ 2 ^ 24 ∧ W.qOff ≤ 2 ^ 92 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
/-- The caps on q quantum calls in d layers, h classical calls and N moves. Calls in sequence have d = q, so at most 2^75
of them. -/
def Within (q d h N : ℕ) : Prop := d ≤ q ∧ q ≤ 2 ^ 120 ∧ d * q ≤ 2 ^ 150 ∧ h ≤ 2 ^ 90 ∧ N ≤ 2 ^ 93
/-- The advantages in the problem that hides the piece and in SelfTargetMSIS are at most δ. -/
def HardBox (F : Rest.Core.Frame) (weak : Bool) (E : Rest.Core.Reader F.t) (δ : ℝ) : Prop :=
  Piece.problem F.dist F.hints ((Rest.Core.toGrid F (.claim weak)).run E) ≤ δ ∧
    selfTarget ((Rest.Core.toSis F).run E) ≤ δ
/-- The caps are met with equality. -/
def Full {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun = 2 ^ 24 ∧ W.qOff = 2 ^ 92 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64
end Rime.Estimates.Bound
