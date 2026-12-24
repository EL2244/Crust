import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.FlagsSigning
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.HashBytes.Spec
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # Bound sessions with accept bits first: the wire, and what Sign records -/
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- The encodings of public values, under the prefix of accept bits first. -/
def Wired (w : Encoding.Wire (setting ρ W)) : Prop := Rime.Whole.Wired w "rime/flags-65/"

/-- Sign records nothing if it refuses, and otherwise the picks of exactly the attempts whose flags it sends set. -/
def Records : Prop := ∀ (ρ : Row) (W : World ρ.n) g a hd sd t (s : Store ρ W) f, Leaves (fun r => r.1.elim (r.2.2 = [])
  fun b => ∃ con pts, r.2.2 = [.answer con pts] ∧ ∀ k : ℕ, (∃ y, (k, y) ∈ pts) ↔ ∃ h : k < ρ.K, b ⟨k, h⟩) (signStep g a hd sd t s f)

end Rime.BoundSessions.Model.Flags
