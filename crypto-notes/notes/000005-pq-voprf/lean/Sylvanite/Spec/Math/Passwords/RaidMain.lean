import Sylvanite.Spec.Math.Passwords.RaidDefs
import Sylvanite.Spec.Math.Passwords.RaidLin
import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
/-! The raid with any verdict on what the winning conditions read, within the budget. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Privacy
variable [Channel]

variable {α : Type} {shape : Bytes → Option Shape} {rates : Rate × Rate} {off : Bool} {g : ℕ} {p : ℝ≥0∞}
/-- The raid with any verdict on what the winning conditions read, within the budget. -/
noncomputable def told (shape rates off g p) (E : α → Site Unit Unit Unit → Prop) (b : Bool) :=
  raid shape rates b fun x s => E x s.view ∧ s.Fair off g g p

end Sylvanite.Pw.Raid
