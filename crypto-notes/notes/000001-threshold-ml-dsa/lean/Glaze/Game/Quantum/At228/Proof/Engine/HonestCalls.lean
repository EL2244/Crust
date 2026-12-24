import Glaze.Game.Quantum.At228.Statement.HonestWhole
import Glaze.Game.Proof.Engine.HonestCalls
/-! # The calls of the honest network, at 228 bits -/
noncomputable section
namespace Glaze.Game.At228.Tally
open Common hiding Vec
open Common.Threshold Game.Tally
variable {Γ : Setting} (a b : Bool) (J : Job Γ)
theorem opened_le (x : Act (scheme₂ Γ)) (m) : (opened x m).Calls (kind a b) (1 * (kind a b x).toNat) := by
  rcases x with (x | z) | x | x
  exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩,
    by cases x <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact trivial, ⟨(one_mul _).ge, fun _ => trivial⟩]
theorem network_le {Qa Qs} (row : Γ.ρ ∈ rows) (fits : J.Fits Qa Qs) (last pub) :
    (Job.network₃ J last (pub, fun _ => none)).Calls (sort true false) (2 ^ 24) ∧ (Job.network₃ J last (pub, fun _ => none)).Calls (sort false true) (2 ^ 20 - 2 ^ 10) :=
  carried_le J row fits fun a b => (Prog.Calls.serve (opened_le a b) (lead_le a b J pub last) _).map.mono (one_mul _).le

end Glaze.Game.At228.Tally
