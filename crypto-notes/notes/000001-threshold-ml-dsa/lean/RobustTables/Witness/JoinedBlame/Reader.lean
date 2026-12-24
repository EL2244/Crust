import RobustTables.Statement.Joined.Blame
import RobustTables.Witness.Joined.Bundles

/-! # Blame with joined accounts: rules by which the clerk reads round 1 -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Firm.Joint (joinedRun Gathers)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {ε : ℝ}

variable (J) in
/-- Each value is decoded from its own element. -/
def decoded (b : Name) (m : p.Party → J.R.Msg) : Name → Fin 256 → Short := fun a c =>
  if a ∈ X.attempts b then X.R.pr₁ (J.R.slots₁.decode (X.crew b) (fun j => m j (.inl (J.R.group a, c))) (J.R.slotOf a)) else 0
/-- The reader for bundles of one element. -/
@[reducible] def singleReader (hX : X.Ok ε) (ok : J.R.Ok) (rule : J.account = joinedRun fun _ => singles J.toJoint) : J.Reader where
  bundles _ := singles J.toJoint
  read := decoded J
  joined := rule
  covers _ _ _ _ := (singles_cover hX).1 _
  gathers _ u m _ := adds_gathers hX ok u m _ fun _ ha _ => if_pos ha
/-- A reader for bundles that cover round 1 and admit a first reply on all messages. -/
@[reducible] def chosenReader (θ : Name → List J.Bundle) (rule : J.account = joinedRun θ) (cover : ∀ b x, ∃ B ∈ θ b, ∃ z ∈ B, z.2 = x)
    (met : ∀ b u m K, ∃ e, Gathers (θ b) b u m (.first e K)) : J.Reader where
  bundles := θ
  read b m := (met b ⟨Classical.arbitrary _, Classical.arbitrary _, []⟩ m ∅).choose
  joined := rule
  covers b _ _ _ := cover b _
  gathers b _ m _ := (met b ⟨Classical.arbitrary _, Classical.arbitrary _, []⟩ m ∅).choose_spec
omit [Fintype X.R.R₁] in
/-- **Covering, independent bundles that share no element have a reader.** -/
theorem joined_reader_met (ok : J.R.Ok) (θ : Name → List J.Bundle) (rule : J.account = joinedRun θ) (cover : ∀ b x, ∃ B ∈ θ b, ∃ z ∈ B, z.2 = x)
    (free : ∀ b, ∀ B ∈ θ b, Free B) (apart : ∀ b, Apart (θ b)) : ∃ r : J.Reader, r.bundles = θ :=
  ⟨chosenReader θ rule cover fun b u m K => gathers_met ok (free b) (apart b) u m K, rfl⟩

end RobustTables.Witness.Knitted
