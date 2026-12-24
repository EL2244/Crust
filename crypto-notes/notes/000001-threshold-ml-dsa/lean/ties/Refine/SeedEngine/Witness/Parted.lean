import Refine.SeedEngine.Statement.UnseenRelay
import Refine.SeedEngine.Witness.Decide
import Refine.SeedEngine.Witness.Plans.Adder
/-! # A plan with parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- The adder, with its two gates of round 2 in two parts. -/
def parted : Plan := { adder with steps := v (adder.steps.val.map fun t =>
  if t.kind = .Kept ∧ t.ring = .Bit ∧ t.round.val = 2 then
    if t.out = some (u 80) then { t with unseen := s 1, part := u 0 } else { t with unseen := s 2, part := u 1 } else t) }
/-- Two places in one part of one round have one set. -/
def Agrees (a b : Step) : Prop := b.unseen.val ≠ 0 → b.round = a.round → b.part = a.part → b.unseen = a.unseen
instance (a b : Step) : Decidable (Agrees a b) := by unfold Agrees; infer_instance
theorem parted_ok : ∀ p < parted.steps.val.length, (step parted p).unseen.val ≠ 0 →
    ((step parted p).kind = .Kept ∧ (step parted p).ring = .Bit ∧ (step parted p).part.val < 32) ∧
      ∀ p' < parted.steps.val.length, Agrees (step parted p) (step parted p') := by decide +kernel
theorem partedMet_holds : PartedMet :=
  ⟨parted, 2, by decide +kernel, fun p hp d => let ⟨⟨a, b, c⟩, e⟩ := parted_ok p hp d; ⟨a, b, c, e⟩, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.SeedEngine.Batch.Witness
