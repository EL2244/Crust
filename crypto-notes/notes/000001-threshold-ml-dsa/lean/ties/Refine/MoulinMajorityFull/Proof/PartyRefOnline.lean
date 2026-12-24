import Refine.MoulinMajorityFull.Proof.PartyParts
import Rust.MoulinMajorityFull.Funs.Participant
import Rust.MoulinMajorityFull.Types.Error
open Rust
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical

variable (X : MoulinMajority.Rust.Ext)
abbrev MI := Rel.PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn
abbrev SI := Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn

def stepOf : participant.Step → StepQ
  | .Send m => .send (bytes m.val) | .Report r => .report (bytes r.val) | .Ready => .ready | .Last m => .last (bytes m.val)
  | .Rejected => .rejected | .Complaint m => .complaint (bytes m.val) | .Listen => .listen | .Reshared m => .reshared (bytes m.val)
def StartIs : core.result.Result (participant.Run × participant.Step) End → ℕ × Except EndQ StepQ → Prop
  | .Ok (r, st), (n, x) => Rel.num r = n ∧ x = .ok (stepOf st)
  | .Err e, (_, x) => x = .error (Parts.endQ e)
def startedShown : core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error → Shown
  | .Ok ((n, r), m) => .started (some (n.val, Rel.num r)) (msgOf (bytes m.val))
  | .Err _ => .started none none

def SoundRef : Prop := ∀ p q, MI X p q → Participant.sound p ⦃ z =>
  (z.1 = .Ok () ↔ q.sound.1 = .ok ()) ∧ (z.1 = .Ok () ∨ z.1 = .Err .Source) ∧ MI X z.2 q.sound.2 ⦄
def DropRef : Prop := ∀ p q (r : participant.Run), MI X p q → p.waiting.items.length ≤ Usize.max →
  Participant.drop_steps p r ⦃ p' => MI X p' (q.dropSteps (Rel.num r)) ⦄
def BeginRef : Prop := ∀ p q (b : Option participant.Run) dq d, MI X p q → Parts.DutyIs X dq d →
  p.waiting.items.length ≤ Usize.max → ∀ y, q.begin (Parts.run X) (b.map Rel.num) { duty := dq } = .ok y →
    Participant.begin p b ⟨{ duty := host.ChainDone.runOn d }, false⟩ ⦃ z => StartIs z.1 (y.1, y.2.1) ∧ MI X z.2 y.2.2 ⦄

end Refine.MoulinMajorityFull.RefOnline
