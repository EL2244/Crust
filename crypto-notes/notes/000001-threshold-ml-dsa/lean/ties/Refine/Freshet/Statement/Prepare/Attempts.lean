import Refine.Freshet.Statement.Prepare.Safety
import Refine.Freshet.Statement.Prepare.SoundRun
/-! # Runs with two sessions under one note

Each claim gives one run on one table, under stand-ins for the fixed functions, and no chance is claimed. In the runs of the proofs both sessions end with
one card, whose key has the vector 0, and each finalization is signed under this known key and not formed from the votes. No run has two different cards
under one note, or identity keys that bind. -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare
variable [Lock]

/-- Four parties, one of them corrupt, have two sessions under one note and identity keys that bind nothing. This asks no move in either session. The run ends in s, and all links hold. -/
def TwoSessions (Y : Setting) (T : Y.Table) (a : Rho × Mat) (s : State Y) : Prop := Y.Ok ∧ Y.s.n = 4 ∧ Y.U = 2 ∧
  (∀ κ κ', (shapeOf (Y.sh κ)).note = (shapeOf (Y.sh κ')).note) ∧ (∀ pk m σ, σ.length = 3309 → Y.O.verify 65 pk m σ = true) ∧
    (∃ k xs, (∀ i, k i ∈ Y.keygen.support) ∧ EndsIn T a k xs s) ∧ s.sound
/-- **A finalization that is no win.** Each honest party sends both votes on one message in both sessions, and the premises of Unopposed hold for all messages. A finalization passes and is no
win. The crate's test also takes a notarization on another message of the view, which the game does not count. -/
def FinalStands : Prop := Refine.RangeKeys.Wide → ∃ Y T a s o, TwoSessions Y T a s ∧ (∀ M, s.Once M ∧ s.Unpassed M) ∧
  (∀ κ, ∀ i ∉ Y.C, ∀ final, (κ, i, final, bytes o.M.val) ∈ s.votes) ∧ Final T a o s ∧ ¬ Forged T a o s ∧
    ∃ O M x, bytes o.M.val ≠ bytes M.val ∧ SameView Y (bytes o.M.val) (bytes M.val) ∧ Notarized O s M x
/-- **Control: the duty is needed.** Each honest party sends a finalize vote on one message in one session, and on another message of the view in the other.
Both finalizations pass, and neither is a win. -/
def TwoAttempts : Prop := Refine.RangeKeys.Wide → ∃ Y T a s o o', TwoSessions Y T a s ∧
  (∃ κ κ', κ ≠ κ' ∧ ∀ i ∉ Y.C, (κ, i, true, bytes o.M.val) ∈ s.votes ∧ (κ', i, true, bytes o'.M.val) ∈ s.votes) ∧ Final T a o s ∧ Final T a o' s ∧
    SameView Y (bytes o.M.val) (bytes o'.M.val) ∧ bytes o.M.val ≠ bytes o'.M.val ∧ ¬ Forged T a o s ∧ ¬ Forged T a o' s
/-- **Control: a call of pass in another session is no win.** Each honest party sends a finalize vote on one message in one session, and notes a plain finalize vote
in its view in the other. The duty holds for all messages, and the finalization passes and is no win. So Unopposed needs its premise on plain votes,
and the host must call pass on each holding of the view. -/
def PlainAttempt : Prop := Refine.RangeKeys.Wide → ∃ Y T a s o, TwoSessions Y T a s ∧ (∀ M, s.Once M) ∧
  (∃ κ κ', κ ≠ κ' ∧ ∀ i ∉ Y.C, (κ, i, true, bytes o.M.val) ∈ s.votes ∧ (κ', i, true, Y.view (bytes o.M.val)) ∈ s.plains) ∧
    Final T a o s ∧ ¬ Forged T a o s

end Refine.Freshet.Whole
