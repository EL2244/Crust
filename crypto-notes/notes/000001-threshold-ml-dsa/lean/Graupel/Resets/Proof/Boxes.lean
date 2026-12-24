import Graupel.Adaptive.Whole.Proof.BoxGateBase
import Graupel.Resets.Statement.Imitate
/-! # Graupel under copies: the games on the gate, where a part of each key is known -/
noncomputable section
namespace Graupel.Resets.Shifted
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common (Game)
open Graupel.Falls.Gate (Edge edgeOf)
variable {Z : Type} {V : Z → Type}

/-- A call of the gate's oracle, a message of i among the honest signers H with its openers r, where δ k is the known part
of the key of k, and an opener that is freed. -/
inductive Call
  | ask (d : Digest) (i : Party) (κ : Key) (a : Attempt)
  | send (d : Digest) (i : Party) (H : Finset Party) (δ : Party → Key) (I : Finset Attempt) (r : Attempt → Opener)
  | free (d : Digest) (i : Party) (a : Attempt) (o : Opener)
abbrev Call.Reply : Call → Type | ask .. => Opener | send .. => ByAttempt Opener × ByParty Key | free .. => Unit
def Call.isAsk : Call → Bool | ask .. => true | _ => false
def Call.isSend : Call → Bool | send .. => true | _ => false
/-- The record of the games on the gate, the signers and known parts named for each view, and a flag for a message with no
other honest signer or with other data on a view. -/
structure Record where (gate : Gate.Record) (seen : Digest → Option (Finset Party × (Party → Key))) (bad : Bool)
def Record.start : Record := ⟨.start, fun _ => none, false⟩
/-- The record after a call. -/
def Record.after (s : Record) : Call → Record
  | .ask .. => s
  | .send d i H δ I r => ⟨(H.erase i).sort.foldl (fun s j => s.show (edgeOf d j i)) (s.gate.post d i H I r),
      update s.seen d (some (H, δ)), s.bad || decide (i ∉ H ∨ H.erase i = ∅ ∨ ∃ y ∈ s.seen d, y ≠ (H, δ))⟩
  | .free d i a o => { s with gate := s.gate.release d i a o }
/-- The point of a mask. -/
abbrev Point := Digest × Party × Key × Attempt
/-- The gate of Protocol on tables. -/
def answer (value : Edge → Prog Z V Key) (mask : Point → Prog Z V Opener) : (x : Call) → Prog Z V x.Reply
  | .ask d i κ a => mask (d, i, κ, a)
  | .send d i H δ I r => do
      let own ← each 128 fun j => if j ∈ H.erase i then some <$> value (edgeOf d i j) else pure none
      let others ← each 128 fun j => if j ∈ H.erase i then some <$> value (edgeOf d j i) else pure none
      let κ := xor (((List.finRange 128).filterMap own).foldl xor 0) (δ i)
      (·, others) <$> each 56 fun a => if a ∈ I then (fun u => some (xor (r a) u)) <$> mask (d, i, κ, a) else pure none
  | .free .. => pure ()
/-- The gate with late keys, which does not read r. -/
def lateHost (cell : Gate.Cell → Prog Z V Opener) : (x : Call) → Gate.State → Prog Z V (x.Reply × Gate.State)
  | .ask d i κ a, s => (·, s) <$> s.ask cell d i κ a
  | .send d i H δ I _, s => (fun r => ((r.1.1, Wide.shifted H δ i r.1.2), r.2)) <$> s.send cell d i H I
  | .free d i a o, s => pure ((), s.free d i a o)
/-- The tables of values and masks. -/
abbrev Cell.Ans : Edge ⊕ Point → Type := Two (fun _ => Key) fun _ => Opener
def Cell.law : (z : Edge ⊕ Point) → PMF (Cell.Ans z) := laws (fun _ => unif Key) fun _ => unif Opener
/-- The real gate, in a game that is lost unless the record meets ok. -/
def tabled (ok : Record → Prop) : Game Unit Call.Reply Bool := Hop.box Cell.law Record.start
  (fun x s => (·, s.after x) <$> answer (fun e => call (R := Cell.Ans) (Sum.inl e)) (fun z => call (R := Cell.Ans) (Sum.inr z)) x) ok
def loose := tabled fun _ => True
def real := tabled fun s => ¬ s.gate.bad ∧ ¬ s.bad
def late : Game Unit Call.Reply Bool :=
  Hop.box (V := fun _ : Gate.Cell => Opener) (fun _ => unif Opener) .start (lateHost call) fun _ => True
/-- A key is hidden until its last honest value is shown. The caller makes n calls of the oracle and sends m messages. -/
def Bound : Prop := ∀ B (n m : ℕ), Law.Calls Call.isAsk (B ()) n → Law.Calls Call.isSend (B ()) m →
  real.chance B ≤ late.chance B + (n + 56 * m) / 2 ^ 256
end Graupel.Resets.Shifted
