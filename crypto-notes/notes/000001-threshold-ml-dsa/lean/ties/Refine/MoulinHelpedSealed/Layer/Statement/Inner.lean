import Refine.MoulinHelpedSealed.Layer.Statement.Starts
/-! # What the inner round of a batch does for the layer

A program only reads the channel. So these claims hold for each program. -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) {P : Type}

/-- The batch p of party i runs among the parties L, of which those in H hold outputs. A plain batch has no other parties, and a committed party is a holder. -/
structure Among (p : prepare.Prepare P) (L H : List (Party G)) : Prop where
  (seated : Seated R p.early.ch L [] i keys) (batch : p.early.ch.group.kind ≠ .Reshare)
  (holders : p.early.ch.group.holders.val.map (fun x => L[x.val]?) = H.map some) (rising : H.Pairwise (· < ·))
  (plain : p.early.ch.group.k.val = 0 → H = L) (holds : p.stage matches .Committed _ → i ∈ H)
/-- The parties after the next reply: the holders alone past the commit point. -/
def after (p : prepare.Prepare P) (L H : List (Party G)) : List (Party G) := if p.stage matches .Committed _ then H else L
/-- The batch has ended, and its seeds, its draw, its session keys and its copy of the share are gone. -/
def Over (p : prepare.Prepare P) : Prop := p.stage = .Ended ∧ (show Octets from p.early.seeds).val = [] ∧ (show Octets from p.draw).val = [] ∧
  (show Octets from p.early.ch.session_keys).val = [] ∧ (show alloc.vec.Vec _ from p.share).val = [] ∧ (show alloc.vec.Vec _ from p.share_q).val = []
/-- The hashes that bind the seeds. -/
def bindings (seeds : Fin 64 → Dig) (nonce : Dig) (l : List (Fin 64)) : Bytes :=
  l.flatMap fun c => List.ofFn (first 192 (R.X.gOf "seed" [List.ofFn (seeds c), List.ofFn nonce, R.num i, le 2 c]))

structure InnerClaim (I : prepare.Program P) : Prop where
  /-- From the second reply on, the hash moves on over the common part and the list, and a ready batch takes it along. -/
  moves : letI := R.X.ext; ∀ p cut z p', p.early.ch.round.val ≠ 1 → p.early.ch.tail.val ≠ [] →
    prepare.Prepare.round I p cut = .ok (.Ok z, p') → let ch := p.early.ch; let ch' := p'.early.ch
    digest ch'.view = R.X.hashOf "view" [bytes ch.view.val, (unframe (bytes cut.val)).1, bytes ch.tail.val] ∧ ch'.round.val = ch.round.val + 1 ∧
      ch'.session = ch.session ∧ ∀ b m, z = .Done (some b) m → b.ch.view = ch'.view ∧ b.ch.session = ch.session ∧ m.val = []
  /-- The first reply gives the identifier from the task and the nonces that open the common part, and the first hash. -/
  opens : letI := R.X.ext; ∀ p x cut z p', p.stage = .Early x → p.early.ch.round.val = 1 → p.early.ch.tail.val ≠ [] →
    prepare.Prepare.round I p cut = .ok (.Ok z, p') → let ch' := p'.early.ch
    (∃ nonces, FirstPiece p.early.ch (bytes cut.val) nonces ∧ p.early.task.session nonces = .ok ch'.session) ∧ ch'.round.val = 2 ∧
      digest ch'.view = R.X.hashOf "view" [bytes ch'.session.val, (unframe (bytes cut.val)).1, bytes p.early.ch.tail.val]
  /-- In a sealed batch the seeds are then the model's on that hash, the draw goes, and the entries that the channel keeps of round 2 hold the hashes that bind the seeds. -/
  seeds : letI := R.X.ext; ∀ p x cut m p' x' L H s rounders n, Among R i keys p L H → p.stage = .Early x → p.early.ch.round.val = 1 → p.early.task.sealed = true →
    p.early.ch.group.rounders = .ok rounders → rounding.candidates p.early.task = .ok n → n.val ≤ 64 →
    bytes (show Octets from p.draw).val = drawnBytes R i keys hedge s → prepare.Prepare.round I p cut = .ok (.Ok (.Send m), p') → p'.stage = .Early x' →
    let l := (List.finRange 64).filter fun c => p.early.ch.me ∈ rounders.val ∧ c.val < n.val
    let seeds := R.asks i keys hedge (.seeds s (digest p'.early.ch.view))
    bytes (show Octets from p'.early.seeds).val = l.flatMap (fun c => List.ofFn (seeds c)) ∧ (show Octets from p'.draw).val = [] ∧
      ∃ (u : List Octets) (e k w : Octets), p'.early.ch.listed.val = u ++ [e, k, w] ∧ bytes e.val = bindings R i seeds (R.asks i keys hedge (.nonce s)) l
  /-- The seating stays, or narrows to the holders past the commit point. Only a party that holds no output ends with no batch. -/
  seats : letI := R.X.ext; ∀ p cut z p' L H, Among R i keys p L H → prepare.Prepare.round I p cut = .ok (.Ok z, p') →
    Among R i keys p' (after p L H) H ∧ ∀ m, z = .Done none m → i ∉ H
  /-- An abort and a last step end the batch. -/
  ends : letI := R.X.ext; ∀ p y q, prepare.Prepare.round I p y = .ok q → (∀ m, q.1 ≠ .Ok (.Send m)) → Over q.2
  /-- An ended batch, and one whose channel is closed, refuses each string. -/
  stays : letI := R.X.ext; ∀ p y, p.stage = .Ended ∨ p.early.ch.fields.val = [] →
    prepare.Prepare.round I p y ⦃ q => q.1 = .Err .OutOfTurn ∧ Over q.2 ⦄
  /-- Past the commit point nothing is disclosed. -/
  quiet : letI := R.X.ext; ∀ p, ¬ p.stage matches .Early _ → prepare.Prepare.disclose I p = .ok none
  /-- So a reply that fails an outer test ends the batch, and an ended batch refuses a reply that passes. -/
  refused : letI := R.X.ext; ∀ s L H due (incoming : Slice U8) o, Among R i keys s.inner L H → R.listed = L → Waits s.layer due → s.failed = false →
    Tested R i keys hedge due (bytes incoming.val) o → o.isLeft ∨ s.inner.stage = .Ended →
    sealed.party.Prepare.round I s incoming ⦃ r => r.1 = .Err (o.elim id fun _ => .OutOfTurn) ∧ r.2.failed = true ∧ Over r.2.inner ⦄
end Refine.HelpedLayer
