import Refine.Rime87.Statement.World
/-! # Messages as bytes

The model's requests, replies and records are values. These are their encodings, as in the tables of the specification.
A string of bytes stands for a value if the value has the lengths that the row fixes and encodes to it. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
open Classical Common Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-! ## Key generation -/
def parcelBytes (x : Parcel (G φ κ)) : Bytes := B.bytes (n := 1568) x.1 ++ flat x.2
def signedBytes (e : SecondEntry (G φ κ) × B 4627) : Bytes := entryBytes (wire φ κ) (.two e.1) ++ e.2.bytes
def certBytes (s : Box × B 4627) : Bytes := boxBytes s.1 ++ s.2.bytes
/-- What a run sends. -/
def messageBytes : Model.Message ρ (φ.world87 κ) → Bytes
  | .one e => entryBytes (wire φ κ) (.one e)
  | .two e => signedBytes e
  | .three e l => entryBytes (wire φ κ) (.three e) ++ l.flatMap parcelBytes
  | .four op => entryBytes (wire φ κ) (.four op)
  | .certification _ _ s => certBytes s
/-- What party i receives: all entries, and in round 3 the private messages of the parties below it. -/
def replyBytes (i : Party (G φ κ)) : Reply (G φ κ) → Bytes
  | .one e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.one (e j))
  | .two e => (parties _).flatMap fun j => signedBytes (e j)
  | .three e x => ((parties _).flatMap fun j => entryBytes (wire φ κ) (.three (e j))) ++ (below i).flatMap fun j => parcelBytes (x j)
  | .four e => (parties _).flatMap fun j => entryBytes (wire φ κ) (.four (e j))
/-- The lengths of the lists in an entry of party j. -/
def Shaped (j : Party (G φ κ)) : Entry (G φ κ) → Prop
  | .one e => e.deals.length = (above j).length
  | .two _ => True
  | .three e => e.tags.length = (above j).length ∧ Listed j e.pairIds e.sessionKey ∧
      e.images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length
  | .four op => op.isSome ↔ dealtBy j ≠ []
/-- The reply is of round k and has the row's lengths. -/
def Fits (i : Party (G φ κ)) (k : ℕ) : Reply (G φ κ) → Prop
  | .one e => k = 1 ∧ ∀ j, Shaped j (.one (e j))
  | .two _ => k = 2
  | .three e x => k = 3 ∧ (∀ j, Shaped j (.three (e j))) ∧ ∀ j ∈ below i, (x j).2.length = (sent j i).length
  | .four e => k = 4 ∧ ∀ j, Shaped j (.four (e j))
def roundOf : Run (G φ κ) → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
def IsReply (i : Party (G φ κ)) (a : Run (G φ κ)) (b : Bytes) (y : Reply (G φ κ)) : Prop := Fits i (roundOf a) y ∧ replyBytes i y = b

/-! ## Recovery data -/
/-- The description after its length, with which recovery data begin. -/
def headBytes (p : Description (G φ κ)) : Bytes := Rust.le 4 (paramsBytes (wire φ κ) p).length ++ paramsBytes (wire φ κ) p
def recordBytes (p : Description (G φ κ)) (r : RecoveryData (G φ κ)) : Bytes :=
  headBytes p ++ r.view.bytes ++ publicBytes (wire φ κ) r.publicValues ++ (parties _).flatMap fun j => certBytes (r.certifications j)
def IsRecord (p : Description (G φ κ)) (b : Bytes) (r : RecoveryData (G φ κ)) : Prop :=
  (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j) ∧
  recordBytes p r = b

/-! ## Sessions -/
/-- The members of a set, in increasing order. -/
def listOf {n : ℕ} (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)
def revealBytes (hd : Dig) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) : Bytes :=
  hd.bytes ++ le16 (setNo S.1) ++ members S.1 (cms ·) ++ wraps sum ++ .ofNat 256 ctx.length :: ctx ++ msg
def signBytes (hd : Dig) (S : SignerSet (G φ κ)) (sd : Fin ρ.n → Seed) : Bytes := hd.bytes ++ (listOf S.1).flatMap fun j => (sd j).bytes
def commitBytes (x : Dig × Masked.Wraps ρ × Dig) : Bytes := x.1.bytes ++ wraps x.2.1 ++ x.2.2.bytes
/-- One bit for each attempt, eight to a byte, low bit first. -/
def flagBytes {K : ℕ} (f : Fin K → Bool) : Bytes :=
  (List.range ((K + 7) / 8)).map fun m => .ofNat 256 (∑ k : Fin K with k.val / 8 = m ∧ f k, 2 ^ (k.val % 8))
def responseBytes (z : Vec 7 Fq) : Bytes := bitPack 23 fun i => (z i).val
/-- The accept bits, then the responses of the accepted attempts. -/
def answerBytes {K : ℕ} (z : Fin K → Option (Vec 7 Fq)) : Bytes :=
  flagBytes (fun k => (z k).isSome) ++ (List.finRange K).flatMap fun k => (z k).elim [] responseBytes
/-- The responses alone, and the responses to the attempts that are wanted. -/
def responsesBytes {K : ℕ} (z : Fin K → Option (Vec 7 Fq)) : Bytes := (List.finRange K).flatMap fun k => (z k).elim [] responseBytes
def cut {K : ℕ} {α : Type} (want : Fin K → Bool) (z : Fin K → Option α) (k : Fin K) : Option α := if want k then z k else none
end Rime.Mldsa87.MaskedForm.Tie
