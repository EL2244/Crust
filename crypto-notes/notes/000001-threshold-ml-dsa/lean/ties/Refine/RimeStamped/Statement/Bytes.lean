import Refine.RimeStamped.Statement.World
/-! # Messages as bytes

Key generation and recovery data are encoded as in Refine/Rime87/Statement/Bytes. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Classical Common Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-! ## Key generation -/
def parcelBytes (x : Parcel (G φ κ)) : Bytes := B.bytes (n := 1568) x.1 ++ flat x.2
def signedBytes (e : SecondEntry (G φ κ) × B 4627) : Bytes := entryBytes (wire φ κ) (.two e.1) ++ e.2.bytes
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
open Stamped
def commitRequestBytes (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) : Bytes := u.bytes ++ salt.bytes ++ le16 (setNo S.1)
/-- The high parts of the nonces in 10 bits, then those of the columns in 18 bits. -/
def totalBytes (x : Wh ρ) : Bytes := Joined.tops x.1 ++ Joined.tops x.2
def commitBytes (x : Dig × Wh ρ × Dig) : Bytes := x.1.bytes ++ totalBytes x.2.1 ++ x.2.2.bytes
def listedBytes (S : SignerSet (G φ κ)) (c : Batch ρ) : Bytes := members S.1 (c.cms ·) ++ totalBytes c.total
/-- What a Sign request holds after the handle: the signers' seeds, the counter, the context and the message. -/
structure Asked (ρ : Row) where (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx msg : Bytes)
abbrev Asked.req (y : Asked ρ) (u : Dig) : Req ρ (φ.world87 κ) := .sign u y.sd y.ctr y.ctx y.msg
def askedBytes (S : SignerSet (G φ κ)) (y : Asked ρ) : Bytes :=
  (listOf S.1).flatMap (fun j => (y.sd j).bytes) ++ y.ctr.bytes ++ .ofNat 256 y.ctx.length :: y.ctx ++ y.msg
end Rime.Mldsa87.StampedTie
