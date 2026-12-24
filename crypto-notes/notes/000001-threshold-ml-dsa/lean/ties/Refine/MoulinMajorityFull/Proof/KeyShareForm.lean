import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.AbsTables
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.Bytes.Approvals
import MoulinMajority.Proof.Packed.Base
/-! # Committees, tasks, keys, stored shares and reports as bytes

These forms follow key_share.rs and task.rs, and name no translated type. A committee is its bytes, as in the game.
The game holds no bytes of a stored share, so Saved gives them as the code writes them. Each reader is defined by its
writer: it gives the well-formed value whose bytes are the input. Proof.KeyShareBytes shows that this value is unique,
and Proof.KeyShareRead and KeyShareReport show that KeyShare::read and Report::read give it. -/
open Common Shared.Gauss MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
open Moulin.Engine (nth)

/-- The tag of the encoding, which tasks, stored shares and reports carry. -/
def version : Bytes := text "moulin-m-1"

/-- The host key of 1,568 bytes at place p, from 0, in the bytes of a committee. -/
def hostAt (d : Bytes) (p : ℕ) : Bytes := (d.drop (3 + 1568 * p)).take 1568
/-- The threshold t, the first byte of a committee. -/
def committeeThreshold (d : Bytes) : ℕ := (d.getD 0 0).val
/-- The number n of parties, the second byte of a committee. -/
def committeeSize (d : Bytes) : ℕ := (d.getD 1 0).val
/-- The number of the parameter set, the third byte of a committee less 65. -/
def committeeClass (d : Bytes) : ℕ := (d.getD 2 0).val - 65
/-- The tests of Committee::read: 3 ≤ t ≤ n ≤ 128, the parameter set is 32, and n distinct host keys and 96 further bytes
fill the length. It does not test the keys themselves. -/
structure CommitteeFits (d : Bytes) : Prop where
  three : 3 ≤ committeeThreshold d
  le : committeeThreshold d ≤ committeeSize d
  most : committeeSize d ≤ 128
  cls : committeeClass d = 32
  length : d.length = 3 + 1568 * committeeSize d + 96
  apart : ((List.range (committeeSize d)).map (hostAt d)).Nodup
/-- The bytes d have the form that the game asks of committee ρ: its threshold, size and parameter set, the length, and
distinct host keys. It does not say whose keys they are. -/
def Laid (G : Setup) (ρ : ℕ) (d : Bytes) : Prop :=
  d.take 3 = [G.threshold ρ, (G.members ρ).card, Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ d.length = 3 + 1568 * (G.members ρ).card + 96 ∧
    ((List.range (G.members ρ).card).map fun p => (d.drop (3 + 1568 * p)).take 1568).Nodup
/-- The first party, from 1, whose host key in the committee d is key, if there is one. -/
def partyOf (d key : Bytes) : Option ℕ := ((List.range (committeeSize d)).find? fun p => hostAt d p = key).map (· + 1)

/-- At most 255 numbers below 256, in rising order. -/
def Rising (l : List ℕ) : Prop := l.length ≤ 255 ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 256
/-- The number of parties and then each party in two bytes, as the task of a resharing lists them. -/
def widened (l : List ℕ) : Bytes := le 1 l.length ++ l.flatMap (le 2)
/-- What a task holds. -/
structure Asked where
  /-- kind is 1 for a key generation, 2 for a plain batch, 3 for a resharing and 4 for a packed batch, and attempts is the
  number of attempts. -/
  (kind attempts : Fin 256)
  /-- The hash of the committee. -/
  (committee : Bytes)
  /-- The parties of S, by their numbers. -/
  (parties : List ℕ)
  /-- keyShare is the name of the stored share and key the hash of the key, in a batch or a resharing. new is the hash of
  the new committee, in a resharing. -/
  (keyShare new key : Option Bytes)
  /-- The number of slots and the number of signers, in a packed batch. -/
  (pack : Option (Fin 256 × Fin 256) := none)
/-- The parts of a task, in the order in which it is encoded and hashed. -/
def Asked.parts (a : Asked) : List Bytes := [version, [a.kind], [a.attempts], a.committee,
  if a.kind = 3 then widened a.parties else counted a.parties, a.keyShare.getD []] ++ a.new.toList ++
  (a.pack.map fun x => [x.1, x.2]).toList ++ a.key.toList
/-- The form of a task. The hash of the committee and each further hash have 64 bytes, and the parties rise. A key
generation (kind 1) names no stored share, new committee or key. A batch (2, or 4 if packed) names a stored share and
a key, and a resharing (3) also a new committee. Only a packed batch has the numbers of slots and signers. -/
structure Asked.Fits (a : Asked) : Prop where
  committee : a.committee.length = 64
  parties : Rising a.parties
  long : ∀ x ∈ a.keyShare.toList ++ a.new.toList ++ a.key.toList, x.length = 64
  kind : a.kind = 1 ∧ a.keyShare = none ∧ a.new = none ∧ a.key = none ∨
    a.kind = 2 ∧ a.keyShare.isSome ∧ a.new = none ∧ a.key.isSome ∨ a.kind = 3 ∧ a.keyShare.isSome ∧ a.new.isSome ∧ a.key.isSome ∨
    a.kind = 4 ∧ a.keyShare.isSome ∧ a.new = none ∧ a.key.isSome
  pack : a.pack.isSome ↔ a.kind = 4
/-- The bytes y in pieces of 64, of which the last may be shorter. -/
def sixties (y : Bytes) : List Bytes := pieces (.replicate ((y.length + 63) / 64) 64) y

/-- The 1,536 coefficients of a vector mod q as bytes. -/
def packT (T : Vec 6 Fq) : Bytes := MoulinMajority.pack [(true, 1536)] (ofQ (nth T))
namespace Tables
variable (X : Tables)
/-- The hash under the label s on the parts, as bytes. -/
def hashed (s : String) (parts : List Bytes) : Bytes := List.ofFn (X.hashOf s parts)
/-- The image of a key: the hash of A times the first 1,280 values of T, where A is the matrix of rho. -/
def imageOf (rho : Key) (T : Vec 6 Fq) : Bytes :=
  X.hashed "image" [packT ((X.ora (.a rho)).app fun n => (ofQ (nth T) n).2)]
/-- The hash that names a key, on rho, the vector T and the image. -/
def keyHash (rho : Key) (T : Vec 6 Fq) : Bytes := X.hashed "key" [List.ofFn rho, packT T, X.imageOf rho T]
/-- The message that a certificate signs: the byte 255 and the hash of the report. -/
def holding (report : Bytes) : Bytes := 255 :: X.hashed "holds" [report]
end Tables
/-- What a stored share holds. -/
structure Saved where
  /-- called is the name of the stored share, and committee holds the bytes of its committee. -/
  (called committee : Bytes)
  /-- The party's number in the committee, from 1. -/
  (party : ℕ)
  /-- The seed of the matrix A. -/
  (rho : Key)
  /-- The vector t of the public key, in full. -/
  (t : Vec 6 Fq)
  /-- The name of the old stored share after a resharing, and else empty. -/
  (origin : Bytes)
  /-- The party's shares, of which the bytes hold the first 2,944 mod P and the first 1,280 mod q. -/
  (share : Vals)
  /-- The pair keys, with a place of 64 bytes for each party of the committee. -/
  (keys : Bytes)
namespace Saved
variable (X : Tables) (r : Saved)
/-- The pair keys less the party's own place. -/
def others : Bytes := r.keys.take (64 * (r.party - 1)) ++ r.keys.drop (64 * r.party)
/-- The pair key with party j, from 1. -/
def pair (j : ℕ) : Bytes := (r.keys.drop (64 * (j - 1))).take 64
/-- The eleven parts of a stored share before its closing hash. -/
def parts : List Bytes := [version, r.called, r.committee, le 1 r.party, List.ofFn r.rho, packT r.t, X.imageOf r.rho r.t, r.origin,
  MoulinMajority.pack [(false, 2944)] r.share, MoulinMajority.pack [(true, 1280)] r.share, r.others]
/-- The bytes of a stored share: its parts, and then a hash of its name and of the encoded parts. -/
def bytes : Bytes := encode (r.parts X ++ [X.hashed "record" [r.called, encode (r.parts X)]])
/-- The report of a stored share: the hash of its committee, its name, ρ, the vector t and the origin. -/
def report : Report := ⟨X.hashed "cohort" [r.committee], r.called, r.rho, r.t, r.origin⟩
/-- The name has 64 bytes, the committee passes its tests and holds the party, the origin is empty or has 64 bytes, and
each party has its place among the pair keys. -/
structure Fits : Prop where
  called : r.called.length = 64
  committee : CommitteeFits r.committee
  party : 1 ≤ r.party ∧ r.party ≤ committeeSize r.committee
  origin : r.origin = [] ∨ r.origin.length = 64
  keys : r.keys.length = 64 * committeeSize r.committee
/-- The party's own place among the pair keys holds zeros, and the share has no value past its form, as after a read. -/
def Clear : Prop := r.pair r.party = .replicate 64 0 ∧ cut (2944, 1280) r.share = r.share
def clear : Saved := { r with
  share := cut (2944, 1280) r.share, keys := r.keys.take (64 * (r.party - 1)) ++ .replicate 64 0 ++ r.keys.drop (64 * r.party) }
end Saved

/-- A value with the property p, if there is one. It is chosen, so it is the value only where p holds of one value at
most. -/
def theOne {α : Type} (p : α → Prop) : Option α := if h : ∃ a, p a then some h.choose else none
/-- What Task::read gives: the fit task whose encoding is y. -/
def taskIn (y : Bytes) : Option Asked := theOne fun a => a.Fits ∧ encode a.parts = y
/-- What Report::read gives: the report whose bytes are y and whose hashes have their lengths. -/
def reportIn (y : Bytes) : Option Report := theOne fun r => r.Reads ∧ r.write = y
/-- What Report::on gives: the report in the bytes y, if it holds the hash of the committee d. -/
def reportOn (X : Tables) (d y : Bytes) : Option Report := (reportIn y).filter (·.committee = X.hashed "cohort" [d])
/-- What KeyShare::read gives under the name called: the fit and clear stored share of that name whose bytes are y. -/
def savedIn (X : Tables) (called y : Bytes) : Option Saved := theOne fun r => r.Fits ∧ r.Clear ∧ r.called = called ∧ r.bytes X = y
end Refine.MoulinMajorityFull
