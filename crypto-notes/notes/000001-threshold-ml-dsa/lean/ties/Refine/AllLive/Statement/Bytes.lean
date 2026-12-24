import Refine.AllLive.Statement.World
/-! # Values as bytes

The encodings of records, parcels, requests and replies, as in sections 4 and 6 of the specification, and the inputs
and readings of each point of the model's oracles, as hash.rs forms and reads them. The row fixes every length. -/
noncomputable section
namespace AllLive.Tie
open Classical Common AllLive
open Rime (B Key Strings)
variable {r : Row}

/-- The bytes of a string of fixed length. -/
abbrev bs {n : ℕ} (x : B n) : Bytes := List.ofFn x
/-- Two bytes, low byte first. -/
def le16 (n : ℕ) : Bytes := Rust.le 2 n
/-- The number of party i, from 1 to N, in two bytes. -/
def num (i : r.Party) : Bytes := le16 (i.val + 1)
/-- The strings of all parties, in the order of their numbers. -/
def each {n m : ℕ} (f : Fin n → B m) : Bytes := (List.finRange n).flatMap fun j => bs (f j)

/-- The three bytes that name a row: the kind (1 narrow, 2 stock), T and N. -/
def rowName (r : Row) : Bytes := [if r.kind = .narrow then 1 else 2, .ofNat 256 r.T, .ofNat 256 r.N]
/-- The head of a record: the row's name, pkEncode(rho, t1), and 4096 - t0 at 13 bits a coefficient. -/
def headBytes (r : Row) (h : Head) : Bytes :=
  rowName r ++ PK.encode ⟨h.rho, 0, h.t1⟩ ++ bitPack 13 (fun i => (4096 - h.t0 i).toNat)
theorem headBytes_form (r : Row) (h : Head) : headBytes r h =
    rowName r ++ bs h.rho ++ bitPack 10 (fun i => (h.t1 i).val) ++ bitPack 13 (fun i => (4096 - h.t0 i).toNat) := by
  rw [headBytes, PK.encode_form, ← List.append_assoc]
/-- A head whose low part lies in the range that 13 bits carry. -/
def Fits (h : Head) : Prop := ∀ i, -4096 < h.t0 i ∧ h.t0 i ≤ 4096
def recordBytes (r : Row) (rec : Record r) : Bytes := headBytes r rec.toHead ++ each rec.digests
def shareBytes (s : Share r) : Bytes := bs s.1 ++ each s.2
def parcelBytes {κ : Fns} (p : Parcel r κ.kem) : Bytes := bs p.1 ++ shareBytes p.2.1 ++ bs p.2.2

/-- A vector of cells for each attempt, at the row's bits a value. -/
def wrapsBytes (r : Row) (w : r.Wraps) : Bytes := (List.finRange r.K).flatMap fun k => bitPack r.bits fun i => (w k i).val
/-- The reply to Commit: the digest, then the padded cells. -/
def commitBytes (x : Dig × r.Wraps) : Bytes := bs x.1 ++ wrapsBytes r x.2
/-- The Reveal request: the digests of all parties, then the padded sum. -/
def revealBytes (cms : r.Party → Dig) (sum : r.Wraps) : Bytes := each cms ++ wrapsBytes r sum
/-- The Flag request: the seeds of all parties. -/
def seedsBytes (sds : r.Party → Seed) : Bytes := each sds
/-- One bit for each attempt, eight to a byte, low bit first. -/
def bitsBytes {K : ℕ} (f : Fin K → Bool) : Bytes :=
  (List.range ((K + 7) / 8)).map fun m => .ofNat 256 (∑ k : Fin K with k.val / 8 = m ∧ f k, 2 ^ (k.val % 8))
/-- The members of a set of attempts, in increasing order. -/
def listOf {n : ℕ} (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)
/-- The Respond request: the wanted attempts in increasing order, two bytes each. -/
def wantBytes {K : ℕ} (S : Finset (Fin K)) : Bytes := (listOf S).flatMap fun k => le16 k.val
/-- The reply to Respond: the response of each attempt that has one, in increasing order, at 23 bits a value. -/
def responsesBytes {K : ℕ} (z : Fin K → Option (Vec 5 Fq)) : Bytes :=
  (List.finRange K).flatMap fun k => (z k).elim [] fun v => bitPack 23 fun i => (v i).val
/-- What the label hashes after the session: for each attempt, 1 and its commitment hash, or 49 zeros. -/
def hashesBytes {K : ℕ} (cts : Fin K → Option Bytes) : Bytes :=
  (List.finRange K).flatMap fun k => (cts k).elim (List.replicate 49 0) fun c => 1 :: c

/-! ## The points of the oracles -/
section Points
variable {κ : Fns}
/-- The dealer's input for a use of its bytes: the purpose, a party's number and a draw, one and two and two bytes. -/
def useInput : Use r → Bytes
  | .rho => [0] ++ le16 0 ++ le16 0
  | .bytes i n => [1] ++ num i ++ le16 n.val
  | .seed i n => [1] ++ num i ++ le16 n.val
  | .key i j => [2] ++ num i ++ num j
  | .coins i => [3] ++ num i ++ le16 0
/-- The reading of the dealer's stream for a use. -/
def useRead : (u : Use r) → Stream → u.Ans
  | .rho, o => o.cut 0 32
  | .bytes .., o => (fun j => o j.val, fun j => o (1280 + j.val))
  | .seed .., o => o.cut 0 64
  | .key .., o => o.cut 0 32
  | .coins _, o => o.cut 0 32
/-- Value i of a stream at b bits a value, low bit first. -/
def Stream.unpack (o : Stream) (b i : ℕ) : ℕ :=
  ∑ e ∈ Finset.range b, if (o ((b * i + e) / 8)).val.testBit ((b * i + e) % 8) then 2 ^ e else 0
/-- The label under which hash.rs reaches a point. ExpandA and ExpandS have none. -/
def label : Point r κ.kem → String
  | .expandA _ | .expandS _ => ""
  | .deal .. => "deal" | .parcelPad _ => "parcel-pad" | .parcelTag .. => "parcel-tag" | .parcel _ => "parcel"
  | .group _ => "group" | .token .. => "token" | .seed _ => "seed" | .nonce .. => "nonce" | .commit .. => "commit"
  | .commitPad .. => "commit-pad" | .session .. => "session" | .label .. => "label" | .scorePad .. => "score-pad"
  | .coin .. => "coin" | .mask .. => "mask"
/-- The input that hash.rs hashes at a point. -/
def input : Point r κ.kem → Bytes
  | .expandA _ | .expandS _ => []
  | .deal b u => bs b ++ useInput u
  | .parcelPad ss => bs ss
  | .parcelTag ss i h e => bs ss ++ num i ++ headBytes r h ++ shareBytes e
  | .parcel p => parcelBytes p
  | .group rec => recordBytes r rec
  | .token gid i key fresh => bs gid ++ num i ++ bs key ++ bs fresh
  | .seed tk => bs tk
  | .nonce tk k => bs tk ++ le16 k.val
  | .commit gid j sd => bs gid ++ num j ++ bs sd
  | .commitPad gid j sd k => bs gid ++ num j ++ bs sd ++ le16 k.val
  | .session gid mu cms sum => bs gid ++ mu ++ each cms ++ wrapsBytes r sum
  | .label ssid cts => bs ssid ++ hashesBytes cts
  | .scorePad tk lb n => bs tk ++ bs lb ++ le16 n.val
  | .coin tk lb => bs tk ++ bs lb
  | .mask key lb k => bs key ++ bs lb ++ le16 k.val
/-- What the code reads of the stream at a point. ExpandA and ExpandS are functions of their own. -/
def read (O : Oracles) : (x : Point r κ.kem) → Stream → x.Ans
  | .expandA rho, _ => O.mat rho
  | .expandS s, _ => O.key s
  | .deal _ u, o => useRead u o
  | .parcelPad _, o => (o.cut 0 1408, fun j => o.cut (1408 + 32 * j.val) 32)
  | .parcelTag .., o | .parcel _, o => o.cut 0 32
  | .group _, o | .token .., o | .commit .., o | .session .., o | .label .., o => o.cut 0 64
  | .seed _, o => o.cut 0 48
  | .nonce .., o | .scorePad .., o => fun m => o.cut (136 * m.val) 136
  | .commitPad .., o => fun i => (o.unpack r.bits i.val : ZMod (2 ^ r.bits))
  | .coin .., o => fun k => o.cut (8 * k.val) 8
  | .mask .., o => fun p => o.cut (10 * p.val) 10
/-- The answers of the model's oracles at the functions O. -/
def oracle (O : Oracles) : (z : Ora r κ.kem) → z.Ans
  | .inl y => O.fips y
  | .inr x => read O x (O.h (label x) (input x))
/-- A step of the model at the functions O. -/
abbrev run (O : Oracles) {α : Type} (p : Code r κ.kem α) : α := value (oracle O) p
end Points
end AllLive.Tie
