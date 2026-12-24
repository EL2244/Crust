import Refine.AllLive.Statement.Outside
/-! # The claims on the calls of a party and of the dealer

The states of the code have private fields, so a caller knows them by their calls alone. The claims say that relations
exist between these states and the model's, which Group::read and Signer::load set up and each step keeps. Each claim
of this file says that the call returns on all incoming bytes, at rows and states that the crate's calls made, so it
neither panics nor overflows there. It fixes the whole result: the bytes of the reply, the next state and the reason of a
refusal. The public parts in Reads have premises on their arguments. Memory is not modelled: neither allocation nor the
256 KiB of stack that enrol, deal and each step but Reveal overwrite when they return. Each step takes its state by value,
so the compiler lets a caller use it once; the translation does not show this, and the game's host keeps to it. The rows
are the nine of the specification, and the hash functions are those of Outside. A state that a signer of another row made
under the same name and number, which takes a collision of the hash, is not covered. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Kind Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H)
open Rime (B Key)

/-- The reasons of a refusal. A party's number runs from 1 to N. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | refused
def why : all_live.Abort → Why
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Refused => .refused
abbrev Res (α : Type) := core.result.Result α all_live.Abort
def Refuses {α : Type} (res : Res α) (w : Why) : Prop := ∃ e, res = .Err e ∧ why e = w
def Gives {α : Type} (res : Res α) (P : α → Prop) : Prop := ∃ x, res = .Ok x ∧ P x

/-! ## Rows -/
/-- The code's row x is the model's row r: the same kind, sizes, numbers and table. A narrow row's weights fill five places,
with zeros after the model's list; a stock row has none, and its density is 0. -/
def IsRow (x : params.Row) (r : Row) : Prop :=
  (x.kind = .Narrow ↔ r.kind = .narrow) ∧ x.t.val = r.T ∧ x.n.val = r.N ∧ x.variance.val = r.V ∧ x.bound.val = r.bnd ∧
  x.bits.val = r.bits ∧ x.hidden.val = r.hid ∧ x.attempts.val = r.K ∧ x.cells.val = r.m ∧
  x.table.val.map (·.val) = r.tab ∧ x.dense.val = r.dense ∧
  List.ofFn (fun e : Fin 5 => (x.weights.val[e.val]!).val) = (r.weights.map (↑)) ++ List.replicate (5 - r.weights.length) 0
/-- The kind of pieces of a model's row, as the code names it. -/
def pieces (r : Row) : params.Pieces := if r.kind = .narrow then .Narrow else .Stock

/-! ## Parsing incoming bytes of the row's lengths -/
section Parse
variable {r : Row} {κ : Fns}
/-- The n bytes of b from place a on. -/
def part (b : Bytes) (a n : ℕ) : B n := fix n (b.drop a)
/-- Value i at w bits a value of the bytes b from place a on, low bit first. -/
def unpackAt (b : Bytes) (a w i : ℕ) : ℕ := Stream.unpack (fun p => b.getD (a + p) 0) w i
/-- The length of a parcel of the row. -/
def parcelLen (r : Row) : ℕ := 1568 + 1408 + 32 * r.N + 32
/-- The parcel that bytes of its length encode. -/
def parcelOf (r : Row) (b : Bytes) : Parcel r κ.kem :=
  (part b 0 1568, (part b 1568 1408, fun j => part b (2976 + 32 * j.val) 32), part b (2976 + 32 * r.N) 32)
/-- The padded cells that bytes encode from place a on. -/
def wrapsAt (r : Row) (b : Bytes) (a : ℕ) : r.Wraps := fun k i => (unpackAt b (a + 192 * r.bits * k.val) r.bits i.val : ZMod _)
/-- The length of a Reveal request, and the digests and padded sum that one encodes. -/
def revealLen (r : Row) : ℕ := 64 * r.N + 192 * r.bits * r.K
def revealOf (r : Row) (b : Bytes) : (r.Party → Dig) × r.Wraps := (fun j => part b (64 * j.val) 64, wrapsAt r b (64 * r.N))
/-- The seeds that a Flag request of length 48 N encodes. -/
def seedsOf (r : Row) (b : Bytes) : r.Party → Seed := fun j => part b (48 * j.val) 48
/-- The bytes are a Respond request for the set S: one or two attempts, in increasing order, two bytes each. -/
def IsWant (b : Bytes) (S : Finset (Fin r.K)) : Prop := S.Nonempty ∧ S.card ≤ 2 ∧ b = wantBytes S
/-- The attempts whose numbers stand in b, two bytes each. -/
def wantOf (r : Row) (b : Bytes) : Finset (Fin r.K) :=
  {k | ∃ m < b.length / 2, (b.getD (2 * m) 0).val + 256 * (b.getD (2 * m + 1) 0).val = k.val}
end Parse

/-! ## The relations between the code's states and the model's -/
/-- A state of another key or party than the signer's. -/
def Foreign {r : Row} (a' a : Signer r) : Prop := a'.g.gid ≠ a.g.gid ∨ a'.i ≠ a.i
/-- The same for a state of a signer of any row. -/
def ForeignTo {r r' : Row} (a' : Signer r') (a : Signer r) : Prop := a'.g.gid ≠ a.g.gid ∨ a'.i.val ≠ a.i.val
structure Links (r : Row) where
  group : group.Group → Record r → Prop
  signer : party.Signer → Signer r → Prop
  committed : party.Committed → Signer r → Committed r → Prop
  revealed : party.Revealed → Signer r → Committed r × Session r → Prop
  flagged : party.Flagged → Signer r → Flagged r → Prop

variable [X : all_live.Ext] (φ : Fns) (O : Oracles)

/-- The 64 bytes from which a deal draws: the hash of the dealer's bytes s, the name of the row and the keys. -/
def seedFor (r : Row) (s : Dig) (ek : r.Party → B 1568) : Dig := (O.h "dealing" (bs s ++ rowName r ++ each ek)).cut 0 64
/-- The dealer's values at the 64 bytes s from which it draws. -/
def dealt (r : Row) (s : Dig) (u : Use r) : AllLive.Code r φ.kem u.Ans := H (.deal s u)
/-- The first place whose key fails its check or repeats an earlier one, if any. -/
def firstBad (keys : List Bytes) : Option ℕ :=
  (List.range keys.length).find? fun j => !(decide ((keys.getD j []).length = 1568) && φ.valid (fix 1568 (keys.getD j []))) ||
    decide (∃ m < j, keys.getD m [] = keys.getD j [])
/-- The reason for the key at that place: one that fails its check names the place, and a repeat names nobody. -/
def keyWhy (keys : List Bytes) (j : ℕ) : Why :=
  if (keys.getD j []).length = 1568 ∧ φ.valid (fix 1568 (keys.getD j [])) then .nobody else .party (j + 1)
/-- The reason of a refused load: a digest that the record does not list, or else a tag or a piece that fails. -/
def loadWhy {r : Row} (rec : Record r) (i : r.Party) (p : Parcel r φ.kem) : Why :=
  if run (κ := φ) O (H (.parcel p) : AllLive.Code r φ.kem Key) ≠ rec.digests i then .coordinator else .nobody
/-- The first party whose seed does not give its digest, if any. -/
def firstFalseSeed {r : Row} (gid : Dig) (sds : r.Party → Seed) (cms : r.Party → Dig) : Option r.Party :=
  (List.finRange r.N).find? fun j => run (κ := φ) O (H (.commit gid j (sds j)) : AllLive.Code r φ.kem Dig) ≠ cms j

/-- The claims on rows, key generation and a party's steps, for the relations R. -/
structure Claims (R : (r : Row) → Links r) : Prop where
  find : ∀ kind (t n : U16), params.Row.find kind t n ⦃ o => match o with
    | none => ∀ r ∈ AllLive.rows, ¬ (pieces r = kind ∧ r.T = t.val ∧ r.N = n.val)
    | some x => ∃ r ∈ AllLive.rows, pieces r = kind ∧ r.T = t.val ∧ r.N = n.val ∧ IsRow x r ⦄
  enrol : ∀ s, dealer.enrol s ⦃ v => bytes v.val = bs (φ.ek (dig s)) ⦄
  deal : ∀ r ∈ AllLive.rows, ∀ x, IsRow x r → ∀ (keys : Slice (alloc.vec.Vec U8)) s, dealer.deal x keys s ⦃ res =>
    if keys.length ≠ r.N then Refuses res .refused else
    match firstBad φ (owned keys.val) with
    | some j => Refuses res (keyWhy φ (owned keys.val) j)
    | none =>
      let ek : r.Party → B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val [])
      let c := seedFor O r (dig s) ek
      match run (κ := φ) O (deal (dealt φ r c) (encapsulate (dealt φ r c) ek) ek) with
      | none => Refuses res .nobody
      | some d => Gives res fun out => bytes out.1.val = recordBytes r d.record ∧
          owned out.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i) ⦄
  read : ∀ b : Slice U8, group.Group.read b ⦃ res =>
    ((∀ r ∈ AllLive.rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val ≠ recordBytes r rec) →
      Refuses res .malformed) ∧
    ∀ r ∈ AllLive.rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val = recordBytes r rec → Gives res fun g =>
      (R r).group g rec ∧ IsRow g.row r ∧ bytes g.pk.val = List.take 1952 ((recordBytes r rec).drop 3) ⦄
  load : ∀ s (i : U16) (b p : Slice U8), party.Signer.load s i b p ⦃ res =>
    ((∀ r ∈ AllLive.rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val ≠ recordBytes r rec) →
      Refuses res .malformed) ∧
    ∀ r ∈ AllLive.rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val = recordBytes r rec →
      if h : i.val = 0 ∨ r.N < i.val then Refuses res .refused else
      if p.length ≠ parcelLen r then Refuses res .malformed else
      let j : r.Party := ⟨i.val - 1, by omega⟩
      match run (κ := φ) O (load rec j (dig s) (parcelOf (κ := φ) r (bytes p.val))) with
      | none => Refuses res (loadWhy φ O rec j (parcelOf r (bytes p.val)))
      | some a => Gives res fun x => (R r).signer x a ∧ (R r).group x.g rec ⦄
  commit : ∀ r ∈ AllLive.rows, ∀ x a, (R r).signer x a → ∀ fresh, party.Signer.commit x fresh ⦃ res =>
    match run (κ := φ) O (commit a (seed fresh)) with
    | none => Refuses res .nobody
    | some (m, w) => Gives res fun y => (R r).committed y.1 a m ∧ bytes y.2.val = commitBytes (m.cm, w) ⦄
  reveal : ∀ r ∈ AllLive.rows, ∀ x a c a' m, (R r).signer x a → (R r).committed c a' m →
    ∀ req ctx msg : Slice U8, party.Signer.reveal x c req ctx msg ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    if req.length ≠ revealLen r then Refuses res .malformed else
    let q := revealOf r (bytes req.val)
    if q.1 a.i ≠ m.cm then Refuses res .coordinator else
    if 256 ≤ ctx.length then Refuses res .refused else
    ∃ e, run (κ := φ) O (reveal a m (bytes ctx.val) (bytes msg.val) q.1 q.2) = some e ∧
      Gives res fun y => (R r).revealed y.1 a (m, e) ∧ dig y.1.session = e.ssid ∧ bytes y.2.val = bs m.sd ⦄
  flag : ∀ r ∈ AllLive.rows, ∀ x a v a' m e, (R r).signer x a → (R r).revealed v a' (m, e) →
    ∀ sds : Slice U8, party.Signer.flag x v sds ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    if sds.length ≠ 48 * r.N then Refuses res .malformed else
    match firstFalseSeed φ O a.g.gid (seedsOf r (bytes sds.val)) e.cms with
    | some _ => Refuses res .coordinator
    | none => match run (κ := φ) O (flag a m e (seedsOf r (bytes sds.val))) with
      | none => Refuses res .nobody
      | some f => Gives res fun y => (R r).flagged y.1 a f ∧ bytes y.2.val = bitsBytes f.bits ⦄
  respond : ∀ r ∈ AllLive.rows, ∀ x a v a' f, (R r).signer x a → (R r).flagged v a' f →
    ∀ req : Slice U8, party.Signer.respond x v req ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    ((∀ S : Finset (Fin r.K), ¬ IsWant (bytes req.val) S) → Refuses res .malformed) ∧
    ∀ S, IsWant (bytes req.val) S → if ¬ ∀ k ∈ S, f.bits k then Refuses res .refused else
      ∃ z, run (κ := φ) O (respond a f S) = some z ∧ Gives res fun out => bytes out.val = responsesBytes z ⦄
  foreign : ∀ r ∈ AllLive.rows, ∀ r' ∈ AllLive.rows, ∀ x a, (R r).signer x a →
    (∀ c a' m, (R r').committed c a' m → ForeignTo a' a → ∀ req ctx msg : Slice U8,
      party.Signer.reveal x c req ctx msg ⦃ res => Refuses res .refused ⦄) ∧
    (∀ v a' m e, (R r').revealed v a' (m, e) → ForeignTo a' a → ∀ sds : Slice U8,
      party.Signer.flag x v sds ⦃ res => Refuses res .refused ⦄) ∧
    (∀ v a' f, (R r').flagged v a' f → ForeignTo a' a → ∀ req : Slice U8,
      party.Signer.respond x v req ⦃ res => Refuses res .refused ⦄)
end AllLive.Tie
